"""A second proof of every displayed decimal cell in nearby.json.

Requires python-flint 0.9.0. This file does not import the bisection
script. For each cell it maps its endpoints back to the x-axis and
checks strict opposite signs using ball arithmetic.
"""
from fractions import Fraction
import json
from pathlib import Path
from flint import arb, ctx, __version__


def cell(value, digits):
    """Both endpoints are exact rationals before the conversion to balls."""
    parts=value.split('e')
    e=int(parts[1]) if len(parts)==2 else 0
    decimals=parts[0].split('.')[1]
    if len(decimals)!=digits:
        raise ValueError(value)
    x=Fraction(value)
    h=Fraction(10)**(e-digits)
    y=x+h
    return arb(x.numerator)/x.denominator,arb(y.numerator)/y.denominator


def check(row,extra):
    d=row["degree"]
    if not isinstance(d,int) or d<2:
        raise ValueError("Invalid degree")
    ctx.prec=360+(12*d)//10+extra
    log2=arb(2).log()
    a=log2**d
    low,high=cell(row['log2'],48)
    if not (low<log2 and log2<high):
        raise ArithmeticError('log 2')
    def f(x):
        return x.exp() + (x**d).exp() - 3
    def test(key,transform,places,descending):
        low,high=cell(row[key],places)
        left,right=transform(low),transform(high)
        if descending:
            left,right=right,left
        if not (left>0 and f(left)<0 and f(right)>0):
            raise ArithmeticError((d,key))
    test('x',lambda t:t,48,False)
    test('exp_x',lambda t:t.log(),48,False)
    test('gap',lambda t:log2-t,24,True)
    test('normalized_gap',lambda t:log2-a*t,24,True)
    test('correction',lambda t:log2-a*(arb(1)/2-d*a*t),24,False)


def main():
    rows=json.loads(Path(__file__).with_name("nearby.json").read_text())
    if [r["degree"] for r in rows] != list(range(2,33))+[40,48,56,64,96,128,192,256,384,512,1024,2048]:
        raise ValueError("Unexpected degrees")
    print("python-flint",__version__)
    for extra in (0,192):
        for row in rows:
            check(row,extra)
        print("At base precision plus",extra,"bits, certified",len(rows)*6,"decimal intervals in",len(rows),"rows.")


if __name__=="__main__":
    main()

