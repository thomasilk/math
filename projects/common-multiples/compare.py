"""After spectrum.py has finished, compare its estimates to FLINT zero ordinates.
This does not certify the estimates. It also checks the quality of a truncated series.
"""
from pathlib import Path
import numpy as np
from flint import acb,ctx
from exact import read_table

root=Path(__file__).parent
trials=np.loadtxt(root/"phase.csv",skiprows=1,delimiter=",")
ctx.prec=96
zeros=acb.zeta_zeros(1,512)
v=np.array([float(i.imag) for i in zeros])
np.savetxt(root/"reference.csv",np.column_stack([np.arange(1,len(v)+1),v]),
           delimiter=",",header="index,ordinate",comments="",fmt=["%d","%.15f"])
for start in (32,64,256,512,1024):
    print("Start",start,"   peak       aligned         reference    diff         ratio")
    rows=trials[trials[:,0]==start]
    for j,f,amp,b,r in rows[:5]:
        i=np.argmin(abs(v-b))
        print(f"  {i+1:2d}    {f:.6f}    {b:.6f}    {v[i]:.6f}    {b-v[i]:+.6f}    {r:.6f}")
n,lo,hi=np.array(read_table()).T
t=2*np.log(n)
e=(lo+hi)*5e-11
signal=np.zeros_like(e)+.75
table=[n,e]
for i,y in enumerate(v,1):
    signal+=2*np.real(np.exp(1j*y*t)*(1-2**(.5-1j*y))/(.25+y*y))
    if i in (5,64,512):
        table.append(signal.copy())
        for a,b in [(64,255),(256,1023),(1024,4095),(4096,16383),(16384,32768)]:
            d=(e-signal)[a-1:b]
            print(f"{i:3d} waves   n={a:5d}..{b:5d}   RMS {np.sqrt(np.mean(d*d)):.9f}    max {np.max(abs(d)):.9f}")
np.savetxt(root/"fitted.csv",np.stack(table,axis=1),delimiter=",",fmt="%.11g",
           header="n,measurement,first5,first64,first512",comments="")

