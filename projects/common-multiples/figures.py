"""Rebuild the four small TikZ data panels from the checked or illustrative tables."""
import csv,math
from pathlib import Path
root=Path(__file__).parent
def read(name):
    with (root/name).open() as f:
        return [tuple(map(float,r)) for r in list(csv.reader(f))[1:]]
def node(x,y,t,k="ink",pos="center",font="small"):
    return rf"\node[anchor={pos},text={k},font=\sffamily\{font},inner sep=0pt] at ({x:.4f},{y:.4f}) {{{t}}};"
def line(x,y,u,v,key="ink!25",width=.45,extra=""):
    return rf"\draw[{key},line width={width}pt{extra}] ({x:.4f},{y:.4f})--({u:.4f},{v:.4f});"
def poly(points,k="accent",w=.95):
    return r"\draw["+k+",line join=round,line width="+str(w)+"pt] "+"--".join("("+str(round(x,4))+","+str(round(y,4))+")" for x,y in points)+";"
def save(name,lines):
    head=r"\begin{tikzpicture}[x=1mm,y=1mm]"
    (root/(name+".tex")).write_text("\n".join([head]+lines+[r"\end{tikzpicture}"])+"\n")
def data_path(rows,x,y,column=1,bins=650):
    # Keep both extrema where many samples share one printing column.
    points=[];bucket=[];ix=None
    for a in rows:
        t=x(a[0]);j=int(t*bins/130)
        if bucket and j!=ix:
            points.extend(sorted(set([min(bucket,key=lambda z:z[1]),max(bucket,key=lambda z:z[1])])))
            bucket=[]
        bucket.append((t,y(a[column])))
        ix=j
    if bucket:points.extend([bucket[-1]])
    return points

fit=read("fitted.csv")
X=lambda u:(math.log2(u)-7)*130/8
Y=lambda u:(u-.695)*385
a=[node(0,46,"Lead in natural logs, divided by $n^2$","ink","west")]
for y in (.70,.725,.75,.775,.80):
    a.extend([node(-2,Y(y),"%.3f"%y,"ink","east","footnotesize"),
              line(0,Y(y),130,Y(y),"ink!38" if y==.75 else "ink!14")])
for n in [128,512,2048,8192,32768]:
    a.extend([line(X(n),0,X(n),42,"ink!13"),node(X(n),-3,str(n),"ink","north","footnotesize")])
a.append(poly(data_path(fit[127:],X,Y),w=.87))
save("lead-panel",a)
scan=read("spectrum.csv")
X=lambda t:t*2.6
Y=lambda t:t*3100
a=[node(0,51,"Strength of a repeating pattern","ink","west")]
for y in (0,.004,.008,.012):
    a.extend([node(-2,Y(y),"0" if not y else "%.3f"%y,"ink","east","footnotesize"),line(0,Y(y),130,Y(y),"ink!17")])
for t in range(0,51,10):
    a.extend([line(X(t),0,X(t),37,"ink!12"),node(X(t),-3,str(t),"ink","north","footnotesize")])
a.append(poly(data_path(scan,X,Y),"accent",.96))
for j,(f,h) in enumerate(read("peaks.csv")[:5]):
    x,y=X(f),Y(h)
    a.append(rf"\fill[spot] ({x},{y}) circle (1.3pt);")
    y1=Y(h)+5 if j<2 else [19,26,15][j-2]
    x1=x if j<2 else [64,78,91][j-2]
    if j>1:a.append(line(x,y+1,x1,y1-2,"spot!65"))
    a.append(node(x1,y1,f"{f:.2f}","spot","center","footnotesize"))
save("scan-panel",a)
a=[node(0,55,r"Height $\psi(16/u)$","ink","west")]
l=[1]
for r in range(1,17):l.append(math.lcm(l[-1],r))
X=lambda u:(u-1)*126
Y=lambda v:3.2*math.log(l[v])
for j in range(4,8):
    u=X(j/4);z=Y(64//j)
    a += [rf"\fill[pale] ({u},0) rectangle ({u+31.5},{z});",line(u,0,u,z,"accent!38"),line(u,z,u+31.5,z,"accent!65",.7),line(u+31.5,0,u+31.5,z,"accent!38")]
a.extend([line(0,0,126,0,"ink!55"),line(0,0,0,43,"ink!45")])
pt=[(0,Y(16))]
for r in range(16,8,-1):
    pt.extend([(X(16/r),Y(r)),(X(16/r),Y(r-1))])
pt.append((126,Y(8)))
a.append(poly(pt,"spot",1.14))
for j in range(4,9):
    u=X(j/4);z=Y(64//j)
    a += [rf"\fill[accent] ({u},{z}) circle (1.65pt);",
          node(u,-2.8,["1","1.25","1.5","1.75","2"][j-4],"ink","north"),
          node(u+2,z+3.4,"$L("+str(64//j)+")$","accent","west" if j==4 else "center","footnotesize")]
a.append(node(133,-3.1,"$u$"))
save("boxes-panel",a)
a=[node(0,48,"Measured values","ink","west"),node(130,48,"Five zero pairs","spot","east")]
X=lambda n:math.log2(n/2048)*130
Y=lambda t:(t-.695)*400
for y in [.70,.75,.80]:
    a += [node(-2,Y(y),f"{y:.2f}","ink","east"),line(0,Y(y),130,Y(y),"ink!20")]
for n in [2048,2560,3072,3584,4096]:
    a += [node(X(n),-3,str(n),"ink","north","footnotesize"),line(X(n),0,X(n),42,"ink!15")]
a.append(poly(data_path(fit[2047:4096],X,Y,1,440),"ink",.95))
a.append(poly(data_path(fit[2047:4096],X,Y,2,330),"spot",.8))
save("fit-panel",a)

