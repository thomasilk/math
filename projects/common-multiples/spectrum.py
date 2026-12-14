"""Look for waves using only log products. No zeta data enter this file.

The scan is an illustration, not a way to certify zeros. Python 3 and NumPy.
"""
from pathlib import Path
import numpy as np
from exact import read_table

root=Path(__file__).parent
def analyze(start=64, end=32768, power=4, maximum=50, steps=50):
    rows=np.array(read_table(),dtype=np.float64)
    n,lo,hi=rows[start-1:end].T
    t=2*np.log(n)
    e=(lo+hi)*5e-11
    x=(t-t[0])/(t[-1]-t[0])
    w=np.sin(np.pi*x)**power/n
    w/=np.sum(w)
    signal=w*(e-.75)
    def score(f):
        return abs(np.sum(np.exp(-1j*f*t)*signal))
    f=np.arange(maximum*steps+1)/steps
    # Recurrence on the grid, using one complex multiplication per step.
    a=signal.copy().astype(np.complex128)
    move=np.exp(-1j*t/steps)
    h=np.empty_like(f)
    for k in range(len(f)):
        h[k]=abs(a.sum())
        a*=move
    grid=np.stack([f,h],axis=1)
    peaks=[]
    for k in range(1,len(f)-1):
        if h[k-1]<=h[k] and h[k]>h[k+1]:
            # Refine the position inside this short interval. Approximate only.
            left,right=f[k-1],f[k+1]
            for _ in range(30):
                m1=(2*left+right)/3
                m2=(left+2*right)/3
                if score(m1)<score(m2):
                    left=m1
                else:
                    right=m2
            m=(left+right)/2
            peaks.append((m,score(m)))
    return grid,np.array(sorted(peaks,key=lambda u:-u[1]))
def phases(peaks,start,end=32768):
    """Align the measured complex phase with the known averaging factor."""
    n,lo,hi=np.array(read_table())[start-1:end].T
    t=2*np.log(n)
    w=np.sin(np.pi*(t-t[0])/(t[-1]-t[0]))**4/n
    w/=np.sum(w)
    signal=w*((lo+hi)*5e-11-.75)
    mean_time=np.sum(w*t)
    def ratio(f):
        return np.sum(signal*np.exp(-1j*f*t))*(.25+f*f)/(1-2**(.5-1j*f))
    for f,amp in peaks:
        tau=f
        for _ in range(6):
            tau+=np.angle(ratio(tau))/mean_time
        yield [start,f,amp,tau,abs(ratio(tau))]

if __name__=="__main__":
    grid,peaks=analyze()
    for name,a in [("spectrum",grid),("peaks",peaks)]:
        np.savetxt(root/(name+".csv"),a,delimiter=",",fmt="%.11g",
                   header="frequency,magnitude",comments="")
    trials=np.array([row for a in (32,64,256,512,1024) for row in phases(peaks[:10],a)])
    np.savetxt(root/"phase.csv",trials,delimiter=",",fmt="%.11g",
               header="lower_endpoint,peak,magnitude,refined_position,relative_size",comments="")
    print("Largest local maxima, sorted by magnitude")
    for f,h in peaks[:10]:print(f"{f:10.5f}   {h:.8f}")

