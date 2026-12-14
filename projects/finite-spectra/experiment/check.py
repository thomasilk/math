"""Reproduce the example, including the boundary cases. Requires Playwright and Chromium."""
from pathlib import Path
import math,sys,shutil,itertools
from fractions import Fraction as Q
from playwright.sync_api import sync_playwright


def polynomial(L):
    # Elementary symmetric functions via subsets, independent of the JS recurrence.
    return [(-1)**j * sum(math.prod(s) for s in itertools.combinations(L,j))
            for j in range(len(L)+1)]


def pair(z):
    return [int(z.real),int(z.imag)]


def coeff_walk(k,m,p,steps):
    # Evolve the vector by the actual weights. Keep real and imaginary parts separate.
    def height(i):
        return math.factorial(max(0,i-k)//m)
    def f(i):
        if i<k:return -1 if i+1==k else 0
        n,t=divmod(i-k,m)
        return Q((-1)**n,n+1) if t==m-1 else 0
    x=[0]*(k+1-len(p))+p[::-1]
    result=[]
    for j in range(steps):
        result.append(sum(t*f(i+j) for i,t in enumerate(x)))
        x=[t*Q(height(i+j),height(i+j+1)) for i,t in enumerate(x)]
    return result


def numeric(page):
    choices=[1,-1,2,-2,1j,-1j]
    cases=0
    checks=0
    for n in range(8):
        lists=list(itertools.combinations_with_replacement(choices,n))
        samples=[[[pair(z) for z in L],n+i%(8-n)] for i,L in enumerate(lists)]
        results=page.evaluate("""cases=>cases.map(([a,k])=>[1,2,3,4,5,6].map(m=>exact(k,m,a)))""",samples)
        for idx,(L,row) in enumerate(zip(lists,results,strict=True)):
            p=polynomial(L)
            k=samples[idx][1]
            for m,ans in enumerate(row,1):
                cases+=1
                assert ans['n']==n and ans['r']==k-n
                assert ans['p']==[pair(z) for z in p]
                assert ans['x']==[pair(z) for z in [0]*(k-n)+p[::-1]]
                assert next(i for i,t in enumerate(ans['x']) if any(t))==k-n
                for j,(value,coeff,total) in enumerate(ans['data']):
                    c=p[j+1] if j<n else 0
                    assert value==pair(int(j+1==m)-c) and coeff==pair(c)
                    assert total==pair(int(j+1==m))
                    checks+=1
    print(cases,'list and delay checks,',checks,'individual display rows',flush=True)
    tested=0
    for k in range(8):
        for n in range(k+1):
            for slot in range(6):
                p=polynomial([choices[(slot+i*i+i)%6] for i in range(n)])
                for part in ('real','imag'):
                    a=[int(getattr(t,part)) for t in p]
                    for m in range(1,7):
                        for j,b in enumerate(coeff_walk(k,m,a,4*m+k+3)):
                            # -[z^(j+1)] P(z) exp(-z^m), by exact convolution.
                            h=sum(c*Q((-1)**((j+1-i)//m),math.factorial((j+1-i)//m))
                                  for i,c in enumerate(a) if i<=j+1 and (j+1-i)%m==0)
                            assert b==-h,(a,m,j,b,h)
                            tested+=1
    print(tested,'exact shift readings checked against the exponential series',flush=True)


def matrix_tests():
    # A finite analogue with a non-injective base. Also test invisible coordinates.
    def rank(A):
        M=[[Q(v) for v in row] for row in A]
        r=0
        for j in range(len(M[0])):
            pivot=next((i for i in range(r,len(M)) if M[i][j]),None)
            if pivot is None:continue
            M[r],M[pivot]=M[pivot],M[r]
            for i in range(r+1,len(M)):
                u=M[i][j]/M[r][j]
                if u:M[i]=[x-u*y for x,y in zip(M[i],M[r])]
            r+=1
        return r
    def times(A,B):
        return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]
    tests=0
    for k in range(1,5):
        d=k+2
        # The last two coordinates are killed by the base T and never measured.
        t=[[int(i==j+1 and i<k) for j in range(d)] for i in range(d)]
        I=[[int(i==j) for j in range(d)] for i in range(d)]
        for n in range(k+1):
            for L in itertools.combinations_with_replacement([-2,-1,1,2],n):
                p=polynomial(L)
                for hidden in [(0,0),(3,-5)]:
                    # The sensor on the visible block reads its last coordinate.
                    x=[0]*(k-n)+[-u for u in p[:0:-1]]+list(hidden)
                    s=[[t[i][j]+x[i]*(j==k-1) for j in range(d)] for i in range(d)]
                    for b in [0,-2,-1,1,2]:
                        A=[[s[i][j]-b*I[i][j] for j in range(d)] for i in range(d)]
                        B=I
                        for q in range(1,d+1):
                            B=times(A,B)
                            if b:
                                assert d-rank(B)==min(q,L.count(b))
                            elif q==d:
                                assert d-rank(B)==d-n
                                for j in range(k+1):
                                    R=I
                                    for _ in range(j):R=times(R,s)
                                    f=R[k-1]
                                    augmented=B+[f]
                                    assert (rank(augmented)>rank(B))==(j<k-n)
                            tests+=1
    print(tests,'matrix powers with exact ranks, including invisible displacements',flush=True)

def test(page_path,out):
    out.mkdir(exist_ok=True,parents=True)
    with sync_playwright() as pw:
        browser=pw.chromium.launch(executable_path=shutil.which("chromium"),headless=True,args=["--disable-dev-shm-usage"])
        for w in [1250,390,320,350,380,381,475,555,585,586,778,820,821,940,941]:
            p=browser.new_page(viewport={"width":w,"height":1200})
            errors=[];requests=[]
            p.on("pageerror",lambda e:errors.append(str(e)))
            p.on("console",lambda e:errors.append(e.text)if e.type=="error"else None)
            p.on("request",lambda r:requests.append(r.url)if r.url.startswith("http")else None)
            p.set_content(page_path.read_text());p.evaluate("document.fonts.ready")
            ui=lambda k:p.locator("#"+k)
            def check():
                issues=p.evaluate("""() => ({W:document.documentElement.scrollWidth,over:[...document.querySelectorAll("div,button,section,span,h1,h2,h3,p,header,main,output,aside,tr,summary,label,small")].filter(el=>el.clientWidth>0&&el.scrollWidth>el.clientWidth+2).map(el=>[el.id||el.className,el.tagName,el.textContent.slice(0,20),el.clientWidth,el.scrollWidth])})""")
                assert not errors and not requests,(errors,requests)
                assert issues['W']<=w and not issues['over'],(w,issues)
            def shot(f):
                check()
                if w in (1250,390):p.screenshot(path=str(out/f'{f}-{w}.png'),full_page=True)
            def click(k):p.locator(k).click(timeout=4000)
            def panel(k):click(f'[data-panel="{k}"]')
            def value(k,v):ui(k).evaluate('(a,v)=>{a.value=v;a.dispatchEvent(new Event("input"))}',str(v))
            shot('a')
            assert ui('numr').text_content()=='2'
            assert p.locator('.status.lost').count()==4
            click('#flip');assert ui("numr").text_content()=='2'
            click('#full');assert ui("numr").text_content()=='0'
            assert not ui('full').is_enabled()
            click('#line button:nth-child(3)');assert ui('numr').text_content()=='1'
            click('#blank');assert ui('numr').text_content()=='5'
            value('capacity',0);check()
            assert ui('numr').text_content()=='0'
            panel('signal');value('period',1);check()
            assert p.locator('#tab tbody tr').count()==1
            value('capacity',7);value('period',6)
            for i in [3,3,5,3,5,1,4]:click(f'#add button:nth-child({i})')
            assert p.locator('#tab tbody tr').count()==6
            assert p.locator('#tab tr.hs td:last-child').text_content()=='1'
            click('summary');shot('b')
            panel('share');shot('c')
            click('#reset');panel('signal');shot('d')
            assert ui('formula').text_content()=='P(z) = 1 − 3z + 4z3'
            ui('period').focus();p.keyboard.press("ArrowRight")
            assert ui('ms').text_content()=='3'
            value('capacity',1);check()
            assert ui('numn').text_content()=='1'
            if w==1250:numeric(p)
            check()
            print(w,'ok',flush=True)
            p.close()
        browser.close()


if __name__=="__main__":
    matrix_tests()
    test(Path(sys.argv[1])if len(sys.argv)>1 else Path(__file__).with_name('Poles.html'),
         Path(sys.argv[2])if len(sys.argv)>2 else Path('work')/'screenshots')

