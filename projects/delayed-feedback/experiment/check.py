from pathlib import Path
import math,sys,shutil
from fractions import Fraction
from playwright.sync_api import sync_playwright


def numeric(p):
    rows=p.evaluate("""() => {
      const out=[];
      for(let m=1;m<=12;m++)for(let r=1;r<=12;r++)
        for(let k=0;k<=15;k++)for(let j=0;j<=15;j++)
          out.push([m,r,k,j,route(m,r,k,j)]);
      return out;
    }""")
    ok=0
    for m,r,k,j,sol in rows:
        possible=(k+j+1)%math.gcd(m,r)==0
        assert possible==(sol is not None)
        if not possible:continue
        ok+=1
        a,b,A,C=[sol[i]for i in 'abAC']
        assert min(a,b)>=0 and A==k+a+1 and C==b+j+1 and A%r==0 and C%r==0 and (a+b+1)%m==0
        assert all((u+v+1)%m for u in range(a+1) if not (k+u+1)%r
                   for v in range(a+b-u) if not (v+j+1)%r)
    assert len(rows)==12**2*16**2
    print(len(rows),'timing tests,',ok,'possible,',len(rows)-ok,'obstructed',flush=True)
    tails=p.evaluate("""()=>Array.from({length:10},(_,i)=>Array.from({length:101},(_,s)=>tailValues(i,s)))""")
    errs=[]
    for i,arr in enumerate(tails):
        for s,nums in enumerate(arr):
            def term(l):
                return Fraction((-1)**(l+s)*math.factorial(l),math.factorial(l+s+1))
            for a,x in enumerate(nums):
                target=float(term(i+a)/term(i))
                errs.append(abs(x-target)/abs(target))
    assert max(errs)<1e-14
    print(len(errs),'signed tail entries agree with exact factorial ratios, largest relative difference',max(errs),flush=True)
    results=p.evaluate("""()=>{
      choose("groups");
      const out=[];
      for(let m=1;m<=12;m++)for(let r=1;r<=12;r++){
        adjust(m,r);
        const g=bounds().g;
        const cells=[];
        for(let j=0;j<=r;j++){
          $("time").value=j;paintChoice();
          cells.push([...$("end").children].map(a=>a.className==="cell"?0:1).join(""));
        }
        out.push([m,r,g,+$("all").textContent,+$("proper").textContent,cells]);
      }
      return out;
    }""")
    for m,r,g,total,n,grid in results:
        assert g==math.gcd(m,r) and total==2**g and n==2**g-2
        for t,bits in enumerate(grid):assert bits==''.join(str(int((j+t)%g==0)) for j in range(24))
        assert grid[-1]==grid[0]
    print('All',len(results),'delay and block choices passed, including',sum(len(row[-1])for row in results),'position masks',flush=True)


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
            assert ui('proper').text_content()=='2'
            click("#next");assert ui("time").input_value()=="0"
            click("#next");assert p.locator("#end .shifted").count()==12
            click("#five");assert ui("proper").text_content()=="0"
            click("#six");assert ui("all").text_content()=="64"
            click("#both");assert p.locator("#start .active").count()==24
            click("#none");assert not p.locator("#start .active").count()
            click("#initial");assert p.locator("#start .active").count()==4
            click("#pick button:last-child");assert p.locator("#start .active").count()==8
            value("m",12);value("r",12);check()
            click("#groups summary");check()
            ui("m").focus();p.keyboard.press("ArrowLeft");assert ui('gcd').text_content()=='1'
            value("m",1);value("r",1);check()
            click("#four");panel('pulse');shot('b')
            assert p.locator(".pulse").count()==2
            click("#miss");assert 'not forced' in ui('reachable').text_content()
            click("#resetpulse");assert 'two pulses' in ui('reachable').text_content()
            value('j',15);value('k',15);check()
            value("m",11);value("r",12);check()
            click('#pulse summary');check()
            click('#four');panel('limit');shot('c')
            assert ui("error").text_content()=="0.42857"
            click("#far");check()
            assert ui("sv").text_content()=="100"
            value("m",12);value("ell",9);check()
            value("s",0);check()
            click("#paper");assert ui("error").text_content()=="0.42857"
            click("#limit summary");check()
            panel("groups");check()
            if w==1250:numeric(p)
            check()
            print(w,'ok',flush=True)
            p.close()
        browser.close()

if __name__=="__main__":
    test(Path(sys.argv[1])if len(sys.argv)>1 else Path(__file__).with_name('Delay.html'), Path(sys.argv[2])if len(sys.argv)>2 else Path('work')/'screenshots')

