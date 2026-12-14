from pathlib import Path
import math, sys, shutil
from playwright.sync_api import sync_playwright


def numeric(p):
    # Independent formula from the two starting values and the order recurrence.
    lines=p.evaluate('''() => roots.map((r,k)=>Array.from({length:241},(_,j)=>{
        const t=r+(j-120)*.01,b=lobes(k,t);
        return [t,b.sum,b.pos,b.neg];
    }))''')
    errs=[]
    for k,row in enumerate(lines):
        for j,(r,value,pos,neg) in enumerate(row):
            a=2*math.sin(r)/r
            b=4*(math.sin(r)-r*math.cos(r))/(r**3)
            for n in range(k):
                a,b=b,((n+2)*(4*n+6)*b-4*(n+2)*(n+1)*a)/r**2
            assert pos>0>neg and abs(pos+neg-value)<1e-14
            errs.append(abs(b-value))
            if j==120:
                assert abs(b)<1e-14 and abs(value)<5e-11,(k,r,b,value)
            else:
                assert b*value>0 and abs(value)>5e-11,(k,r,b,value)
    print("All 1446 slice settings checked. Worst absolute quadrature error",max(errs),flush=True)
    assert max(errs)<3e-10
    vals=p.evaluate('''() => Array.from({length:8},(_,j)=>Array.from({length:201},(_,q)=>mixValues(j+1,q/100)))''')
    for j,row in enumerate(vals,1):
        for q,it in enumerate(row):
            r=2*j*math.pi
            plain=-4*math.pi/r**2
            power=32*math.pi*(r*r-15)/r**6
            assert abs(plain+it['c']*power)<1e-12
            assert abs((plain+it['chosen']*power)/abs(plain)-it['sum'])<1e-12
    print("All 1608 mixture settings checked.",flush=True)
    obj=p.evaluate('''() => {
      let count=0,err=0,small=1e6,dist=1000;
      for(let j=0;j<6**6;j++){
        let w=Array.from({length:6},(_,n)=>Math.floor(j/6**n)%6);
        const {v,volume}=coordinates(w);
        small=Math.min(small,volume);
        for(let i=0;i<6;i++) {
          const [a,b]=ends[i];
          const ell=Math.hypot(...v[a].map((x,k)=>x-v[b][k]));
          err=Math.max(err,Math.abs(ell-roots[w[i]]));
        }
        count++;
        if(j%93===0 || j===6**6-1)for(let a=-180;a<180;a+=2){
          const q=project(v,a);
          for(let [i,k] of ends)dist=Math.min(dist,Math.hypot(q[i][0]-q[k][0],q[i][1]-q[k][1]));
        }
      }
      return {count,err,small,dist};
    }''')
    print("Geometry checks",obj,flush=True)
    assert obj['count']==46656 and obj['err']<1e-12 and obj['small']>7600 and obj['dist']>40


def test(page_path,out):
    out.mkdir(exist_ok=True,parents=True)
    with sync_playwright() as pw:
        browser=pw.chromium.launch(executable_path=shutil.which('chromium'),headless=True,args=['--disable-dev-shm-usage'])
        for w in [1250,390,320,350,460,540,585,586,778,820,821,950]:
            p=browser.new_page(viewport={'width':w,'height':1180})
            errors=[]; requests=[]
            p.on('pageerror',lambda e:errors.append(str(e)))
            p.on('console',lambda e:errors.append(e.text) if e.type=='error' else None)
            p.on('request',lambda r:requests.append(r.url) if r.url.startswith('http') else None)
            p.set_content(page_path.read_text());p.evaluate('document.fonts.ready')
            ui=lambda k:p.locator('#'+k)
            def check():
                issues=p.evaluate('''() => ({W:document.documentElement.scrollWidth, over:[...document.querySelectorAll("div,button,section,span,h1,p,header,main,output,aside,tr,summary,label,small")].filter(el=>el.clientWidth>0&&el.scrollWidth>el.clientWidth+2).map(el=>[el.id||el.className,el.tagName,el.textContent.slice(0,20),el.clientWidth,el.scrollWidth])})''')
                assert not errors and not requests,(errors,requests)
                assert issues['W']<=w and not issues['over'],(w,issues)
            def shot(f):
                check()
                if w in (1250,390):p.screenshot(path=str(out/f'{f}-{w}.png'),full_page=True)
            def click(k):p.locator(k).click(timeout=4000)
            def panel(k):click(f'[data-panel="{k}"]')
            def value(k,v):ui(k).evaluate('(a,v)=>{a.value=v;a.dispatchEvent(new Event("input"))}',str(v))
            shot('a')
            assert ui('length').text_content()=='42.387914'
            click("#uniform");assert p.evaluate('state.weights.every(x=>x===0)')
            click("#varied");assert p.evaluate('state.weights.every((x,j)=>x===j)')
            click("#edges button:nth-child(3)");click("#powers button:last-child")
            assert ui('length').text_content()=='40.318893'
            ui('turn').focus();p.keyboard.press("ArrowRight");assert p.evaluate("state.turn")==-16
            value('turn',-178);click('#reset');assert p.evaluate("state.turn")==-17
            click("#shape summary");check()
            click('#inspect');assert p.evaluate('state.focusK')==5
            click('#slice-powers button:first-child');p.evaluate('window.scrollTo(0,0)');shot('b')
            assert ui('total').text_content()=='≈ 0',ui('total').text_content()
            for u in (-110,0,120):value("offset",u);check()
            click("#zero");assert ui('total').text_content()=='≈ 0'
            click("#slice summary");check()
            panel('mix');p.evaluate('window.scrollTo(0,0)');shot('c')
            for n in (1,8):
                value('step',n)
                for q in (0,10,100,200):
                    value('balance-scale',q);check()
                    assert abs(float(ui('combined').text_content().replace("−","-"))-(q-100)/100)<1e-5
            click('#rebalance');assert ui("combined").text_content()=='0.000'
            click("#mix summary");check()
            panel("shape");check()
            if w==1250:numeric(p)
            print(w,'OK',flush=True)
            p.close()
        browser.close()
if __name__=="__main__":
    test(Path(sys.argv[1]), Path(sys.argv[2]))
