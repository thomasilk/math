"""UI checks for the offline demo. Needs Playwright and Chromium."""
from pathlib import Path
import argparse,shutil
from playwright.sync_api import sync_playwright
def test(page_path,out):
    out.mkdir(exist_ok=True,parents=True)
    with sync_playwright() as pw:
        browser=pw.chromium.launch(executable_path=shutil.which('chromium'),headless=True,args=['--disable-dev-shm-usage'])
        for w in [1250,880,810,650,390,320]:
            p=browser.new_page(viewport={'width':w,'height':1110})
            errors=[]; requests=[]
            p.on('pageerror',lambda e:errors.append(str(e)))
            p.on('console',lambda e:errors.append(e.text) if e.type=='error' else None)
            p.on('request',lambda r:requests.append(r.url) if r.url.startswith('http') else None)
            p.set_content(page_path.read_text());p.evaluate('document.fonts.ready')
            ui=lambda k:p.locator('#'+k)
            def check():
                issues=p.evaluate('''() => ({W:document.documentElement.scrollWidth, over:[...document.querySelectorAll("div,button,section,table,span,h1,p,header,main,output")].filter(a=>a.clientWidth>0 && a.scrollWidth-a.clientWidth>2 && !a.closest("[hidden]")).map(a=>[a.id,a.className,a.clientWidth,a.scrollWidth,a.textContent.slice(0,45)])})''')
                assert not errors and not requests,(errors,requests)
                assert issues['W']<=w and not issues['over'],(w,issues)
            def shot(f):
                check()
                if w in (1250,390):
                    p.screenshot(path=str(out/f'{f}-{w}.png'),full_page=True)
            def click(k):p.locator(k).click(timeout=2500)
            def enter(k,val): ui(k).evaluate('(a,v)=>{a.value=v;a.dispatchEvent(new Event("input"))}',str(val))
            def panel(k):click(f'[data-panel="{k}"]')
            shot('a')
            assert '2 to 4' in ui('numbers').inner_text()
            for t,l,u in [(0,8,8),(20,4,8),(30,2,4),(60,1,2),(72,1,1)]:
                click(f'[data-t="{t}"]');click('[data-seed="7"]')
                assert p.locator('.tile.in').count()==l and p.locator('.tile.out').count()==u-l
            p.locator('#price details').evaluate_all('(a)=>a.forEach(k=>k.open=true)')
            for mode in ['parity','mixed','prefix','pairs']:
                ui('mode').select_option(mode)
                enter('p1',21);enter('p2',43);enter('p0',72)
                assert p.locator('.tile').count()==8 and ui('pv').inner_text()=='Mixed'
                check()
            assert p.locator('#latinTable .cell').count()==81
            panel('budget')
            assert ui('msg').input_value()=='37' and '64 possible messages' in ui('indexHint').inner_text()
            assert '101' in ui('fiveN').inner_text() and p.locator('[data-five]').count()==32
            assert '164 messages' in ui('optLine').inner_text()
            shot('b')
            click('#optimal summary');click('#optLast')
            assert ui('optIndex').input_value()=='163'
            assert 'A = 5, B = 1, C = 1' in ui('optWords').inner_text()
            click('#optNext')
            assert ui('optIndex').input_value()=='0'
            enter('len',6)
            assert '512 messages' in ui('optLine').inner_text() and 'reaches' in ui('optGap').inner_text()
            enter('len',5)
            check()
            click('#sixth')
            assert p.locator('[data-five]').count()==4
            click('[data-five="163"]')
            assert ui('fiveTracks').inner_text()=='00101 · 00001 · 00001'
            click('#nextSlice')
            assert ui('fiveN').inner_text()=='0'
            enter('fiveIdx',64)
            click('[data-five="95"]')
            assert 'A = 2, B = 5, C = 3' in ui('fiveInfo').inner_text()
            click('#restart');check()
            click('[data-budget="7,18,13"]');enter('len',12)
            p.locator('#budget details').evaluate_all('(l)=>l.forEach(a=>a.open=true)');check()
            click('[data-budget="24,24,24"]');click('#lastMsg')
            assert ui('msg').input_value()=='68719476735'
            assert ui('words').inner_text().count('111')==12
            click('#optLast');assert ui('optIndex').input_value()=='68719476735'
            assert '4,095' in ui('optWords').inner_text()
            assert ui('optWords').inner_text().count('111')==12
            shot('b2')
            click('#nextMsg');assert ui('msg').input_value()=='0'
            enter('len',1);click('[data-budget="12,12,12"]')
            assert ui('nextMsg').is_disabled()
            enter('msg',2);assert 'Enter a whole number' in ui('words').inner_text()
            enter('msg',0);check()
            panel('counter')
            assert '448' in ui('witnessStats').inner_text() and 'fails' in ui('witnessStory').inner_text()
            shot('c')
            click('[data-n="5"]');assert 'still fits' in ui('witnessStory').inner_text()
            click('[data-n="7"]');assert 'fails' in ui('witnessStory').inner_text()
            click('#sixAll');click('[data-edge="0"]');assert 'M = 5' in ui('sixSet').inner_text()
            click('#star');assert 'including' in ui('sixStory').inner_text()
            click('#sixNext');enter('repeat',12)
            click('#nextColumn');click('#nextNoise')
            p.locator('#counter details').evaluate('(a)=>a.open=true');check()
            enter('repeat',1);click('#nextNoise');check()
            panel('price');check()
            assert p.locator('#priceChart svg').count()==1
            print('pass',w,'px',flush=True)
            p.close()
        browser.close()
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('page',type=Path,nargs='?',default=Path(__file__).with_name('Measure.html'))
    p.add_argument('out',type=Path,nargs='?',default=Path('screens'))
    opts=p.parse_args()
    test(opts.page,opts.out)

