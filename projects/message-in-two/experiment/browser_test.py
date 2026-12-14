from playwright.sync_api import sync_playwright
from pathlib import Path
study=Path(__file__).parent/'screens'
study.mkdir(exist_ok=True)
out=Path(__file__).parent
import json
def test():
    with sync_playwright() as pw:
        browser=pw.chromium.launch(executable_path='/usr/bin/chromium',headless=True,args=['--disable-dev-shm-usage'])
        for w in [1280,868,825,390,320]:
            page=browser.new_page(viewport={'width':w,'height':1130})
            errors=[];requests=[]
            page.on('pageerror',lambda e:errors.append(str(e)))
            page.on('console',lambda e:errors.append(e.text) if e.type=='error' else None)
            page.on('request',lambda r:requests.append(r.url) if r.url.startswith('http')else None)
            page.set_content((out/'Encode.html').read_text())
            page.evaluate("document.fonts.ready")
            ui=lambda i:page.locator('#'+i)
            def sw():
                return page.evaluate('document.documentElement.scrollWidth')
            def width():
                assert sw()<=w,(w,sw())
                assert not requests and not errors,(requests,errors)
            def check(n,peek,inp,mode='text'):
                m=4 if mode=='text' else int(mode)
                assert ui('problem').text_content()==''
                assert ui('walk').is_visible()
                got=list(map(int,ui("digits").input_value().split()))
                a=[(b>>j)&3 for b in inp.encode('utf8') for j in (6,4,2,0)] if mode=='text' else list(map(int,inp))
                assert len(got)==len(a) and all(x%m==i for x,i in zip(got,a))
                B=[None,5,29,110 if peek else 111,371 if peek else 374][m]
                assert max(got)<=B
                assert ui('decodeEcho').text_content()==inp
                assert ui('stepcount').text_content()==f'{n} / {len(a)}'
                assert page.locator('#tiles [aria-pressed=true]').get_attribute('data-i')==str(n)
                assert ui("modulo").text_content()==f'{got[n-1]} = {a[n-1]} + {m} × {got[n-1]//m}'
                width()
                return got
            d=check(6,True,'Lyra')
            assert d[5:7]==[235,2]
            page.screenshot(path=str(study/f'msg{w}.png'))
            ui('delay').select_option('0')
            assert check(6,False,'Lyra')[5:7]==[231,374]
            ui('next').click()
            check(7,False,'Lyra')
            ui('range').press('End')
            check(16,False,'Lyra')
            assert ui('next').is_disabled()
            ui('prev').click()
            check(15,False,'Lyra')
            ui('range').press('Home')
            check(1,False,'Lyra')
            assert ui('prev').is_disabled()
            for msg in ['Alpöge','π','Lean','2','<b>&',' \n A π','🍎'*10]:
                ui('word').fill(msg)
                check(1,False,msg)
                ui('range').press('End')
                check(4*len(msg.encode('utf8')),False,msg)
                ui('range').press('Home')
            ui('walk').locator('summary').click()
            ui('range').press('End')
            width()
            ui('word').fill('A'*41)
            assert ui('walk').is_hidden() and ui('use').is_disabled()
            assert '41 bytes' in ui('problem').text_content()
            ui('word').fill('')
            assert ui('walk').is_hidden()
            page.locator('#samples button').first.click()
            check(6,False,'Lyra')
            ui('received').fill('99999 8')
            assert 'Each UTF-8 byte' in ui('decoded').text_content()
            ui('received').fill('0 215 0 206')
            assert ui('decoded').text_content()=='Recovered 2'
            ui('use').click()
            assert ui('decoded').text_content()=='Recovered Lyra'
            ui('pickAll').click()
            assert ui('digits').evaluate("el=>el.selectionEnd-el.selectionStart===el.value.length")
            ui('delay').select_option('1')
            for m in (4,3,2,1):
                ui('mode').select_option(str(m))
                for b in page.locator('#samples button').all():
                    b.click()
                    s=ui('word').input_value()
                    check(min(6,len(s)),True,s,str(m))
                    ui('range').press('End')
                    check(len(s),True,s,str(m))
                ui('word').fill(str(m))
                assert ui('walk').is_hidden() and ui('problem').text_content()
                ui('word').fill(str(m-1)*160)
                ui('range').press('End')
                check(160,True,str(m-1)*160,str(m))
                ui('word').fill('0'*161)
                assert ui('walk').is_hidden()
            ui('mode').select_option('text')
            ui('word').fill('<img src=x onerror=alert(1)>')
            ui('received').fill('<script>')
            assert 'Separate' in ui('decoded').text_content()
            assert page.locator('img').count()==0
            width()
            page.close()
            print('pass',w,'px, all alphabets, both delays, input boundaries, decoder, keyboard, offline',flush=True)
        browser.close()
if __name__=='__main__':test()

