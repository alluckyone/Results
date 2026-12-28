"""Check raw cycle witnesses and all independently enumerated statuses."""
import argparse,json,hashlib
from pathlib import Path
def main():
    p=argparse.ArgumentParser()
    p.add_argument('directory',type=Path,nargs='?',default=Path(__file__).parent)
    p.add_argument('--all',action='store_true')
    a=p.parse_args()
    missing=(728,733,744,749);gap=(732,734,738)
    orders=range(725,752) if a.all else (726,728,732)
    for n in orders:
        j=json.loads((a.directory/f'example-{n}.json').read_text())
        assert (j['a'],j['b'],j['n'])==(51,94,n)
        assert j['F']==(n not in missing)
        assert j['H']==(n not in missing+gap)
        assert j['F']==bool(j['Fcycles']) and j['H']==bool(j['Hcycles'])
        for cycs in (j['Fcycles'],j['Hcycles']):
            if cycs is None:continue
            assert sorted(x for c in cycs for x in c)==list(range(n))
            assert all(len(c)>=3 and all(abs(x-y) in (51,94)
                for x,y in zip(c,c[1:]+c[:1])) for c in cycs)
        assert not j['H'] or len(j['Hcycles'])==1
        if not j['F']:assert len(j['Fseeds'])==(1<<j['cut_edges'])-1
        if j['F'] and not j['H']:assert len(j['Hseeds'])==(1<<j['cut_edges'])-1
    print('Example record and positive witness checks:',len(orders),'orders')
    print('Negative verdicts require example_frontier.py replay; stored exhaustion records alone are not formal proofs.')
if __name__=='__main__':main()
