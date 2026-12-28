"""Verify every status in the archived upper-band box; pack/repack a replay."""
import argparse,csv,hashlib
from upper_band_verdicts import predicted

def keys():
    for e in range(7,63):
        if e%3==0:continue
        for m in range(1,10):
            for r in (3,-3):
                a=2*(m+(r<0))*e+r;b=2*a-e
                for n in range(5*(a+b),8*b):
                    yield e,a,n

def pack(tsv):
    raw=bytearray((189981+3)//4)
    with open(tsv,newline='') as f:
        rows=csv.DictReader(f,delimiter='\t')
        for i,((e,a,n),row) in enumerate(zip(keys(),rows,strict=True)):
            assert (e,a,n)==tuple(int(row[x]) for x in ('e','a','n'))
            h,f=int(row['H']),int(row['F'])
            assert (h,f)==predicted(e,a,n)
            raw[i//4]|=(h+2*f)<<(2*(i%4))
    return bytes(raw)

def check(raw):
    assert len(raw)==47496
    totals=[[0]*4 for _ in range(2)]
    for i,(e,a,n) in enumerate(keys()):
        code=(raw[i//4]>>(2*(i%4)))&3
        h,f=predicted(e,a,n)
        assert code==h+2*f,(e,a,n,code,h,f)
        totals[e%2][code]+=1
    assert totals==[[28836,0,14016,52211],[47459,0,0,47459]]
    assert (raw[-1]>>2)==0
    print('upper certificate:',len(raw),'bytes,',i+1,'orders, SHA256',hashlib.sha256(raw).hexdigest())
    print('even/odd e [no cover, impossible, cover only, Hamiltonian]:',totals)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--replay')
    p.add_argument('--create',action='store_true')
    p.add_argument('--file',default='upper_verdicts.bin')
    a=p.parse_args()
    if a.create:
        assert a.replay
        raw=pack(a.replay);open(a.file,'wb').write(raw)
    else:raw=open(a.file,'rb').read()
    check(raw)
    if a.replay: assert pack(a.replay)==raw
if __name__=='__main__':main()
