"""Cross-check exact OEIS prefix counts by polynomial convolution, then search with Boolean sumsets."""
from collections import Counter
from pathlib import Path
import json,re
from forms import forms, F, scale, nat, q,c,h, pos, pr, ranged, pen

root=Path(__file__).parent
N=32768

def source(id):
    lines=(root/'sources'/('A'+id+'.seq')).read_text().splitlines()
    pref=[int(x) for row in lines if row[:2] in ('%S','%T','%U') for x in row[11:].strip(',').split(',') if x]
    offset=int(next(row[11:].split(',')[0] for row in lines if row[:2]=='%O'))
    return lines,offset,pref

def readsum(f,n):
    return (f.slope*n+f.intercept)*f.denominator

def counts(form,n):
    cap=readsum(form,n)
    coeff=[0]*(cap+1)
    coeff[0]=1
    for term in form.terms:
        nextc=[0]*(cap+1)
        for t,k in Counter(term(cap)).items():
            for v in range(cap-t+1):
                nextc[t+v]+=k*coeff[v]
        coeff=nextc
    return [coeff[readsum(form,i)] for i in range(n+1)]

def coverage(form,n):
    cap=readsum(form,n)
    terms=[t for grp in form.terms for t in getattr(grp,'independent',(grp,))]
    sets=sorted((sorted(set(t(cap))) for t in terms),key=len,reverse=True)
    mask=(1<<(cap+1))-1
    bits=1
    for vals in sets:
        new=0
        for v in vals:
            new|=bits<<v
        bits=new&mask
    raw=bits.to_bytes((cap+8)//8,'little')
    return [j for j in range(n+1) if not (raw[readsum(form,j)//8]>>(readsum(form,j)%8))&1]


def variants(i,lines):
    if i=='270969':
        return [(str(t),F(h,*(scale(q,k) for k in t))) for t in [(1,2,11),(1,2,12),(1,2,13),(2,3,5)]]
    if i=='349956':
        from forms import frac
        return [('m='+str(m),frac(m,[q,scale(q,2)],[h,scale(h,4)])) for m in (5,65,85)]
    if i=='350088':
        return [(str(t),F(pos(2),h,*(scale(h,k) for k in t))) for t in [(2,3,4),(2,3,8),(2,4,6),(2,4,7),(2,4,8),(2,4,11)]]
    if i=='262857' or i=='272979':
        coeffs=set(tuple(map(int,m)) for line in lines if line.startswith('%C') for m in re.findall(r'\((\d+),(\d+),(\d+),(\d+)\)',line))
        powers=(c,c,q,q) if i=='262857' else (q,q,c,h)
        assert len(coeffs)==(63 if i=='262857' else 49)
        return [(str(t),F(*(scale(term,k) for term,k in zip(powers,t)))) for t in sorted(coeffs)]
    if i=='270705':
        triples=[(j,1,k) for j in (1,2) for k in range(1,5)]+[(1,2,3),(3,1,4),(4,1,3)]
        return [(str(t),F(scale(ranged(lambda v:v*v*pen(v),signed=True),t[0]),scale(pr,t[1]),scale(pr,t[2]))) for t in triples]
    return [('OEIS defining form',forms[i])]

def compact(values):
    if len(values)<=32:return values
    return {'count':len(values),'first':values[:16],'last':values[-3:]}

def run():
    rows=[]
    exceptions={'257109':{1,2,10,26,31,34,47,59,166,278,451},'346643':{158},'347865':{744},'338696':{19}}
    for key in (root/'ids.txt').read_text().split():
        i=key[-6:]
        lines,off,prefix=source(i)
        form=forms[i]
        check=counts(form,off+len(prefix)-1)[off:]
        mismatches=[(j+off,x,y) for j,(x,y) in enumerate(zip(check,prefix)) if x!=y]
        if mismatches: print('source count differences',i,mismatches[:10],flush=True)
        bfile=root/'bprefix'/('A'+i+'.txt')
        bterms=[tuple(map(int,line.split())) for line in bfile.read_text().splitlines()]
        bcounts=counts(form,bterms[-1][0])
        berrors=[(n,bcounts[n],v) for n,v in bterms if bcounts[n]!=v]
        assert (not berrors and not mismatches) or i=='270705', (i,berrors[:5],mismatches[:5])
        var=variants(i,lines)
        certificates=[]
        for label,v in var:
            missing=coverage(v,N)
            # Domain and exceptions from the positivity component of the source entry.
            # For multi-parameter families the defining range begins at 0 or 1.
            first={'257109':1,'346643':0,'347865':0,'348890':0,'306614':1,'350088':1}.get(i, off)
            if i=='270969' or i=='262857' or i=='270705' or i=='272979':first=0
            for line in lines:
                if not line.startswith('%C'):continue
                match=re.search(r'a\(n\)\s*>\s*0 for (?:all |every )?n\s*(>=|>)\s*(\d+)',line)
                if match:
                    first=int(match[2])+(match[1]=='>')
                    break
            valid=lambda n:n>=first and n not in exceptions.get(i,set()) and (i!='257109' or n%3!=0) and (i!='348890' or n%16!=12) and (i!='306614' or n%8!=0)
            other=[n for n in missing if valid(n)]
            certificates.append({'form':label,'through':N,'missing_all':compact(missing),'domain_start':first,'missing_in_target_domain':compact(other)})
        rows.append({'id':key,'name':next(x[11:] for x in lines if x.startswith('%N')),'source':'https://oeis.org/A'+i,'desk':'https://lefttosolve.com/p/'+key,'source_count_offset':off,'exact_source_terms_matched':len(check)-len(mismatches),'exact_source_terms_examined':len(check),'source_count_disagreements':mismatches,'bfile_terms_checked':len(bterms),'bfile_mismatches':berrors,'variants_tested':len(var),'checks':certificates,'scope':'Finite representation-positivity search; uniqueness and other separate components require separate proof.'})
        print(i,len(check),len(var),certificates[0]['missing_in_target_domain'],flush=True)
    (root/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
if __name__=='__main__':run()
