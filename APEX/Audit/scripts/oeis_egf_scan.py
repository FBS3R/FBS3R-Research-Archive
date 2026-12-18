# Scan an OEIS data dump (github.com/oeis/oeisdata, seq/ directory) for e.g.f.s that are roots/powers of
# exponential polynomials (sqrt(...cos/exp...) or (...)^(p/q)) and print their congruence/periodicity comments.
# Usage: python3 -I oeis_egf_scan.py <oeisdata>/seq
import os,re,sys
root=sys.argv[1]
def args_of(s,start):
    # s[start]=='(' ; return content up to matching paren
    d=0
    for i in range(start,len(s)):
        if s[i]=='(': d+=1
        elif s[i]==')':
            d-=1
            if d==0: return s[start+1:i], i
    return None, None
trans=re.compile(r'(exp|cos|sin|cosh|sinh|tan|sec|cot|csc)\(')
bad=re.compile(r'(log|LambertW|arc|Sum|Product|Bessel|zeta|hypergeom|[A-Z]\d{6}|\bk\b|\bn\b|\bm\b|\by\b)')
res=[]
for d in sorted(os.listdir(root)):
    p=os.path.join(root,d)
    if not os.path.isdir(p): continue
    for f in os.listdir(p):
        if not f.endswith('.seq'): continue
        t=open(os.path.join(p,f),encoding='utf8',errors='ignore').read()
        lines=t.split('\n')
        found=None
        for l in lines:
            if not (l.startswith('%N') or l.startswith('%F')): continue
            body=l[11:]
            i=body.lower().find('e.g.f')
            if i<0: continue
            e=body[i:]
            e=e.split(':',1)[1] if ':' in e[:12] else e[6:]
            e=re.split(r'(\. |\.$| - _|, where|; | \(|, omitting|, with)',e)[0]
            if bad.search(e): continue
            ok=False
            for m in re.finditer(r'sqrt\(',e):
                a,_=args_of(e,m.end()-1)
                if a and 'x' in a and trans.search(a): ok=True
            for m in re.finditer(r'\)\s*\^\s*\(?\s*-?\d+\s*/\s*\d+',e):
                ok=ok or bool(trans.search(e))
            if ok: found=e.strip(); break
        if found:
            C=[l[11:] for l in lines if l.startswith('%C') and re.search(r'(==|congruent|\(mod|\bmod\b|period)',l,re.I)]
            res.append((f[:-4],found,C))
print(len(res))
for a,e,C in res:
    print(a,'|',e[:120],'|',' // '.join(c[:140] for c in C))
