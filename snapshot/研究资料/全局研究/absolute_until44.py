"""Validate and save the first segment up to 2^44 of the checked absolute trajectory."""
from route import here
from hashlib import sha256

file=here/"absolute_center37.tsv"
stop=1<<44
T=(1<<37)-20
M=353617531486
Z,H,J=2071605984630,8222637803616,9242825947646
stages=[M,608231808384,619986226720,969355365422,Z,H,J]
data=[]
with file.open("r",encoding="ascii") as source:
    for row in source:
        t,w=map(int,row.split())
        assert 0<t-(data[-1][0] if data else T)<=1<<32
        assert 0<=w<=t and (t-w)%2==0
        data.append((t,w))
        if t==stop:break
assert data[-1]==(stop,12711748114350)
events=[(t,w) for t,w in data if t>=M and w in (0,t-2)]
assert events==[(t,t-2) for t in stages]
b="".join(f"{t}\t{v}\n" for t,v in data).encode("ascii")
copy=here/"absolute_center37_44.tsv"
if not copy.exists():copy.write_bytes(b)
assert copy.read_bytes()==b
print("records",len(data),"digest",sha256(b).hexdigest(),"event layers",stages)
print("layer absolute distance",*data[-1],(stop+2-data[-1][1])//2)
print("after J steps",stop-J)
for k in (Z,H,J):print("unit start",k-1,"wait strictly above",stop-(k-1))
