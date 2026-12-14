"""Optional independent exclusion of |Z|=27 in the last cubic--seventh cases."""
def seventh(n):
    n=abs(n)
    l,h=0,1<<((n.bit_length()+7)//7)
    while h-l>1:
        m=(l+h)//2
        if m**7<=n:l=m
        else:h=m
    return l**7==n

for p in (11,13,17,19):
    A=3**p
    assert 121**7>A and 121**5>6*A
    tested=0
    for d in range(-120,121):
        if d%3==0:continue
        assert not seventh(d**14-3*A*d**7+3*A*A),(p,d)
        tested+=1
    print(p,tested,'coprime signed cases, zero hits')
