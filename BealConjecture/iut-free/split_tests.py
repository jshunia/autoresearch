"""Certificate for the split extension. Negative controls fail the test only."""
from class_tests import cycle, pgcd, bernoulli, prime, order

def split_data(p):
    assert p%5==1 and prime(p) and p>5
    v=cycle(p)
    h=(p-1)//2
    a=h
    val=0
    while a%5==0:
        val+=1
        a//=5
    fs = [pgcd(bernoulli(v,s),[1]*h if s%2 else [1]+[0]*(h-1)+[1])
          for s in range(4)]
    eta=next(t for t in range(p) if (t*t-t-1)%p==0)
    h5=pow(eta,(p-1)//5,p)
    return fs,h5,order(5,p),val

def split_test(p,verbose=False):
    gs,h5,f,val=split_data(p)
    gen=gs[1]==[4,1] and gs[3]==[1]
    L_regular=gs[0]==[1] and gs[2]==[1]
    if verbose:
        print('p',p,'f',f,'gcds',gs,'eta^((p-1)/5)',h5,'v5(p-1)',val)
    return gen and h5!=1,gen and L_regular

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    # These controls distinguish failures of each individual hypothesis.
    assert split_test(31, True) == (False,False)
    assert split_test(41, True) == (False,False)
    assert split_test(61, True) == (True,False)
    assert split_test(991,True) == (False,True)
    for p in (71,191,271,311,331,431,491,811,911,1361,2141):
        assert split_test(p,True) == (True,True)
