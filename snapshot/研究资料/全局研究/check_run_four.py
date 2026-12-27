from route import compile_local
import ctypes as ct
U=ct.c_uint64


def direct(k,past):
    M=1<<k
    count=[0]*14
    for t in (range(1,M-k+1) if past else range(2,M+1,2)):
        s=M-k if past else M
        x=t
        a=''
        for n in range(s+1,M+12*k+1):
            b,x=divmod(2*x-1,n)
            x+=1
            a+=str(b)
            if a.endswith(('010','101')):break
            if n<=M:continue
            count[13]=max(count[13],n-M)
            if (n-M)%k==0:count[(n-M)//k]+=1
        x=t
        w=''
        for n in range(s+1,M+k):
            b,x=divmod(2*x-1,n)
            x+=1
            w+=str(b)
        if all('010' not in t0 and '101' not in t0 for t0 in (w[:M-s],w[M-s:])):
            count[0]+=1
    return count


def run():
    with compile_local('check_run_four') as lib:
        lib.check.argtypes=[ct.c_int,ct.c_int,ct.POINTER(U)]
        lib.check.restype=None
        for past in (0,1):
            print('past' if past else 'future only','k before 1k 2k 3k 4k max(up to 12k) best_z past_bits(0 if none)')
            for k in range(4,48 if past else 35):
                out=(U*16)()
                lib.check(k,past,out)
                if k<=15:
                    a=direct(k,past)
                    assert a==out[:14],(k,past,a,out[:14])
                print(k,*out[:5],out[13],2*(out[14]+1) if out[0] else '-',out[15],flush=True)


if __name__=='__main__':
    run()
