typedef unsigned long long W;
__declspec(dllexport) W trace(W layer, W end, W z, void (*hit)(W,W,W)) {
    while(layer<end && z){
        W before=z;
        ++layer;
        z=z+z;
        if(z>=layer)z-=layer;
        if(z<=2)hit(layer,z,before);
    }
    return z;
}
