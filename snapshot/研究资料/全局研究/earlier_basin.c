/* Exact forward walks and complete inverse trees. h=Hbits at compile time. */
typedef unsigned int u32;
typedef unsigned long long u64;
#define CAT1(X) run##X
#define CAT(X) CAT1(X)
#define Hbits 8
#include "earlier_basin_body.h"
#undef Hbits
#define Hbits 32
#include "earlier_basin_body.h"
#undef Hbits
#define Hbits 64
#include "earlier_basin_body.h"
#undef Hbits
#define Hbits 128
#include "earlier_basin_body.h"
#undef Hbits
