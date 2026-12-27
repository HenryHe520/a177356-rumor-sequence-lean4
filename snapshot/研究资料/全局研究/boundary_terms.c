/* Four independent exact recurrences, evaluated at each physical index.
 * Counts selected terms and visits to 0,1,2 without any reset.
 * Caller ensures 0 <= x <= m < 2^58 and length <= 2^29.
 */
#include <stdint.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif

typedef uint64_t U;
typedef U Vec __attribute__((ext_vector_type(4)));

API void count_four(const U *layer, const U *start, U len, U *out) {
    Vec m={layer[0],layer[1],layer[2],layer[3]};
    Vec x={start[0],start[1],start[2],start[3]};
    Vec wt={0}, small={0};
    for (U i=0; i<len; ++i) {
        m += 1;
        Vec z = x+x;
        Vec mask=(Vec)(z>=m);
        x=z-(m&mask);
        wt -= mask;
        small -= (Vec)(x<=2);
    }
    for (int i=0;i<4;i++) {
        out[3*i]=x[i];
        out[3*i+1]=wt[i];
        out[3*i+2]=small[i];
    }
}
