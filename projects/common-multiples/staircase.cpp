// An integer enclosure for the logarithmic excess E(n) of the LCM product.
// C++17 with GCC/Clang's 128-bit integer type. No floating point operations.
// All bounds and overflow checks are described in the accompanying note.
// SPDX-License-Identifier: Apache-2.0
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

using U = std::uint64_t;
using Wide = unsigned __int128;
using I = __int128;
constexpr U Q = U(1) << 62;
constexpr U decimals = 10'000'000'000ULL;
constexpr U block = U(1) << 17;

struct Interval {
    Wide lower = 0;
    U width = 0;
    void add(Interval b) { lower += b.lower; width += b.width; }
};

// A lower bound for Q times log((1+u)/(1-u)), where u = a/b <= 1/3.
// The shortfall is < 256 units, including the geometric tail.
static U logslope(U a, U b) {
    assert(a*3 <= b && b != 0);
    U z = Wide(a)*Q / b;
    U w = (Wide(z)*z) >> 62;
    U t = z, sum = 0;
    for (U j=1; j<=39; j+=2) {
        sum += t/j;
        t = Wide(t)*w >> 62;
    }
    return 2*sum;
}
const U L2 = logslope(1,3);

static Interval prime_log(U p) {
    const U k = 63-__builtin_clzll(p), base = U(1) << k;
    return {Wide(k)*L2 + logslope(p-base,p+base), 256*(k+1)};
}

// Return floor of V / D scaled by 10^10. Divide out the integer part first.
static std::int64_t scaled_floor(Wide x, Wide D) {
    return std::int64_t(x/D)*std::int64_t(decimals) + std::int64_t((x%D)*decimals/D);
}
static std::int64_t outward(I V, Wide D, bool upper) {
    if (V<0) return -outward(-V,D,!upper);
    auto q = scaled_floor(V,D);
    return q + (upper && ((Wide(V)%D)*decimals%D != 0));
}

int main(int argc, char **argv) {
    const U N = argc==1 ? 32768 : std::stoul(argv[1]);
    if (N<1 || N>32768) return 2;
    std::vector<bool> small(N+1,true);
    std::vector<U> primes;
    std::vector<std::pair<U,U>> powers;
    for (U p=2; p<=N; ++p) if (small[p]) {
        primes.push_back(p);
        for (U z=p*p; z<=N; z+=p) small[z]=false;
        for (U z=p*p; z<=N*N; z*=p) powers.emplace_back(z,p);
    }
    std::sort(powers.begin(),powers.end());
    std::vector<U> counts(N+1);
    std::vector<Interval> logs(N+1), prefix(block);
    std::vector<std::uint8_t> composite(block);
    Interval total;
    std::size_t next = 0;
    for (U lo=1; lo<=N*N; lo+=block) {
        const U hi = std::min(N*N,lo+block-1);
        std::fill(composite.begin(),composite.end(),0);
        if (lo==1) composite[0]=1;
        for (U p:primes) {
            if (p*p>hi) break;
            for (U v=std::max(p*p,((lo+p-1)/p)*p); v<=hi; v+=p)
                composite[v-lo]=1;
        }
        for (U x=lo; x<=hi; ++x) {
            if (!composite[x-lo]) total.add(prime_log(x));
            if (next < powers.size() && powers[next].first == x) {
                total.add(prime_log(powers[next].second));
                ++next;
            }
            prefix[x-lo]=total;
        }
        for (U n=1; n<=N; ++n) {
            if (n*n<lo) continue;
            if (n*n/2>hi) break;
            const U cube=n*n*n;
            const U start=std::max(n,1+cube/(hi+1));
            const U stop=std::min(n+n,cube/lo);
            for (U j=start; j<=stop; ++j) {
                const U x=cube/j;
                assert(lo<=x && x<=hi);
                logs[n].add(prefix[x-lo]);
                ++counts[n];
            }
        }
    }
    assert(next==powers.size());
    std::cout << "n,lower_times_1e10,upper_times_1e10\n";
    for (U n=1; n<=N; ++n) {
        assert(counts[n]==n+1-(n==1)); // L(0) = 1
        const Wide d=Wide(Q)*n*n;
        const I a=I(logs[n].lower)-I(n*n*n)*I(L2+256);
        const I b=I(logs[n].lower+logs[n].width)-I(n*n*n)*I(L2);
        auto low=outward(a,d,false), high=outward(b,d,true);
        assert(low<=high);
        std::cout << n << ',' << low << ',' << high << '\n';
    }
}

