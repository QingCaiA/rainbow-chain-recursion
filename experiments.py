"""Reproduce finite checks with Python 3.10+. Lean does not call this file."""
from collections import Counter
from heapq import heapify, heappop, heappush
from itertools import combinations
from random import Random


def ceil_root(n, p):
    lo, hi = 0, 1
    while hi ** p < n:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** p < n:
            lo = mid
        else:
            hi = mid
    assert (hi-1)**p < n <= hi**p
    return hi


def choose2(n):
    return n*(n-1)//2


def geometry(k, r):
    p = 2*r+1
    widths = [ceil_root(k**i, p) for i in range(p+1)]
    R = widths[1]
    u, v, s = widths[2*r], widths[r+2], widths[r+1]
    assert widths[0] == 1 and widths[-1] == k
    assert all(a <= b <= R*a for a, b in zip(widths, widths[1:]))
    assert s*v <= 4*k*R*R
    N = 4*k*R
    return widths[:-1], v, s, N, (8*r+5)*k*R


def plan(quota, n, r):
    """Return a compact edge oracle and an independently checked histogram."""
    k = len(quota)
    widths, v, s, N, start = geometry(k, r)
    u = widths[-1]
    assert n >= start and sum(quota) == choose2(n) and min(quota) >= 0
    heap = [(-m, i) for i, m in enumerate(quota)]
    heapify(heap)

    def pay(cost):
        rem, i = heappop(heap)
        assert cost >= 0 and rem+cost <= 0
        heappush(heap, (rem+cost, i))
        return i

    lock = pay(choose2(s)+s*(v-s))
    X = n-u-(len(widths)-1)*N
    assert X >= N and X*u >= k*k
    prefix = [u]*X
    for d in widths[-2::-1]:
        prefix.extend([d]*N)
    rem = [None]*len(prefix)
    for i in reversed(range(len(prefix))):
        rem[i] = pay(u+i-prefix[i])
    stars = [None]*u
    for j in reversed(range(v, u)):
        stars[j] = pay(j)
    for j in reversed(range(s+1, v)):
        stars[j] = pay(j-s)
    marks = [pay(d) for d in prefix]
    assert all(m == 0 for m, i in heap)

    def edge(i, j):
        if i > j:
            i, j = j, i
        assert 0 <= i < j < n
        if j < v:
            return lock if i < s else stars[j]
        if j < u:
            return stars[j]
        return marks[j-u] if i < prefix[j-u] else rem[j-u]

    counts = [0]*k
    for j in range(1, u):
        if j < v:
            counts[lock] += min(s, j)
            if s < j:
                counts[stars[j]] += j-s
        else:
            counts[stars[j]] += j
    for j in range(u, n):
        t = prefix[j-u]
        counts[marks[j-u]] += t
        counts[rem[j-u]] += j-t
    assert counts == quota
    if n <= 600:
        check = Counter(edge(x,y) for x,y in combinations(range(n), 2))
        assert [check[i] for i in range(k)] == quota
    return edge


def stress():
    rng = Random(910086)
    total = repeated = explicit = 0
    for r in (2, 3, 4, 5, 7, 12, 25):
        for k in (1, 2, 3, 8, 13, 31, 32, 33, 128, 129, 512, 513):
            w, _, _, _, start = geometry(k, r)
            for mode in range(3):
                n = start + (0 if mode == 0 else rng.randrange(17))
                edges = choose2(n)
                if mode == 0:
                    quota = [edges//k + int(i < edges % k) for i in range(k)]
                elif mode == 1:
                    quota = [0]*(k-1)+[edges]
                else:
                    marks = sorted([0, edges]+[rng.randrange(edges+1) for _ in range(k-1)])
                    quota = [b-a for a,b in zip(marks,marks[1:])]
                    rng.shuffle(quota)
                plan(quota, n, r)
                total += 1
                repeated += len(w) != len(set(w))
                explicit += n <= 600
    print(f"Exact ledger checks {total}, including repeated widths {repeated}")
    print(f"Explicit inspection of every edge for {explicit} small orders")


def sharp_example(r):
    """A finite stress test of the geometry alone, using fresh labels."""
    v, u = 4, 2*r
    left = list(reversed(range(4,u,2)))
    right = list(range(5,u,2))
    joints = left+[0,1]+right
    def needed(a,b):
        x = min(a,b)
        return 1 if x == 0 else max(v,x//2*2+2)
    tasks = [(needed(a,b), j) for j,(a,b) in enumerate(zip(joints,joints[1:]))]
    tasks.sort(reverse=True)
    widths = [u]*4+[t for t,j in tasks]
    assert all(t == 1 or t in range(v,u+1,2) for t in widths)
    outside = {j:u+4+i for i,(t,j) in enumerate(tasks)}
    n = u+len(widths)
    assert n == 4*r+1
    def edge(a,b):
        i,j=sorted([a,b])
        if j < v and i == 0:
            return 0
        if j < u:
            return j
        return 2*j+int(i >= widths[j-u])
    chain = [u,u+1,joints[0]]
    for i, b in enumerate(joints[1:]):
        chain.extend((outside[i],b))
    chain.extend((u+2,u+3))
    used = [edge(a,b) for j in range(0,len(chain)-1,2)
            for a,b in combinations(chain[j:j+3],2)]
    assert len(set(chain)) == 4*r-1 and len(set(used)) == 3*(2*r-1)
    # Form all rainbow triangles. First remove vertices at which two
    # triangles cannot be joined, using only actual colours and vertices.
    at = [[] for _ in range(n)]
    for tri in combinations(range(n),3):
        cs = frozenset(edge(a,b) for a,b in combinations(tri,2))
        if len(cs)==3:
            for a in tri:
                at[a].append((frozenset(tri)-{a},cs))
    candidates = {i for i in range(n) if any(not p & q and not a & b
                  for (p,a),(q,b) in combinations(at[i],2))}
    # A necessary condition is a path on 2r-1 candidate junctions
    # with distinct edge colours and each edge in a rainbow triangle.
    adj = {i:{j for p,_ in at[i] for j in p if j in candidates} for i in candidates}
    def walk(v,vertices,colours):
        if len(vertices) >= 2*r-1:
            return True
        return any(walk(z,vertices|{z},colours|{edge(v,z)})
                   for z in adj[v]-vertices if edge(v,z) not in colours)
    assert not any(walk(v,{v},set()) for v in candidates)
    print(f"Geometry r={r}, n={n}, candidate junctions={len(candidates)}, "
          f"explicit T{2*r-1}, search excludes T{2*r}")


def witness_arithmetic():
    P = 8*10**20
    for p in (7,9):
        R=2*P+1
        k=P*R**p+1
        n=R**(p+1)
        m=10**20*R**p
        groups=[R**(p-i) for i in range(4)]
        a,b=divmod(choose2(n)-m*sum(groups),k-4*m)
        assert P*R**p<=k and 2*k<=n and a>=0
        assert m*sum(groups)+(k-4*m)*a+b==choose2(n)
        assert max([a+int(b>0)]+groups)<=R**(p+2)
        print(f"Witness p={p}, exact total and caps verified, k has {len(str(k))} digits")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to retain assertions")
    stress()
    for r in range(2,6):
        sharp_example(r)
    witness_arithmetic()
    print("PASS finite examples only. The formal proof reads no experimental output.")
