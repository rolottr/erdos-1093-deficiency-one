# Proof details

Use natural numbers. Write G for the condition that all prime divisors of C(n,k) exceed k. We always require n ≥ 2k. Set m=n−i with 0≤i<k.

## Divisors

Put D=(k−i) C(k,i)=k!/(i!(k−1−i)!). Then

    C(n,k) D = C(n,i) (n−i) C(n−i−1,k−i−1).

Under G a k-smooth m is coprime to C(n,k), so m divides D. Conversely D divides k!, so any m dividing D is k-smooth. This also proves the equivalent criterion m divides k!, with the same hypotheses. The test in Core first checks G via the gcd of k! and the quotient of the falling product by k!. It then counts exactly the offsets where k! mod (n−i) is zero. It never forms a prime factor list for n−i.

In particular, each qualifying n is at most k!+k. Hence the set of pairs is infinite iff k is unbounded on that set. The equivalence in transfer uses the literal upstream goal on its left. Its right side requires arbitrarily large k with an offset and a divisor passing the exponent cuts and the exact test.

## No carries

For each prime p≤k and q=p^e, e≥1, the contribution of q in Legendre's formula for the valuation of C(n,k) is

    floor(n/q) − floor((n−k)/q) − floor(k/q)
      = 1[n mod q < k mod q]
      = 1[(n−k) mod q ≥ q−k mod q].

This is a nonnegative integer. All contributions must vanish for G. Testing through the first q>k suffices, since the low digits through this power already imply n mod q≥k and higher powers cannot decrease the residue. Equivalently, every base-p digit of n dominates that of k. Indeed the largest differing digit orders the two truncated integers, and comparing through every truncation tests each digit. If q divides m, then i mod q=n mod q, so every retained exponent must pass every lower truncation. No q>k can divide m because i<k. Conversely, constructing m from the retained prime powers gives a k-smooth integer, and the final G and size tests suffice for this marked position.

## Finite search

For each offset separately, search.cpp uses exponent choices 0 up to the last allowed power before the first failed truncation. This is a Cartesian product with no repetitions by unique factorization. It splits off up to twelve binary choices, retains the remaining product as A, and tabulates products B for those binary choices. A partial table triggers direct tests. A full table uses one bit per B. Each mask row x at a power q is true exactly when the digits through q of (x B+i) mod q dominate those of k mod q. The row index is A mod q. Taking the intersection of ten masks can only remove failures. Every surviving bit undergoes the full prime tests, even when some masks duplicate work. An empty set of surviving bits eliminates that whole block.

recount.cpp starts from the prime valuations of D via its three factorials. It cuts options where the number of multiples in k consecutive integers ending at residue i exceeds floor(k/q). That number is floor((k+q−1−(i mod q))/q). All admissible positions survive by the divisibility identity and Legendre's formula. Conversely every exponent allowed by the first program is available here. For a power q passing the truncation, floor(k/q)−floor(i/q)−floor((k−1−i)/q)=1, and all other contributions to the D valuation are nonnegative. It uses blocks of up to thirteen binary factors, compares (AB+i−k) mod q with q−(k mod q) for nine individual powers and tests every remaining position by counts of multiples. The partial-table path checks all positions. There is no probabilistic filter.

Both programs work on the two factors separately. No full-size product is needed to test residues. For k≤250 a table of twelve or thirteen factors has product below 250^13 < 2^104. Left products have explicit overflow checks. All prime powers tested are at most 250². Modular products in the final tests use at least 64 bits. Mask preparation uses moduli at most 512. The size test multiplies the factors only when both are small. Candidate totals fit in 128 bits, as even allowing 250 offsets, eight choices for each prime up to 15 and two per larger prime gives at most 250·8^6·2^53 possibilities (there are 53 primes up to 250).

Each raw case records k,i,A,B. check.py reconstructs n in arbitrary precision, compares all marked offsets grouped by (k,n), computes C(n,k) exactly, takes its gcd with k! and strips factors 2 through k from each term. It recomputes candidate totals separately. Empty files or summary counts alone cannot certify exclusions. Replay both enumerations for coverage. The programs share the mathematics, processor and compiler, but use separate prime generation, exponent bounds, block generation and acceptance code.

## Formal finite exclusion

For x=n−k represent the current progression by x=a+d t. A split at q=p^e with inverse u of d modulo q must have j=x mod q in 0,...,q−(k mod q)−1. The next base is a+d·((u(j+q−(a mod q))) mod q), and the next step is dq. The new parameter is floor(t/q). This accounts for every admissible x. At a leaf, a+d>B leaves only a to check for x≤B. Discard a<k or a>B, or give one failed prime-power test. The recursive Boolean test checks the inverse, primality, prime bounds and positive exponent. The Lean proof of soundness uses only necessary conditions. It places no trust in the program that selects the cuts. Combining the lower bound on n−k with the divisor bound eliminates every offset with D≤B for all n at the stated k.
