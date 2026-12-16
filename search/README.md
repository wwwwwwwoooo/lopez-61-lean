# How the three vertices were found

[English overview](../README.md) · [Search code](triples.py) · [Search output](results.txt) · [Lean threshold proof](../Thresholds.lean)

## Why powers of two enter the search

Write an even number as $x=2^a u$ with $u$ odd. An odd neighbour must be $x\pm d$ for an odd divisor $d$ of $u$ with $d\ge t$. If $u\ge t$, the lower neighbour $x-u$ is forced. The upper neighbour $x+u$ is also forced whenever it is at most $N$.

The aim was to insert three independent even vertices while sacrificing just two odds. This also requires keeping all vertices of $F_t(N)$ available. Sharing neighbours gives the following pattern, where each line lists the forced neighbours coming from the full odd part.

```text
x₁ = A u      L = x₁ − u
x₂ = B v      L = x₂ − v      H = x₂ + v
x₃ = C w                      H = x₃ − w
```

Here $A=2^a$, $B=2^b$, $C=2^c$. Matching the two occurrences of each odd vertex forces

$$
(A-1)u=(B-1)v,\qquad (C-1)w=(B+1)v.
$$

For each exponent triple the least possible positive $v$ is therefore

$$
v=\operatorname{lcm}\left(\frac{A-1}{\gcd(A-1,B-1)},\frac{C-1}{\gcd(C-1,B+1)}\right).
$$

This determines $u,w$. We set $N=\max(Au,Bv,Cw)$ so that all three vertices fit and as few extra neighbours as possible enter the interval.

## How the parameters emerged

The initial search scanned $b$ upwards, trying $a$ within twelve exponents below $b$ and $a\le c\le b+1$. It looked for a threshold larger than every proper divisor of the three odd parts but at most their minimum. This leaves only the full odd parts to check for odd neighbours. Even neighbours still matter.

For example, $(13,17,14)$ gives $N=5863659364352$. At $t=16646018$ the middle vertex is adjacent to two even vertices in $F_t(N)$ with odd parts 11180715 and 11182731. This defeats the proposed exchange.

At **$(61,67,62)$** the overlaps work and all the even neighbours pass. The least common multiple simplifies to $v=(A-1)(C-1)/3$. The other odd parts are $u=(B-1)(C-1)/3$ and $w=(A-1)(B+1)/3$. The original proof uses $10^{32}$ as a convenient round number inside the admissible range.

## How far can the threshold move?

For the fixed triple, interval length and excluded odds, [`Lopez61.Range.exact_range`](../Thresholds.lean) proves that the exchange conditions hold exactly for the following inclusive range.

```text
15479362044417857045715362943950 ≤ t ≤ 886151997189943914116283202246716075
```

- Below the lower endpoint, $d=w/7327657$ produces a third odd neighbour $x_3-d$.
- Above the upper endpoint, while $t\le v$, the even neighbour $x_2-d$ for $d=340282366920938463315800654842091798528$ belongs to $F_t(N)$. Its odd part is the upper endpoint. For $t>v$, the middle vertex itself belongs to $F_t(N)$.

`Lopez61.Range.range_counterexample` proves the strict improvement for every threshold in the interval. The failure of this exchange outside that range leaves open other counterexamples at those parameters.

## What the exhaustive search covers

Consider any three distinct independent even vertices outside $F_t(N)$ with at most two odd neighbours in total and no neighbours in $F_t(N)$. The pattern above covers every such triple, up to relabelling.

1. Two vertices with the same forced lower neighbour $L$ cannot both have their upper neighbours outside the interval. Their odd parts are $L/(2^i-1)$ for distinct exponents $i$, so the larger odd part is more than twice the smaller. The upper neighbour of the smaller one lies below the larger vertex.
2. Thus at least one vertex has both neighbours in the interval. Its two neighbours determine its midpoint uniquely. Each remaining vertex has only a lower neighbour from its full odd part, and those two lower neighbours must differ by step 1. This forces the displayed pattern.
3. Any other integral solution of the matching equations multiplies the primitive triple by a common odd integer $r$. If a scaled triple works at threshold $t$, the primitive one works at $\lceil t/r\rceil$ after reducing the interval to its largest vertex. Every forbidden edge downstairs would multiply to an edge upstairs. Parity is preserved and odd parts multiply by $r$, so forbidden neighbours in $F$ would also lift.
4. The current $N$ lies between $2^{188}$ and $2^{189}$. Every candidate with no larger interval has $1\le a,b,c\le188$. The program checks all $188^3$ ordered choices.

For each candidate the program first removes repetitions, oversized triples and thresholds ruled out by internal edges or obvious extra odd neighbours. It then enumerates every divisor $d$ of each remaining vertex and tests both signs. An additional odd neighbour rules out $1\le t\le d$. An even neighbour $y$ rules out precisely $\operatorname{oddpart}(y)<t\le d$. Subtracting these integer intervals gives all surviving thresholds.

The only surviving ordered exponent triple was $(61,67,62)$. This evidence for minimality within the stated family comes from Python. Lean checks the successful witness and its exact threshold range. The global minimum could be smaller, for example through a larger exchange or by avoiding just the neighbours of one carefully chosen maximum independent subset of $F_t(N)$.

## Reproduce from the repository root

```sh
python3 -m pip install sympy==1.14.0
python3 search/triples.py > actual.txt
diff -u search/results.txt actual.txt
bash search/check-range.sh
```

The Python search and the Lean proof run independently. The Lean proof reads no search output.
