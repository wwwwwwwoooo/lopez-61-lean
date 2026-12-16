# A Lean 4 counterexample to Lopez's Conjecture 6.1

[한국어](README.ko.md) · [Standalone proof](Lopez61.lean) · [Discovery and search](search/README.md) · [Verification log](verification.txt)

[Manuel Lopez's Conjecture 6.1](https://github.com/jmanuellb/erdos-635-lean/blob/4d13b854fa881343206737f6724e6ecfdefc695f/note/note.md#L198) proposes an exact formula related to Erdős Problem #635. The formula **underestimates the maximum by at least one** at

```text
t = 10^32
N = 523091811282223396869343721638232937860429880070403784704
```

For positive integers $t,N$, join $a<b$ in $\{1,\ldots,N\}$ when $b-a\ge t$ and $b-a$ divides $b$. Write $M(t,N)$ for the largest independent set size and $F_t(N)$ for the even vertices whose odd part is less than $t$. The verified inequality is

$$
M(t,N) > \lceil N/2\rceil + \alpha(G[F_t(N)]).
$$

Take a maximum independent subset of $F_t(N)$ together with all the odds. Three carefully chosen even numbers have just two odd neighbours between them, have no neighbours in $F_t(N)$ and are mutually independent. Removing the two odds and inserting the three evens gains one vertex. The proof never needs the numerical value of either maximum.

## AI use

OpenAI Codex developed the counterexample, wrote the Python search and Lean proofs, and prepared the documentation. The repository owner identifies the model used in this Codex session as **Astra 6.3**. Lean can verify the proofs without any AI service.

## Verify with Lean alone

With Lean 4.34.1 or 4.37.0 installed, run

```sh
lean Lopez61.lean
```

The file uses only Lean's implicit `Init` import. `Lopez61.not_conjecture61` refutes the proposed universal equality. `Lopez61.direct_counterexample` gives the literal parameters and quantifies over duplicate-free lists using arithmetic and divisibility.

- `bash verify.sh --fresh` replays the standalone proof and its dependencies in an empty kernel environment.
- `bash verify.sh --cross` uses the six checkers bundled with Lean 4.37.0 on Linux to check the exported conclusions.
- `bash search/check-range.sh` verifies [the exact threshold range](Thresholds.lean) for this exchange. At the same $N$, the smallest working threshold for these vertices is **15479362044417857045715362943950**.

The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The proofs use no `sorry`, `native_decide` or additional axioms.

## What about smaller counterexamples?

A [reproducible search](search/README.md) tested 6,644,672 ordered exponent triples. It found no smaller $N$ for the three-even, two-odd exchange with no neighbours in $F_t(N)$. This is a computational result for a restricted construction. **The global minimum remains unknown.**

## Mathlib formalization and stronger results

The [second formalization](Lopez/Lopez.lean) uses finite sets. With Elan, Git and network access for the initial dependency download, run

```sh
cd Lopez
bash verify.sh --fetch --fresh
```

Lean and Mathlib are pinned to v4.34.1. [Audit.lean](Lopez/Audit.lean) prints the definitions, conclusions and axiom dependencies.

| Theorem in namespace `Lopez` | Conclusion |
| --- | --- |
| `counterexample` | Strict inequality at the displayed parameters |
| `linear_gap` | For some fixed positive $a,b$, the gap at $(ka,kb)$ is at least $k$ for every positive integer $k$ |
| `interval_gap` | For all sufficiently large $N$ and every $t/N$ in a certain interval of positive width, the gap is at least $\lfloor N/d\rfloor$ for a fixed positive integer $d$ |
| `all_large_thresholds` | Every sufficiently large $t$ admits a counterexample for some $N$ |
| `all_large_lengths` | Every sufficiently large $N$ admits a counterexample for some $t$ |

The exact formula, the special case $t=2$ and the fixed-$t$ asymptotic estimate are distinct questions. The counterexample concerns the exact formula in general. It is compatible with [Volokitin's logarithmic estimate](https://github.com/jeckside/erdos-635/blob/102e7f237264d8af61888486222612282bebdc93/README.md) for fixed $t$. No priority claim is made.
