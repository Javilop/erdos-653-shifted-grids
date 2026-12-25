# A quantitative bound for the diversity of pinned distance counts

**Javi Lopez · 23 December 2026**

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Checks](checks) · [Public runs](https://github.com/Javilop/erdos-653-shifted-grids/actions)

In a set of $n$ points in the Euclidean plane, let each point count the distinct distances it sees to the other points. Let $g(n)$ be the largest possible number of *different counts* in a single such set. Theorem 1 proves, for every sufficiently large integer $n$,

$$
0 \le n-g(n) \le n\exp\bigl(-c(\log\log n)^{1/3}\bigr)
$$

for some absolute $c>0$. The bound is asymptotic. It is not a practical estimate for small sets.

## Relation to Erdős #653

The qualitative answer $g(n)=(1-o(1))n$ predates this paper. [The record for gus](https://erdosproblems.ai/wiki/problems/distance_problems/E0653/claims/2026_09_15_gus) identifies the September 2026 Conjectures.io solution and the exposition by Liam Kruer and Jensen Kohlmeyer. See also the [replay receipt](https://erdosproblems.ai/wiki/library/number_theory/conjectures_io_2026_lean_solutions_erdos_problems/evidence/verify/receipt_e0653_257ce6dd) and the [later Left to Solve formalization](https://lefttosolve.com/p/Erdos653.erdos_653) by MrSeizy and wtho704. The latter is available as three pinned files, [reduction](https://github.com/lefttosolve2/open-math-agents/blob/97cf008975ba3f5d3c55e653717791d8a53736e8/reductions/Erdos653.erdos_653.R2.lean), [H1](https://github.com/lefttosolve2/open-math-agents/blob/97cf008975ba3f5d3c55e653717791d8a53736e8/proofs/Erdos653.erdos_653.R2.H1.lean) and [H2](https://github.com/lefttosolve2/open-math-agents/blob/97cf008975ba3f5d3c55e653717791d8a53736e8/proofs/Erdos653.erdos_653.R2.H2.lean).

This paper gives an explicit upper bound on the deficit $n-g(n)$ with a self-contained written proof. It makes no claim to the first solution of [the original problem](https://www.erdosproblems.com/653). None of the earlier Lean proofs certifies this rate.

## How to read the construction

- **Section 1** bounds how often two vectors in a residue box give the same distance. There is a transition near a denominator of $(\log L)^{\log 2}$ for grids of side length $L$.
- **Section 2** encodes order by agreement at the first differing bit. This permits $2^{m+1}$ shifted grids with only $O(m)$ prime factors in the common denominator. Their high-denominator neighbor counts have just one tie.
- **Section 3** spreads the scores over disjoint intervals with a random linear term and row and column perturbations.
- **Sections 4 and 5** realize the individual corrections with midpoint pairs and count all the extra points, including padding to exactly $n$.

## Reproduction

Use Bash and Python 3.10 or later with the standard library. Run from the repository root with assertions enabled.

```bash
sha256sum --check SHA256SUMS     # macOS also supports shasum -a 256 -c SHA256SUMS
bash checks/verify.sh
bash checks/build.sh
```

The last command needs Poppler and either Tectonic or pdfLaTeX with the packages used by the paper. It builds in a temporary directory, checks the text of both PDFs and leaves the supplied PDF untouched. The manifest covers every tracked file except itself.

| Script | Finite checks |
| --- | --- |
| [comparison.py](checks/comparison.py) | 10,794 row pairs for $m=1,\ldots,6$ with scaled weights, 84 exact rational differences, four scalar-invariance tests and six deliberately corrupted inputs |
| [geometry.py](checks/geometry.py) | All 256 binary patterns for two small grids, a Euclidean test on 5,144 points with 147 observers, 2,180 equal-norm pairs and 18 kernel tests |
| [midpoints.py](checks/midpoints.py) | A separate midpoint implementation covering 533,216 observer assignments |

The small examples use convenient finite scales. They test identities and implementations. The proof of the rate is in the article. The large-$n$ argument is not formalized in Lean here.

A separate [verification guide](VERIFICATION-GUIDE-h9c3f2.md) derives the three analytic estimates, displays (1), (2) and (6), line by line with explicit constants. Lean proofs of their elementary lemmas are in [formal](formal) and further numerical checks are in [checks/analytic](checks/analytic).

## Credit and license

Javi Lopez directed the project. OpenAI Codex contributed extensively to the mathematical research, proof, review, software and writing. Code is distributed under [MIT](LICENSE). The article, original explanatory notes and test data are distributed under [CC BY 4.0](LICENSE-DATA). External work retains its own attribution and licensing.
