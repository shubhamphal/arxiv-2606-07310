# arXiv:2606.07310: Eventual Growth Bounds on Infinite Monochromatic and Dense Sumsets

This repository provides a complete, self-contained Lean 4 and Mathlib formalization (together
with an accompanying 17-page paper at `paper/arxiv_2606_07310.pdf`) resolving Question 3.4 and
companion Question 3.3 of Felipe Hernandez and Luke Hetzel, *"On growth rates of infinite and
finite sumsets"* ([arXiv:2606.07310v1](https://arxiv.org/abs/2606.07310), submitted June 5, 2026,
Section 3.2, p. 7), in the negative and establishing exact necessary and sufficient lower-ratio
dichotomies across all functions $\mathcal{H} : \mathbb{N} \to \mathbb{N}$, all numbers of colors
$r \ge 2$, and all sumset arities $k \ge 2$.

## Mathematical Summary

Write $\mathbb{N} = \{1, 2, 3, \ldots\}$, $[N] = \{1, \ldots, N\}$, and
$\alpha_-(\mathcal{H}) = \liminf_{N \to \infty} \mathcal{H}(N)/N \in [0, \infty]$ for any function
$\mathcal{H} : \mathbb{N} \to \mathbb{N}$. Hernandez and Hetzel asked whether for every
non-decreasing $\mathcal{H} : \mathbb{N} \to \mathbb{N}$ tending to infinity there exists a
$2$-coloring of $\mathbb{N}$ (Question 3.4), or a subset $A \subseteq \mathbb{N}$ of lower natural
density $\underline{d}(A) = 1$ (Question 3.3), forcing
$\max\{|B \cap [N]|, |C \cap [N]|\} < \mathcal{H}(N)$ for all sufficiently large $N$ whenever
$B, C \subseteq \mathbb{N}$ are infinite and $B + C$ is monochromatic (respectively,
$B + C \subseteq A$). We prove:

1. **Question 3.4 dichotomy (`alpha_-(H) > 0`) and negative resolution.** For all $r \ge 2$,
   $k \ge 2$, and $\mathcal{H} : \mathbb{N} \to \mathbb{N}$, an $r$-coloring of $\mathbb{N}$
   forcing $\max_{1 \le j \le k} |B_j \cap [N]| < \mathcal{H}(N)$ eventually on all infinite sets
   $B_1, \ldots, B_k \subseteq \mathbb{N}$ with $B_1 + \ldots + B_k$ monochromatic exists if and
   only if $\alpha_-(\mathcal{H}) > 0$. When $\alpha_-(\mathcal{H}) = 0$, subsequence-density
   idempotent ultrafilters in $\beta\mathbb{N}$ yield $k$ pairwise disjoint infinite sets whose
   nonempty partial sumsets are all monochromatic and each exceeds $\mathcal{H}(N)$ infinitely
   often (and similarly in every syndetic set); an oscillating factorial step function shows that
   $\limsup_{N \to \infty} \mathcal{H}(N)/N = 1$ does not suffice. Conversely, a single explicit
   base-$r$ Borel-normal word $\chi_r$ with balanced color densities $1/r$ and explicit two-sided
   shifted-cylinder discrepancy forces $d(B_j) = 0$ for every summand, resolving Question 3.4 in
   the negative while witnessing every $\mathcal{H}$ with $\alpha_-(\mathcal{H}) > 0$.
2. **Question 3.3 dichotomy (`alpha_-(H) >= 1`), negative resolution, and three-phase separation.**
   For all $k \ge 2$ and $\mathcal{H} : \mathbb{N} \to \mathbb{N}$, a subset
   $A \subseteq \mathbb{N}$ with $\underline{d}(A) = 1$ achieving the analogous eventual bound on
   all infinite $B_1 + \ldots + B_k \subseteq A$ exists if and only if
   $\alpha_-(\mathcal{H}) \ge 1$. Thus Question 3.3 is also false, and the intermediate phase
   $0 < \alpha_-(\mathcal{H}) < 1$ strictly separates Question 3.4 from Question 3.3.
3. **Sharp universal dyadic parity ceilings.** The $2$-coloring
   $c_{\mathrm{dyad}}(n) = \lfloor \log_2 n \rfloor \bmod 2$ enforces
   $|B \cap [N]| \le \lfloor \lfloor \log_2 N \rfloor / 2 \rfloor + 1$ on all monochromatic IP-sets
   $\mathrm{FS}(B)$ (attained for all $N$ by $\{4^j : j \ge 0\}$) and
   $|B \cap [N]| \le b_0 (\lfloor \log_2 N \rfloor + 1)$ for any $b_0 \in B$ on all monochromatic
   distinct-pair or symmetric sumsets (matched in order on $B + B$ by $\{2^{2j+3} - 1 : j \ge 0\}$),
   separating symmetric from asymmetric monochromatic sumsets at $\lfloor \sqrt{N} \rfloor$.

## Key Declarations in `Arxiv260607310.lean`

All public declarations reside in namespace `Arxiv260607310`.

### Public Definitions (`#L65`--`#L178`)

- Growth, density, and problem predicates: `IsPosIntSet` ([`#L65`](Arxiv260607310.lean#L65)),
  `IsGrowthFunction` ([`#L70`](Arxiv260607310.lean#L70)),
  `prefixCount` ([`#L76`](Arxiv260607310.lean#L76)),
  `lowerGrowthRatio` ([`#L80`](Arxiv260607310.lean#L80)),
  `upperNaturalDensity` ([`#L84`](Arxiv260607310.lean#L84)),
  `lowerNaturalDensity` ([`#L88`](Arxiv260607310.lean#L88)),
  `HasNaturalDensity` ([`#L92`](Arxiv260607310.lean#L92)),
  `IsSyndeticPos` ([`#L96`](Arxiv260607310.lean#L96)),
  `IsMonochromaticKFold` ([`#L100`](Arxiv260607310.lean#L100)),
  `HasEventualColoringBound` ([`#L107`](Arxiv260607310.lean#L107)),
  `HasEventualDensityOneBound` ([`#L119`](Arxiv260607310.lean#L119)).
- Lexicon-power normal word, factorial step, and dyadic parity configurations:
  `blockLen` ([`#L130`](Arxiv260607310.lean#L130)),
  `stageReps` ([`#L134`](Arxiv260607310.lean#L134)),
  `stageLen` ([`#L138`](Arxiv260607310.lean#L138)),
  `stageStart` ([`#L142`](Arxiv260607310.lean#L142)),
  `stageOf` ([`#L146`](Arxiv260607310.lean#L146)),
  `normalWord` ([`#L153`](Arxiv260607310.lean#L153)),
  `factorialStep` ([`#L160`](Arxiv260607310.lean#L160)),
  `dyadicColoring` ([`#L166`](Arxiv260607310.lean#L166)),
  `finiteSums` ([`#L170`](Arxiv260607310.lean#L170)),
  `distinctPairSums` ([`#L174`](Arxiv260607310.lean#L174)),
  `selfSums` ([`#L178`](Arxiv260607310.lean#L178)).

### Exported Theorems

| Declaration | Location | Paper | Statement |
| --- | --- | --- | --- |
| `lowerGrowthRatio_pos_iff` | [`#L430`](Arxiv260607310.lean#L430) | Prop. 2.2(1) | `0 < lowerGrowthRatio H` iff eventual linear lower bound `m * H N >= N` |
| `lowerGrowthRatio_ge_one_iff` | [`#L536`](Arxiv260607310.lean#L536) | Prop. 2.2(3) | `1 <= lowerGrowthRatio H` iff eventual `(1 - eps)` linear lower bounds |
| `subseq_idempotent_partial_sumsets` | [`#L1247`](Arxiv260607310.lean#L1247) | Thm. 1.4(1) | Monochromatic partial sumsets of `k` disjoint infinite sets beating `H` i.o. when `alpha_-(H) = 0` |
| `syndetic_kfold_growth_unbounded` | [`#L1277`](Arxiv260607310.lean#L1277) | Thm. 1.4(2) | Syndetic `k`-fold sumset extraction beating `H` i.o. when `alpha_-(H) = 0` |
| `normalWord_lt` | [`#L1453`](Arxiv260607310.lean#L1453) | Thm. 1.5 | Range bound `normalWord r n < r` for all `r >= 2` |
| `normalWord_cylinder_discrepancy` | [`#L1925`](Arxiv260607310.lean#L1925) | Thm. 1.5(1) | Explicit two-sided shifted-cylinder discrepancy bound for `normalWord r` |
| `normalWord_cylinder_density` | [`#L2225`](Arxiv260607310.lean#L2225) | Thm. 1.5(2) | Exact natural density `r^{-m}` of every `m`-point shifted cylinder |
| `normalWord_color_density` | [`#L2335`](Arxiv260607310.lean#L2335) | Thm. 1.5(2) | Exact and lower natural density `1/r` of every color class of `normalWord r` |
| `normalWord_monochromatic_kfold_zero_density` | [`#L2392`](Arxiv260607310.lean#L2392) | Thm. 1.5(3) | Universal zero density of every summand in infinite monochromatic `k`-fold sumsets |
| `eventual_coloring_bound_iff` | [`#L2443`](Arxiv260607310.lean#L2443) | Thm. 1.3(1) | Exact all-`r`, all-`k` dichotomy `HasEventualColoringBound r k H <-> 0 < lowerGrowthRatio H` |
| `question_3_4_iff` | [`#L2499`](Arxiv260607310.lean#L2499) | Thm. 1.3(2) | Exact characterization of Question 3.4 (`Bool` colorings, `k = 2`) by `0 < lowerGrowthRatio H` |
| `not_question_3_4` | [`#L2599`](Arxiv260607310.lean#L2599) | Thm. 1.3(2) | Negative resolution of Question 3.4 of Hernandez and Hetzel |
| `factorialStep_no_coloring_bound` | [`#L2673`](Arxiv260607310.lean#L2673) | Thm. 1.3(3) | Admissible `factorialStep` with `limsup H(N)/N = 1` yet no eventual coloring bound |
| `density_one_partial_sumsets_upper_density_one` | [`#L2886`](Arxiv260607310.lean#L2886) | Thm. 1.6(2) | Upper-density-`1` partial sumsets inside every lower-density-`1` subset |
| `eventual_density_one_bound_iff` | [`#L3491`](Arxiv260607310.lean#L3491) | Thm. 1.6(1) | Exact all-`k` dichotomy `HasEventualDensityOneBound k H <-> 1 <= lowerGrowthRatio H` |
| `question_3_3_iff` | [`#L3546`](Arxiv260607310.lean#L3546) | Thm. 1.6(1) | Exact characterization of Question 3.3 (`k = 2`) by `1 <= lowerGrowthRatio H` |
| `not_question_3_3` | [`#L3603`](Arxiv260607310.lean#L3603) | Thm. 1.6(1) | Negative resolution of Question 3.3 of Hernandez and Hetzel |
| `three_phase_separation` | [`#L3632`](Arxiv260607310.lean#L3632) | Thm. 1.6(3) | Explicit separation of the `alpha_- = 0`, `0 < alpha_- < 1`, and `alpha_- >= 1` phases |
| `dyadicColoring_finiteSums_bound` | [`#L3776`](Arxiv260607310.lean#L3776) | Thm. 1.7(1) | Universal dyadic IP-set ceiling `floor(floor(log_2 N)/2) + 1` |
| `dyadicColoring_finiteSums_sharp` | [`#L3837`](Arxiv260607310.lean#L3837) | Thm. 1.7(1) | Simultaneous all-`N` equality on `{4^j : j >= 0}` |
| `dyadicColoring_distinctPairSums_bound` | [`#L3924`](Arxiv260607310.lean#L3924) | Thm. 1.7(2) | Universal dyadic distinct-pair ceiling `b_0 * (floor(log_2 N) + 1)` |
| `dyadicColoring_selfSums_sharp` | [`#L4006`](Arxiv260607310.lean#L4006) | Thm. 1.7(2)-(3) | Self-sumset witness `{2^(2j+3) - 1}` and symmetric-vs-asymmetric separation at `Nat.sqrt` |

Every exported theorem depends solely on `propext`, `Classical.choice`, and `Quot.sound`, with zero
`sorry`, zero custom axioms, and zero `maxHeartbeats` overrides.

## Repository Layout

- `Arxiv260607310.lean` -- standalone Lean 4 entry point (22 definitions, 22 exported theorems).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- standalone specification and official
  Lean `comparator` configuration (`enable_nanoda: true`) across all 22 exported theorems.
- `paper/arxiv_2606_07310.tex`, `paper/arxiv_2606_07310.pdf` -- self-contained 17-page AMS paper
  aligned 1-to-1 with `Arxiv260607310.lean`.
- `formalization.yaml` -- Palomar Registry (`v0.4`) metadata manifest
  (<https://submit.palomar-registry.org/>).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `docbuild/` -- pinned
  `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2` build and documentation configuration.
- `scripts/`, `test/`, `.github/` -- source hygiene, manifest validator, and CI workflows.

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

To verify kernel-level conformance with [`comparator`](https://github.com/leanprover/comparator):

```bash
lake env comparator comparator.json
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the Apache
License, Version 2.0 (`LICENSE`).
