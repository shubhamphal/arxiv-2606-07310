module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

namespace Arxiv260607310

/-!
# Growth Rates of Infinite Monochromatic and Dense Sumsets

We completely resolve Question 3.4 and companion Question 3.3 of Felipe Hernandez and Luke Hetzel
(*On growth rates of infinite and finite sumsets*, `arXiv:2606.07310v1`, Section 3.2, p. 7; cf.
Remark 1.2, p. 2) on eventual upper bounds for `max (|B ∩ [1, N]|) (|C ∩ [1, N]|)` over infinite
sumsets `B + C` in color classes of finite colorings of the positive integers and in subsets of
lower natural density `1`.

For every function `H : ℕ → ℕ`, let `lowerGrowthRatio H` denote the lower limit in `ENNReal` of
`(H N : ENNReal) / (N : ENNReal)` as `N → ∞`. We prove the following three-phase classification:

1. **All-color, all-arity dichotomy for Question 3.4** (`eventual_coloring_bound_iff`,
   `question_3_4_iff`, `not_question_3_4`): for all `r ≥ 2`, `k ≥ 2`, and `H : ℕ → ℕ`, there
   exists an `r`-coloring of the positive integers forcing `max_{1 ≤ j ≤ k} |B_j ∩ [1, N]| < H N`
   eventually on all infinite `B_1, ..., B_k ⊆ ℕ_{>0}` with `B_1 + ... + B_k` monochromatic if and
   only if `0 < lowerGrowthRatio H`.
   - When `lowerGrowthRatio H = 0`, we construct for every strictly increasing scale sequence `R`
     along which `H (R m) / R m → 0` the nonempty compact Hausdorff right-topological subsemigroup
     of `Ultrafilter ℕ` whose members all have positive upper density along `R`, obtain an
     idempotent ultrafilter via the Ellis-Numakura lemma, and extract pairwise disjoint infinite
     sets `B_1, ..., B_k` whose nonempty partial sumsets are all monochromatic of a single color
     while `|B_j ∩ [1, N]| > H N` infinitely often for each `j`
    (`subseq_idempotent_partial_sumsets`),
     with a parallel extension to syndetic sets (`syndetic_kfold_growth_unbounded`) and an explicit
     factorial step function showing that `limsup (H N / N) = 1` does not suffice
     (`factorialStep_no_coloring_bound`).
   - When `0 < lowerGrowthRatio H`, a single explicit arithmetic Borel-normal `r`-coloring
     `normalWord r` (whose color classes each have exact natural density `1 / r`, contrasting
     Remark 3.1 of Hernandez and Hetzel) satisfies exact shifted-cylinder normality with explicit
     two-sided discrepancy (`normalWord_cylinder_discrepancy`, `normalWord_cylinder_density`) and
     forces `d(B_1) = ... = d(B_k) = 0` on every infinite monochromatic `k`-fold sumset
     (`normalWord_monochromatic_kfold_zero_density`).
2. **All-arity dichotomy for Question 3.3 and three-phase separation**
   (`density_one_partial_sumsets_upper_density_one`, `eventual_density_one_bound_iff`,
   `question_3_3_iff`, `not_question_3_3`, `three_phase_separation`): for all `k ≥ 2` and
   `H : ℕ → ℕ`, there exists a subset `A ⊆ ℕ_{>0}` of lower natural density `1` forcing
   `max_{1 ≤ j ≤ k} |B_j ∩ [1, N]| < H N` eventually on all infinite `B_1, ..., B_k ⊆ ℕ_{>0}` with
   `B_1 + ... + B_k ⊆ A` if and only if `1 ≤ lowerGrowthRatio H`. In particular, the intermediate
   regime `0 < lowerGrowthRatio H < 1` strictly separates Questions 3.3 and 3.4.
3. **Symmetric and IP contrast under the universal dyadic parity coloring**
   (`dyadicColoring_finiteSums_bound`, `dyadicColoring_finiteSums_sharp`,
   `dyadicColoring_distinctPairSums_bound`, `dyadicColoring_selfSums_sharp`): the `2`-coloring
   `n ↦ floor(log_2 n) mod 2` forces `|B ∩ [1, N]| ≤ floor(log_2 N / 2) + 1` on every monochromatic
   finite-sums set `FS(B)` (attained for all `N ≥ 1` by `{4 ^ j}`) and
   `|B ∩ [1, N]| ≤ b_0 * (floor(log_2 N) + 1)` on every monochromatic distinct-pair sumset
   `B +_≠ B` (hence on `B + B`), separating symmetric and IP configurations from asymmetric
   `B_1 + ... + B_k` for every superlogarithmic sublinear growth function.
-/

/-! ## Public definitions -/

/-- A subset `A ⊆ ℕ` consists of positive integers (`A ⊆ {1, 2, ...}`). -/
def IsPosIntSet (A : Set ℕ) : Prop :=
  ∀ n ∈ A, 1 ≤ n

/-- An admissible growth rate `H : ℕ → ℕ` on the positive integers: positive-valued on `[1, ∞)`,
non-decreasing on `[1, ∞)`, and tending to `+∞` as `N → ∞`. -/
def IsGrowthFunction (H : ℕ → ℕ) : Prop :=
  (∀ N : ℕ, 1 ≤ N → 1 ≤ H N) ∧
    (∀ M N : ℕ, 1 ≤ M → M ≤ N → H M ≤ H N) ∧
    Filter.Tendsto H Filter.atTop Filter.atTop

/-- Counting function `|A ∩ [1, N]|` of a set `A ⊆ ℕ` on the initial interval `{1, ..., N}`. -/
noncomputable def prefixCount (A : Set ℕ) (N : ℕ) : ℕ :=
  Set.ncard (A ∩ Set.Icc 1 N)

/-- Extended-nonnegative-real lower growth ratio `liminf_{N → ∞} H(N) / N ∈ [0, ∞]`. -/
noncomputable def lowerGrowthRatio (H : ℕ → ℕ) : ENNReal :=
  Filter.liminf (fun N : ℕ => (H N : ENNReal) / (N : ENNReal)) Filter.atTop

/-- Upper natural density `limsup_{N → ∞} |A ∩ [1, N]| / N` of a set `A ⊆ ℕ`. -/
noncomputable def upperNaturalDensity (A : Set ℕ) : ℝ :=
  Filter.limsup (fun N : ℕ => (prefixCount A N : ℝ) / (N : ℝ)) Filter.atTop

/-- Lower natural density `liminf_{N → ∞} |A ∩ [1, N]| / N` of a set `A ⊆ ℕ`. -/
noncomputable def lowerNaturalDensity (A : Set ℕ) : ℝ :=
  Filter.liminf (fun N : ℕ => (prefixCount A N : ℝ) / (N : ℝ)) Filter.atTop

/-- A set `A ⊆ ℕ` has natural density `δ` if `|A ∩ [1, N]| / N → δ` as `N → ∞`. -/
def HasNaturalDensity (A : Set ℕ) (δ : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ => (prefixCount A N : ℝ) / (N : ℝ)) Filter.atTop (nhds δ)

/-- A subset `A` of the positive integers is syndetic if it has bounded gaps on `[1, ∞)`. -/
def IsSyndeticPos (A : Set ℕ) : Prop :=
  IsPosIntSet A ∧ ∃ G : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ g : ℕ, g ≤ G ∧ n + g ∈ A

/-- Monochromaticity of the `k`-fold sumset `B 0 + ... + B (k - 1)` under an `r`-coloring `c`. -/
def IsMonochromaticKFold (r k : ℕ) (c : ℕ → Fin r) (B : Fin k → Set ℕ) : Prop :=
  ∃ col : Fin r, ∀ f : Fin k → ℕ, (∀ j : Fin k, f j ∈ B j) → c (∑ j : Fin k, f j) = col

/-- The `r`-color, `k`-fold eventual maximum-growth-bound property for `H : ℕ → ℕ`: there exists an
`r`-coloring of `ℕ` such that every `k`-tuple of infinite sets `B_j ⊆ ℕ_{>0}` with
`B_0 + ... + B_{k-1}` monochromatic satisfies `|B_j ∩ [1, N]| < H N` for all `j` and all
sufficiently large `N`. -/
def HasEventualColoringBound (r k : ℕ) (H : ℕ → ℕ) : Prop :=
  ∃ c : ℕ → Fin r,
    ∀ B : Fin k → Set ℕ,
      (∀ j : Fin k, IsPosIntSet (B j)) →
      (∀ j : Fin k, (B j).Infinite) →
      IsMonochromaticKFold r k c B →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ j : Fin k, prefixCount (B j) N < H N

/-- The `k`-fold lower-density-`1` eventual maximum-growth-bound property for `H : ℕ → ℕ`: there
exists `A ⊆ ℕ_{>0}` with `lowerNaturalDensity A = 1` such that every `k`-tuple of infinite sets
`B_j ⊆ ℕ_{>0}` with `B_0 + ... + B_{k-1} ⊆ A` satisfies `|B_j ∩ [1, N]| < H N` for all `j` and all
sufficiently large `N`. -/
def HasEventualDensityOneBound (k : ℕ) (H : ℕ → ℕ) : Prop :=
  ∃ A : Set ℕ,
    IsPosIntSet A ∧
      lowerNaturalDensity A = 1 ∧
      ∀ B : Fin k → Set ℕ,
        (∀ j : Fin k, IsPosIntSet (B j)) →
        (∀ j : Fin k, (B j).Infinite) →
        (∀ f : Fin k → ℕ, (∀ j : Fin k, f j ∈ B j) → (∑ j : Fin k, f j) ∈ A) →
        ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ j : Fin k, prefixCount (B j) N < H N

/-- Length `L * r ^ L` of a single complete length-`L` base-`r` lexicon block `U_L`. -/
def blockLen (r L : ℕ) : ℕ :=
  L * r ^ L

/-- Repetition count `r ^ (L ^ 2)` of the lexicon block `U_L` in stage `L` of `normalWord r`. -/
def stageReps (r L : ℕ) : ℕ :=
  r ^ (L ^ 2)

/-- Total length `r ^ (L ^ 2) * (L * r ^ L) = L * r ^ (L ^ 2 + L)` of stage `L`. -/
def stageLen (r L : ℕ) : ℕ :=
  stageReps r L * blockLen r L

/-- Cumulative starting offset `∑_{i=1}^{L-1} stageLen r i` of stage `L` (`L ≥ 1`). -/
def stageStart (r L : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico 1 L, stageLen r i

/-- Unique stage index `L ≥ 1` with `stageStart r L ≤ n < stageStart r (L + 1)` (for `r ≥ 2`). -/
def stageOf (r n : ℕ) : ℕ :=
  Nat.rec (fun cur => cur)
    (fun _ rec cur => if n < stageStart r (cur + 1) then cur else rec (cur + 1)) (n + 1) 1

/-- Explicit universal base-`r` Borel-normal word `χ_r : ℕ → {0, ..., r - 1}` formed by
concatenating, for `L = 1, 2, 3, ...`, `r ^ (L ^ 2)` copies of all `r ^ L` length-`L` base-`r`
words listed by digit expansion `(m / r ^ j) % r`. -/
def normalWord (r n : ℕ) : ℕ :=
  let L := stageOf r n
  let off := (n - stageStart r L) % blockLen r L
  ((off / L) / r ^ (off % L)) % r

/-- Oscillating factorial step growth function equal to `(m + 1)!` on `[(m + 1)!, (m + 2)!)`,
satisfying `limsup_{N → ∞} H(N) / N = 1` and `liminf_{N → ∞} H(N) / N = 0`. -/
def factorialStep (N : ℕ) : ℕ :=
  Nat.rec (fun cur => Nat.factorial (cur + 1))
    (fun _ rec cur =>
      if N < Nat.factorial (cur + 2) then Nat.factorial (cur + 1) else rec (cur + 1)) N 0

/-- Universal dyadic parity `2`-coloring `n ↦ (floor(log_2 n) mod 2 == 1)` on `ℕ`. -/
def dyadicColoring (n : ℕ) : Bool :=
  Nat.testBit (Nat.log 2 n) 0

/-- The IP-set `FS(B)` of all sums of finite nonempty subsets of `B ⊆ ℕ`. -/
def finiteSums (B : Set ℕ) : Set ℕ :=
  {s : ℕ | ∃ F : Finset ℕ, F.Nonempty ∧ (↑F : Set ℕ) ⊆ B ∧ F.sum id = s}

/-- The restricted sumset `{b₁ + b₂ : b₁, b₂ ∈ B, b₁ ≠ b₂}` of distinct pairs from `B`. -/
def distinctPairSums (B : Set ℕ) : Set ℕ :=
  {s : ℕ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ b₁ + b₂ = s}

/-- The symmetric unrestricted sumset `B + B = {b₁ + b₂ : b₁, b₂ ∈ B}`. -/
def selfSums (B : Set ℕ) : Set ℕ :=
  {s : ℕ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ + b₂ = s}

/-! ## Section 1: Finite counting and natural-density preliminaries -/

private noncomputable def finFilter (E : Set ℕ) (s : Finset ℕ) : Finset ℕ :=
  @Finset.filter ℕ (· ∈ E) (Classical.decPred (· ∈ E)) s

private noncomputable def finCount (E : Set ℕ) (s : Finset ℕ) : ℕ :=
  (finFilter E s).card

private lemma mem_finFilter {E : Set ℕ} {s : Finset ℕ} {x : ℕ} :
    x ∈ finFilter E s ↔ x ∈ s ∧ x ∈ E :=
  @Finset.mem_filter ℕ (· ∈ E) (Classical.decPred (· ∈ E)) s x

private lemma coe_finFilter (E : Set ℕ) (s : Finset ℕ) :
    (finFilter E s : Set ℕ) = E ∩ (s : Set ℕ) := by
  ext x
  simp only [Finset.mem_coe, mem_finFilter, Set.mem_inter_iff, and_comm]

private lemma finCount_eq_prefixCount (E : Set ℕ) (N : ℕ) :
    finCount E (Finset.Icc 1 N) = prefixCount E N := by
  unfold finCount prefixCount
  rw [← Set.ncard_coe_finset (finFilter E (Finset.Icc 1 N)), coe_finFilter, Finset.coe_Icc]

private lemma finCount_le_card (E : Set ℕ) (s : Finset ℕ) :
    finCount E s ≤ s.card :=
  @Finset.card_filter_le ℕ s (· ∈ E) (Classical.decPred (· ∈ E))

private lemma prefixCount_le (E : Set ℕ) (N : ℕ) :
    prefixCount E N ≤ N := by
  rw [← finCount_eq_prefixCount]
  exact (finCount_le_card E (Finset.Icc 1 N)).trans (by simp only [Nat.card_Icc]; omega)

private lemma prefixCount_mono {E₁ E₂ : Set ℕ} (h : E₁ ⊆ E₂) (N : ℕ) :
    prefixCount E₁ N ≤ prefixCount E₂ N :=
  Set.ncard_le_ncard (Set.inter_subset_inter_left _ h) ((Set.finite_Icc 1 N).subset
    Set.inter_subset_right)

private lemma finCount_mono {E₁ E₂ : Set ℕ} (h : E₁ ⊆ E₂) (s : Finset ℕ) :
    finCount E₁ s ≤ finCount E₂ s := by
  apply Finset.card_le_card
  intro x hx
  rw [mem_finFilter] at hx ⊢
  exact ⟨hx.1, h hx.2⟩

private lemma finCount_union_le (E₁ E₂ : Set ℕ) (s : Finset ℕ) :
    finCount (E₁ ∪ E₂) s ≤ finCount E₁ s + finCount E₂ s := by
  have hsub : finFilter (E₁ ∪ E₂) s ⊆ finFilter E₁ s ∪ finFilter E₂ s := by
    intro x hx
    rw [mem_finFilter] at hx
    rw [Finset.mem_union, mem_finFilter, mem_finFilter]
    rcases hx.2 with h1 | h2
    · exact Or.inl ⟨hx.1, h1⟩
    · exact Or.inr ⟨hx.1, h2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma prefixCount_union_le (E₁ E₂ : Set ℕ) (N : ℕ) :
    prefixCount (E₁ ∪ E₂) N ≤ prefixCount E₁ N + prefixCount E₂ N := by
  rw [← finCount_eq_prefixCount, ← finCount_eq_prefixCount, ← finCount_eq_prefixCount]
  exact finCount_union_le E₁ E₂ (Finset.Icc 1 N)

private lemma prefixCount_empty (N : ℕ) : prefixCount ∅ N = 0 := by
  simp only [prefixCount, Set.empty_inter, Set.ncard_empty]

private lemma prefixCount_univ (N : ℕ) : prefixCount Set.univ N = N := by
  rw [← finCount_eq_prefixCount]
  have heq : finFilter Set.univ (Finset.Icc 1 N) = Finset.Icc 1 N := by
    ext x
    simp only [mem_finFilter, Set.mem_univ, and_true]
  unfold finCount
  rw [heq, Nat.card_Icc]
  omega

private lemma prefixCount_add_compl (E : Set ℕ) (N : ℕ) :
    prefixCount E N + prefixCount Eᶜ N = N := by
  rw [← finCount_eq_prefixCount, ← finCount_eq_prefixCount]
  unfold finCount
  have hdisj : Disjoint (finFilter E (Finset.Icc 1 N)) (finFilter Eᶜ (Finset.Icc 1 N)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_finFilter] at hx1 hx2
    exact hx2.2 hx1.2
  have hunion :
      finFilter E (Finset.Icc 1 N) ∪ finFilter Eᶜ (Finset.Icc 1 N) = Finset.Icc 1 N := by
    ext x
    simp only [Finset.mem_union, mem_finFilter, Set.mem_compl_iff]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      by_cases hE : x ∈ E
      · exact Or.inl ⟨hx, hE⟩
      · exact Or.inr ⟨hx, hE⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]
  omega

private lemma prefixCount_split_le (E : Set ℕ) (L N : ℕ) :
    prefixCount E N ≤ L + finCount E (Finset.Ioc L N) := by
  rw [← finCount_eq_prefixCount]
  have hsub : finFilter E (Finset.Icc 1 N) ⊆ Finset.Icc 1 L ∪ finFilter E (Finset.Ioc L N) := by
    intro x hx
    rw [mem_finFilter, Finset.mem_Icc] at hx
    rw [Finset.mem_union, Finset.mem_Icc, mem_finFilter, Finset.mem_Ioc]
    by_cases hL : x ≤ L
    · exact Or.inl ⟨hx.1.1, hL⟩
    · exact Or.inr ⟨⟨by omega, hx.1.2⟩, hx.2⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hLcard : (Finset.Icc 1 L).card = L := by simp only [Nat.card_Icc]; omega
  unfold finCount at hc ⊢
  omega

private lemma card_le_prefixCount_of_subset {F : Finset ℕ} {B : Set ℕ} {N : ℕ}
    (hFB : (↑F : Set ℕ) ⊆ B) (hFN : ∀ x ∈ F, 1 ≤ x ∧ x ≤ N) :
    F.card ≤ prefixCount B N := by
  unfold prefixCount
  rw [← Set.ncard_coe_finset F]
  refine Set.ncard_le_ncard ?_ ((Set.finite_Icc 1 N).subset Set.inter_subset_right)
  intro x hx
  exact ⟨hFB hx, (hFN x hx).1, (hFN x hx).2⟩

private def preShift (E : Set ℕ) (a : ℕ) : Set ℕ :=
  {m : ℕ | m + a ∈ E}

private lemma prefixCount_preShift_le (E : Set ℕ) (a N : ℕ) :
    prefixCount (preShift E a) N ≤ prefixCount E N + a := by
  rw [← finCount_eq_prefixCount, ← finCount_eq_prefixCount]
  let s₁ := (finFilter (preShift E a) (Finset.Icc 1 N)).filter (fun m => m + a ≤ N)
  let s₂ := (finFilter (preShift E a) (Finset.Icc 1 N)).filter (fun m => ¬ m + a ≤ N)
  have hsplit : finCount (preShift E a) (Finset.Icc 1 N) = s₁.card + s₂.card := by
    unfold finCount s₁ s₂
    exact (Finset.card_filter_add_card_filter_not _).symm
  have hs₁ : s₁.card ≤ finCount E (Finset.Icc 1 N) := by
    have himg : s₁.image (· + a) ⊆ finFilter E (Finset.Icc 1 N) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
      simp only [s₁, Finset.mem_filter, mem_finFilter, Finset.mem_Icc, preShift,
        Set.mem_ofPred_eq] at hm
      rw [mem_finFilter, Finset.mem_Icc]
      exact ⟨⟨by omega, hm.2⟩, hm.1.2⟩
    have hinj : Set.InjOn (· + a) (s₁ : Set ℕ) := fun _ _ _ _ hxy => Nat.add_right_cancel hxy
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg
  have hs₂ : s₂.card ≤ a := by
    have hsub : s₂ ⊆ Finset.Ioc (N - a) N := by
      intro m hm
      simp only [s₂, Finset.mem_filter, mem_finFilter, Finset.mem_Icc] at hm
      rw [Finset.mem_Ioc]
      omega
    exact (Finset.card_le_card hsub).trans (by simp only [Nat.card_Ioc]; omega)
  omega

private lemma prefixCount_le_preShift (E : Set ℕ) (a N : ℕ) :
    prefixCount E N ≤ prefixCount (preShift E a) N + a := by
  rw [← finCount_eq_prefixCount, ← finCount_eq_prefixCount]
  let s₁ := (finFilter E (Finset.Icc 1 N)).filter (fun n => a + 1 ≤ n)
  let s₂ := (finFilter E (Finset.Icc 1 N)).filter (fun n => ¬ a + 1 ≤ n)
  have hsplit : finCount E (Finset.Icc 1 N) = s₁.card + s₂.card := by
    unfold finCount s₁ s₂
    exact (Finset.card_filter_add_card_filter_not _).symm
  have hs₁ : s₁.card ≤ finCount (preShift E a) (Finset.Icc 1 N) := by
    have himg : s₁.image (· - a) ⊆ finFilter (preShift E a) (Finset.Icc 1 N) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      simp only [s₁, Finset.mem_filter, mem_finFilter, Finset.mem_Icc] at hn
      rw [mem_finFilter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      simp only [preShift, Set.mem_ofPred_eq, Nat.sub_add_cancel (by omega : a ≤ n)]
      exact hn.1.2
    have hinj : Set.InjOn (· - a) (s₁ : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      simp only [s₁, Finset.mem_coe, Finset.mem_filter] at hx hy
      omega
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg
  have hs₂ : s₂.card ≤ a := by
    have hsub : s₂ ⊆ Finset.Icc 1 a := by
      intro n hn
      simp only [s₂, Finset.mem_filter, mem_finFilter, Finset.mem_Icc] at hn
      rw [Finset.mem_Icc]
      omega
    exact (Finset.card_le_card hsub).trans (by simp only [Nat.card_Icc]; omega)
  omega

private lemma densityRatio_nonneg (A : Set ℕ) (N : ℕ) :
    0 ≤ (prefixCount A N : ℝ) / (N : ℝ) :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma densityRatio_le_one (A : Set ℕ) (N : ℕ) :
    (prefixCount A N : ℝ) / (N : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, div_zero, zero_le_one]
  · rw [div_le_one (Nat.cast_pos.mpr hN)]
    exact Nat.cast_le.mpr (prefixCount_le A N)

private lemma densityRatio_isBounded_le (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ => (prefixCount A N : ℝ) / (N : ℝ)) :=
  ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (densityRatio_le_one A))⟩

private lemma densityRatio_isBounded_ge (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ => (prefixCount A N : ℝ) / (N : ℝ)) :=
  ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall (densityRatio_nonneg A))⟩

private lemma densityRatio_isCobounded_le (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ => (prefixCount A N : ℝ) / (N : ℝ)) :=
  (densityRatio_isBounded_ge A).isCobounded_le

private lemma densityRatio_isCobounded_ge (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ => (prefixCount A N : ℝ) / (N : ℝ)) :=
  (densityRatio_isBounded_le A).isCobounded_ge

private lemma hasNaturalDensity_imp_lower {A : Set ℕ} {δ : ℝ} (h : HasNaturalDensity A δ) :
    lowerNaturalDensity A = δ :=
  h.liminf_eq

private lemma hasNaturalDensity_imp_upper {A : Set ℕ} {δ : ℝ} (h : HasNaturalDensity A δ) :
    upperNaturalDensity A = δ :=
  h.limsup_eq

private lemma hasNaturalDensity_zero_of_upper_eq_zero {A : Set ℕ}
    (h : upperNaturalDensity A = 0) : HasNaturalDensity A 0 := by
  rw [HasNaturalDensity, Metric.tendsto_atTop]
  intro ε hε
  have hlt : upperNaturalDensity A < ε := by linarith
  have hev : ∀ᶠ N : ℕ in Filter.atTop, (prefixCount A N : ℝ) / (N : ℝ) < ε :=
    Filter.eventually_lt_of_limsup_lt hlt (densityRatio_isBounded_le A)
  rcases Filter.eventually_atTop.mp hev with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (densityRatio_nonneg A N)]
  exact hN₀ N hN

private lemma upperNaturalDensity_le_of_eventually {A : Set ℕ} {b : ℝ}
    (hev : ∀ᶠ N : ℕ in Filter.atTop, (prefixCount A N : ℝ) / (N : ℝ) ≤ b) :
    upperNaturalDensity A ≤ b :=
  Filter.limsup_le_of_le (densityRatio_isCobounded_le A) hev

private lemma upperNaturalDensity_nonneg (A : Set ℕ) : 0 ≤ upperNaturalDensity A :=
  Filter.le_limsup_of_frequently_le
    (Filter.Frequently.of_forall (densityRatio_nonneg A))
    (densityRatio_isBounded_le A)

private lemma upperNaturalDensity_le_one (A : Set ℕ) : upperNaturalDensity A ≤ 1 :=
  upperNaturalDensity_le_of_eventually (Filter.Eventually.of_forall (densityRatio_le_one A))

/-! ## Section 2: Equivalent characterizations of `lowerGrowthRatio` -/

/-- The lower growth ratio `liminf_{N → ∞} H(N) / N` in `ENNReal` is strictly positive if and only
if `H(N) ≥ c * N` eventually for some real constant `c > 0`. -/
theorem lowerGrowthRatio_pos_iff (H : ℕ → ℕ) :
    0 < lowerGrowthRatio H ↔
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → c * (N : ℝ) ≤ (H N : ℝ) := by
  constructor
  · intro hpos
    rcases exists_between hpos with ⟨x, hx0, hxl⟩
    have hxne : x ≠ 0 := ne_of_gt hx0
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 ≤ m ∧ (1 : ENNReal) / (m : ENNReal) ≤ x := by
      by_cases htop : x = ⊤
      · exact ⟨1, le_rfl, htop ▸ le_top⟩
      · have hxr : 0 < x.toReal := ENNReal.toReal_pos hxne htop
        rcases exists_nat_one_div_lt hxr with ⟨k, hk⟩
        refine ⟨k + 1, by omega, ?_⟩
        rw [← ENNReal.ofReal_toReal htop]
        have hle : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ x.toReal := by
          rw [Nat.cast_add, Nat.cast_one]; exact le_of_lt hk
        have hof := ENNReal.ofReal_le_ofReal hle
        rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (by omega : 0 < k + 1)),
          ENNReal.ofReal_one, ENNReal.ofReal_natCast] at hof
        exact hof
    have hlt : (1 : ENNReal) / ((2 * m : ℕ) : ENNReal) < lowerGrowthRatio H := by
      refine lt_of_lt_of_le ?_ (hm.2.trans (le_of_lt hxl))
      simp only [one_div]
      exact ENNReal.inv_lt_inv.mpr (Nat.cast_lt.mpr (by omega))
    have hev := Filter.eventually_lt_of_lt_liminf hlt
    rcases Filter.eventually_atTop.mp hev with ⟨N₁, hN₁⟩
    refine ⟨(1 : ℝ) / ((2 * m : ℕ) : ℝ),
      one_div_pos.mpr (Nat.cast_pos.mpr (by omega)), max N₁ 1, le_max_right _ _, ?_⟩
    intro N hN
    have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
    have hNp : 1 ≤ N := (le_max_right _ _).trans hN
    have hineq := le_of_lt (hN₁ N hN1)
    have hN0 : (N : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNt : (N : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top N
    have h2m0 : ((2 * m : ℕ) : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2mt : ((2 * m : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top (2 * m)
    have hmul : (N : ENNReal) ≤ ((2 * m : ℕ) : ENNReal) * (H N : ENNReal) := by
      have h1 : (1 : ENNReal) / ((2 * m : ℕ) : ENNReal) * (N : ENNReal) ≤ (H N : ENNReal) := by
        calc (1 : ENNReal) / ((2 * m : ℕ) : ENNReal) * (N : ENNReal)
            ≤ (H N : ENNReal) / (N : ENNReal) * (N : ENNReal) :=
              mul_le_mul_of_nonneg_right hineq (bot_le)
          _ = (H N : ENNReal) := ENNReal.div_mul_cancel hN0 hNt
      calc (N : ENNReal)
          = ((2 * m : ℕ) : ENNReal) *
              ((1 : ENNReal) / ((2 * m : ℕ) : ENNReal) * (N : ENNReal)) := by
            rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel h2m0 h2mt, one_mul]
        _ ≤ ((2 * m : ℕ) : ENNReal) * (H N : ENNReal) := mul_le_mul_of_nonneg_left h1 (bot_le)
    rw [← Nat.cast_mul, Nat.cast_le] at hmul
    have hmr : (N : ℝ) ≤ ((2 * m : ℕ) : ℝ) * (H N : ℝ) := by exact_mod_cast hmul
    have h2mr : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [one_div, inv_mul_le_iff₀ h2mr]
    exact hmr
  · rintro ⟨c, hc, N₀, hN₀, hbound⟩
    have hce : (0 : ENNReal) < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
    refine lt_of_lt_of_le hce (Filter.le_liminf_of_le ?_ ?_)
    · isBoundedDefault
    · refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
      have hNp : 1 ≤ N := hN₀.trans hN
      have hN0 : (N : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hNt : (N : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top N
      rw [ENNReal.le_div_iff_mul_le (Or.inl hN0) (Or.inl hNt)]
      have hof := ENNReal.ofReal_le_ofReal (hbound N hN)
      rw [ENNReal.ofReal_mul (le_of_lt hc), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast] at hof
      exact hof

private lemma lowerGrowthRatio_eq_zero_iff_nat (H : ℕ → ℕ) :
    lowerGrowthRatio H = 0 ↔
      ∀ M : ℕ, 1 ≤ M → ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ M * H N < N := by
  have hiff : lowerGrowthRatio H = 0 ↔ ¬ 0 < lowerGrowthRatio H := by
    constructor
    · intro h hp; rw [h] at hp; exact lt_irrefl 0 hp
    · intro h; exact le_antisymm (not_lt.mp h) (bot_le)
  rw [hiff, lowerGrowthRatio_pos_iff]
  constructor
  · intro hnot M hM N₀
    by_contra hall
    apply hnot
    refine ⟨(1 : ℝ) / (M : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr (by omega)),
      max N₀ 1, le_max_right _ _, ?_⟩
    intro N hN
    have hge : N ≤ M * H N := by
      by_contra hlt
      exact hall ⟨N, (le_max_left _ _).trans hN, (le_max_right _ _).trans hN, by omega⟩
    have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [one_div, inv_mul_le_iff₀ hMr]
    exact_mod_cast hge
  · rintro hsub ⟨c, hc, N₀, hN₀, hbound⟩
    rcases exists_nat_gt (1 / c) with ⟨M, hM⟩
    have hM1 : 1 ≤ M := by
      have hpos : (0 : ℝ) < (M : ℝ) := lt_trans (one_div_pos.mpr hc) hM
      exact_mod_cast (show 0 < M from Nat.cast_pos.mp hpos)
    rcases hsub M hM1 N₀ with ⟨N, hNN₀, hN1, hlt⟩
    have hcN := hbound N hNN₀
    have hltR : (M : ℝ) * (H N : ℝ) < (N : ℝ) := by exact_mod_cast hlt
    have hMc : 1 < (M : ℝ) * c := (div_lt_iff₀ hc).mp hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (M : ℝ) * c * (N : ℝ) ≤ (M : ℝ) * (H N : ℝ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hcN (le_of_lt hMpos)
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (1 : ℝ) * (N : ℝ) < (M : ℝ) * c * (N : ℝ) := mul_lt_mul_of_pos_right hMc hNr
    linarith

/-- The lower growth ratio `liminf_{N → ∞} H(N) / N` in `ENNReal` is at least `1` if and only if
for every real `c < 1`, `H(N) ≥ c * N` holds for all sufficiently large `N`. -/
theorem lowerGrowthRatio_ge_one_iff (H : ℕ → ℕ) :
    1 ≤ lowerGrowthRatio H ↔
      ∀ c : ℝ, c < 1 → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → c * (N : ℝ) ≤ (H N : ℝ) := by
  constructor
  · intro hge c hc
    by_cases hc0 : c ≤ 0
    · refine ⟨1, le_rfl, fun N _ => ?_⟩
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc0 (Nat.cast_nonneg N))
        (Nat.cast_nonneg (H N))
    · have hcp : 0 < c := not_le.mp hc0
      have hlt : ENNReal.ofReal c < lowerGrowthRatio H := by
        refine lt_of_lt_of_le ?_ hge
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hc
      rcases Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hlt) with ⟨N₁, hN₁⟩
      refine ⟨max N₁ 1, le_max_right _ _, fun N hN => ?_⟩
      have hNp : 1 ≤ N := (le_max_right _ _).trans hN
      have hN0 : (N : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hNt : (N : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top N
      have hle := le_of_lt (hN₁ N ((le_max_left _ _).trans hN))
      rw [ENNReal.le_div_iff_mul_le (Or.inl hN0) (Or.inl hNt)] at hle
      have hmul : ENNReal.ofReal (c * (N : ℝ)) ≤ ENNReal.ofReal (H N : ℝ) := by
        rw [ENNReal.ofReal_mul (le_of_lt hcp), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        exact hle
      exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg (H N))).mp hmul
  · intro hall
    refine le_of_forall_lt_imp_le_of_dense fun x hx => ?_
    by_cases hx0 : x = 0
    · rw [hx0]; exact bot_le
    · have hxt : x ≠ ⊤ := ne_of_lt (lt_trans hx ENNReal.one_lt_top)
      have hxr : x.toReal < 1 := by
        have h1 := (ENNReal.toReal_lt_toReal hxt ENNReal.one_ne_top).mpr hx
        simpa only [ENNReal.toReal_one] using h1
      have hxp : 0 < x.toReal := ENNReal.toReal_pos hx0 hxt
      rcases hall x.toReal hxr with ⟨N₀, hN₀, hbound⟩
      refine Filter.le_liminf_of_le ?_ ?_
      · isBoundedDefault
      · refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
        have hNp : 1 ≤ N := hN₀.trans hN
        have hN0 : (N : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hNt : (N : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top N
        rw [← ENNReal.ofReal_toReal hxt,
          ENNReal.le_div_iff_mul_le (Or.inl hN0) (Or.inl hNt)]
        have hof := ENNReal.ofReal_le_ofReal (hbound N hN)
        rw [ENNReal.ofReal_mul (le_of_lt hxp), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast] at hof
        exact hof

/-! ## Section 3: Subsequence-density idempotent ultrafilters and disproof of Question 3.4 -/

private def HasPosSubseqDensity (R : ℕ → ℕ) (E : Set ℕ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ ∀ m₀ : ℕ, ∃ m : ℕ, m₀ ≤ m ∧ 1 ≤ R m ∧ R m ≤ q * prefixCount E (R m)

private lemma hasPosSubseqDensity_univ {R : ℕ → ℕ} (hR : StrictMono R) :
    HasPosSubseqDensity R Set.univ := by
  refine ⟨1, le_rfl, fun m₀ => ⟨max m₀ 1, le_max_left _ _, ?_, ?_⟩⟩
  · exact (le_max_right m₀ 1).trans (hR.id_le _)
  · rw [prefixCount_univ, one_mul]

private lemma not_hasPosSubseqDensity_empty (R : ℕ → ℕ) :
    ¬ HasPosSubseqDensity R ∅ := by
  rintro ⟨q, _, hq⟩
  rcases hq 0 with ⟨m, _, hRm, hle⟩
  rw [prefixCount_empty, mul_zero] at hle
  omega

private lemma hasPosSubseqDensity_mono {R : ℕ → ℕ} {E₁ E₂ : Set ℕ} (h : E₁ ⊆ E₂)
    (h1 : HasPosSubseqDensity R E₁) : HasPosSubseqDensity R E₂ := by
  rcases h1 with ⟨q, hq1, hq⟩
  refine ⟨q, hq1, fun m₀ => ?_⟩
  rcases hq m₀ with ⟨m, hm₀, hRm, hle⟩
  exact ⟨m, hm₀, hRm, hle.trans (Nat.mul_le_mul_left q (prefixCount_mono h (R m)))⟩

private lemma hasPosSubseqDensity_union {R : ℕ → ℕ} {E₁ E₂ : Set ℕ}
    (hu : HasPosSubseqDensity R (E₁ ∪ E₂)) :
    HasPosSubseqDensity R E₁ ∨ HasPosSubseqDensity R E₂ := by
  by_contra hnot
  have h1 : ¬ HasPosSubseqDensity R E₁ := fun h => hnot (Or.inl h)
  have h2 : ¬ HasPosSubseqDensity R E₂ := fun h => hnot (Or.inr h)
  rcases hu with ⟨q, hq1, hq⟩
  have hex1 : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → 1 ≤ R m → 2 * q * prefixCount E₁ (R m) < R m := by
    by_contra hall1
    apply h1
    refine ⟨2 * q, by omega, fun m₀ => ?_⟩
    by_contra hnone
    exact hall1 ⟨m₀, fun m hm hRm => by
      by_contra hge
      exact hnone ⟨m, hm, hRm, by omega⟩⟩
  have hex2 : ∃ m₂ : ℕ, ∀ m : ℕ, m₂ ≤ m → 1 ≤ R m → 2 * q * prefixCount E₂ (R m) < R m := by
    by_contra hall2
    apply h2
    refine ⟨2 * q, by omega, fun m₀ => ?_⟩
    by_contra hnone
    exact hall2 ⟨m₀, fun m hm hRm => by
      by_contra hge
      exact hnone ⟨m, hm, hRm, by omega⟩⟩
  rcases hex1 with ⟨m₁, hm₁⟩
  rcases hex2 with ⟨m₂, hm₂⟩
  rcases hq (max m₁ m₂) with ⟨m, hm, hRm, hle⟩
  have hb1 := hm₁ m ((le_max_left _ _).trans hm) hRm
  have hb2 := hm₂ m ((le_max_right _ _).trans hm) hRm
  have hun := prefixCount_union_le E₁ E₂ (R m)
  have hmul : 2 * q * prefixCount (E₁ ∪ E₂) (R m) ≤
      2 * q * prefixCount E₁ (R m) + 2 * q * prefixCount E₂ (R m) := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left (2 * q) hun
  have h2R : 2 * R m ≤ 2 * q * prefixCount (E₁ ∪ E₂) (R m) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hle
  omega

private lemma hasPosSubseqDensity_of_preShift {R : ℕ → ℕ} (hR : StrictMono R) {E : Set ℕ}
    {a : ℕ} (ha : HasPosSubseqDensity R (preShift E a)) :
    HasPosSubseqDensity R E := by
  rcases ha with ⟨q, hq1, hq⟩
  refine ⟨2 * q, by omega, fun m₀ => ?_⟩
  rcases hq (max m₀ (2 * q * a + 1)) with ⟨m, hm, hRm, hle⟩
  have hmR : 2 * q * a + 1 ≤ R m := ((le_max_right _ _).trans hm).trans (hR.id_le m)
  have hsh := prefixCount_preShift_le E a (R m)
  have hmul : 2 * q * prefixCount (preShift E a) (R m) ≤
      2 * q * prefixCount E (R m) + 2 * q * a := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left (2 * q) hsh
  have h2 : 2 * R m ≤ 2 * q * prefixCount (preShift E a) (R m) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 2 hle
  exact ⟨m, (le_max_left _ _).trans hm, hRm, by omega⟩

private def subseqDensityCarrier (R : ℕ → ℕ) : Set (Ultrafilter ℕ) :=
  {p : Ultrafilter ℕ | ∀ E : Set ℕ, E ∈ p → HasPosSubseqDensity R E}

private lemma subseqDensityCarrier_nonempty {R : ℕ → ℕ} (hR : StrictMono R) :
    (subseqDensityCarrier R).Nonempty := by
  let F : Filter ℕ :=
    { sets := {E : Set ℕ | ¬ HasPosSubseqDensity R Eᶜ}
      univ_sets := by
        simp only [Set.mem_ofPred_eq, Set.compl_univ]
        exact not_hasPosSubseqDensity_empty R
      sets_of_superset := fun {E₁ E₂} hE₁ hsub hE₂ =>
        hE₁ (hasPosSubseqDensity_mono (Set.compl_subset_compl.mpr hsub) hE₂)
      inter_sets := fun {E₁ E₂} hE₁ hE₂ hinter => by
        rw [Set.compl_inter] at hinter
        rcases hasPosSubseqDensity_union hinter with h1 | h2
        · exact hE₁ h1
        · exact hE₂ h2 }
  have hne : F.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hemp : (∅ : Set ℕ) ∈ F := Filter.empty_mem_iff_bot.mpr hbot
    change ¬ HasPosSubseqDensity R (∅ : Set ℕ)ᶜ at hemp
    rw [Set.compl_empty] at hemp
    exact hemp (hasPosSubseqDensity_univ hR)
  let p : Ultrafilter ℕ := @Ultrafilter.of ℕ F hne
  have hpF : (p : Filter ℕ) ≤ F := @Ultrafilter.of_le ℕ F hne
  refine ⟨p, fun E hE => ?_⟩
  by_contra hnot
  have hcF : Eᶜ ∈ F := by
    change ¬ HasPosSubseqDensity R Eᶜᶜ
    rw [compl_compl]
    exact hnot
  have hcp : Eᶜ ∈ p := hpF hcF
  have hemp : (∅ : Set ℕ) ∈ (p : Filter ℕ) := by
    rw [← Set.inter_compl_self E]
    exact Filter.inter_mem hE hcp
  exact Filter.empty_notMem (p : Filter ℕ) hemp

private lemma subseqDensityCarrier_isClosed (R : ℕ → ℕ) :
    IsClosed (subseqDensityCarrier R) := by
  rw [← isOpen_compl_iff]
  have hcompl : (subseqDensityCarrier R)ᶜ =
      ⋃ (E : Set ℕ) (_ : ¬ HasPosSubseqDensity R E), {p : Ultrafilter ℕ | E ∈ p} := by
    ext p
    simp only [subseqDensityCarrier, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      exists_prop]
    constructor
    · intro h
      by_contra hnone
      exact h fun E hE => by
        by_contra hn
        exact hnone ⟨E, hn, hE⟩
    · rintro ⟨E, hn, hE⟩ hall
      exact hn (hall E hE)
  rw [hcompl]
  exact isOpen_iUnion fun E => isOpen_iUnion fun _ => ultrafilter_isOpen_basic E

private noncomputable def uadd (p q : Ultrafilter ℕ) : Ultrafilter ℕ :=
  p.bind (fun n => q.map (· + n))

private lemma mem_uadd {p q : Ultrafilter ℕ} {E : Set ℕ} :
    E ∈ uadd p q ↔ {n : ℕ | preShift E n ∈ q} ∈ p :=
  Iff.rfl

private lemma uadd_assoc (p q r : Ultrafilter ℕ) :
    uadd (uadd p q) r = uadd p (uadd q r) := by
  refine Ultrafilter.ext fun E => ?_
  simp only [mem_uadd, preShift]
  have heq : {n : ℕ | {m : ℕ | {k : ℕ | k + (m + n) ∈ E} ∈ r} ∈ q} =
      {n : ℕ | {m : ℕ | {k : ℕ | k + m + n ∈ E} ∈ r} ∈ q} := by
    ext n
    simp only [Set.mem_ofPred_eq, add_assoc]
  exact Iff.of_eq (congrArg (· ∈ p) heq)

private lemma continuous_uadd_left (q : Ultrafilter ℕ) :
    Continuous (fun p : Ultrafilter ℕ => uadd p q) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨E, rfl⟩
  exact ultrafilter_isOpen_basic {n : ℕ | preShift E n ∈ q}

private lemma subseqDensityCarrier_uadd {R : ℕ → ℕ} (hR : StrictMono R)
    {p q : Ultrafilter ℕ} (_hp : p ∈ subseqDensityCarrier R)
    (hq : q ∈ subseqDensityCarrier R) :
    uadd p q ∈ subseqDensityCarrier R := by
  intro E hE
  rw [mem_uadd] at hE
  have hne : {n : ℕ | preShift E n ∈ q}.Nonempty := Filter.nonempty_of_mem hE
  rcases hne with ⟨a, ha⟩
  exact hasPosSubseqDensity_of_preShift hR (hq (preShift E a) ha)

/-- Ellis-Numakura idempotent lemma specialized to the compact Hausdorff right-topological
subsemigroup `subseqDensityCarrier R ⊆ Ultrafilter ℕ`. -/
private lemma exists_idempotent_subseqDensity {R : ℕ → ℕ} (hR : StrictMono R) :
    ∃ p : Ultrafilter ℕ, p ∈ subseqDensityCarrier R ∧ uadd p p = p := by
  let S : Set (Set (Ultrafilter ℕ)) :=
    {M | M ⊆ subseqDensityCarrier R ∧ M.Nonempty ∧ IsClosed M ∧
      ∀ x ∈ M, ∀ y ∈ M, uadd x y ∈ M}
  have hKS : subseqDensityCarrier R ∈ S :=
    ⟨Set.Subset.rfl, subseqDensityCarrier_nonempty hR, subseqDensityCarrier_isClosed R,
      fun _ hx _ hy => subseqDensityCarrier_uadd hR hx hy⟩
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ M ∈ c, lb ⊆ M := by
    intro c hcS hch hcne
    refine ⟨⋂₀ c, ?_, fun M hM => Set.sInter_subset_of_mem hM⟩
    rcases hcne with ⟨M₀, hM₀⟩
    have hsub : ⋂₀ c ⊆ subseqDensityCarrier R :=
      (Set.sInter_subset_of_mem hM₀).trans (hcS hM₀).1
    have hclosed : IsClosed (⋂₀ c) := isClosed_sInter fun M hM => (hcS hM).2.2.1
    have hmul : ∀ x ∈ ⋂₀ c, ∀ y ∈ ⋂₀ c, uadd x y ∈ ⋂₀ c := fun x hx y hy M hM =>
      (hcS hM).2.2.2 x (hx M hM) y (hy M hM)
    have hdir : DirectedOn (· ⊇ ·) c := IsChain.directedOn hch.symm
    have hne : (⋂₀ c).Nonempty := by
      have hne_sub : Nonempty c := ⟨⟨M₀, hM₀⟩⟩
      have hdir_i : Directed (· ⊇ ·) (fun M : c => (M : Set (Ultrafilter ℕ))) := by
        intro a b
        rcases hdir a.1 a.2 b.1 b.2 with ⟨z, hzc, hza, hzb⟩
        exact ⟨⟨z, hzc⟩, hza, hzb⟩
      rw [Set.sInter_eq_iInter]
      exact @IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (Ultrafilter ℕ) _ c hne_sub (fun M : c => (M : Set (Ultrafilter ℕ))) hdir_i
        (fun M => (hcS M.2).2.1)
        (fun M => (hcS M.2).2.2.1.isCompact)
        (fun M => (hcS M.2).2.2.1)
    exact ⟨hsub, hne, hclosed, hmul⟩
  rcases zorn_superset_nonempty (S := S) hchain (subseqDensityCarrier R) hKS with
    ⟨M, _, hMmin_obj⟩
  have hMS : M ∈ S := hMmin_obj.prop
  have hMmin : ∀ {M' : Set (Ultrafilter ℕ)}, M' ∈ S → M' ⊆ M → M' = M := fun hM' hsub =>
    Set.Subset.antisymm hsub (hMmin_obj.le_of_le hM' hsub)
  rcases hMS.2.1 with ⟨x, hxM⟩
  let Mx : Set (Ultrafilter ℕ) := (fun y => uadd y x) '' M
  have hMxSub : Mx ⊆ M := by
    rintro _ ⟨y, hy, rfl⟩
    exact hMS.2.2.2 y hy x hxM
  have hMxS : Mx ∈ S := by
    refine ⟨hMxSub.trans hMS.1, ⟨uadd x x, x, hxM, rfl⟩, ?_, ?_⟩
    · exact (hMS.2.2.1.isCompact.image (continuous_uadd_left x)).isClosed
    · rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
      refine ⟨uadd (uadd y₁ x) y₂, hMS.2.2.2 _ (hMS.2.2.2 y₁ hy₁ x hxM) y₂ hy₂, ?_⟩
      exact uadd_assoc (uadd y₁ x) y₂ x
  have hMxEq : Mx = M := hMmin hMxS hMxSub
  have hxMx : x ∈ Mx := hMxEq ▸ hxM
  rcases hxMx with ⟨y₀, hy₀M, hy₀x⟩
  let N : Set (Ultrafilter ℕ) := {y ∈ M | uadd y x = x}
  have hNSub : N ⊆ M := fun _ hy => hy.1
  have hNS : N ∈ S := by
    refine ⟨hNSub.trans hMS.1, ⟨y₀, hy₀M, hy₀x⟩, ?_, ?_⟩
    · exact hMS.2.2.1.inter (isClosed_singleton.preimage (continuous_uadd_left x))
    · intro y₁ hy₁ y₂ hy₂
      refine ⟨hMS.2.2.2 y₁ hy₁.1 y₂ hy₂.1, ?_⟩
      rw [uadd_assoc, hy₂.2, hy₁.2]
  have hNEq : N = M := hMmin hNS hNSub
  have hxN : x ∈ N := hNEq ▸ hxM
  exact ⟨x, hMS.1 hxM, hxN.2⟩

private def ustar (p : Ultrafilter ℕ) (A : Set ℕ) : Set ℕ :=
  {n : ℕ | n ∈ A ∧ preShift A n ∈ p}

private lemma ustar_subset (p : Ultrafilter ℕ) (A : Set ℕ) : ustar p A ⊆ A :=
  fun _ hn => hn.1

private lemma ustar_mem_of_idempotent {p : Ultrafilter ℕ} (hidem : uadd p p = p)
    {A : Set ℕ} (hA : A ∈ p) : ustar p A ∈ p := by
  have hshift : {n : ℕ | preShift A n ∈ p} ∈ p := by
    rw [← mem_uadd, hidem]
    exact hA
  exact Filter.inter_mem hA hshift

private lemma preShift_ustar_mem {p : Ultrafilter ℕ} (hidem : uadd p p = p)
    {A : Set ℕ} {n : ℕ} (hn : n ∈ ustar p A) :
    preShift (ustar p A) n ∈ p := by
  have h1 : ustar p (preShift A n) ∈ p := ustar_mem_of_idempotent hidem hn.2
  have heq : ustar p (preShift A n) = preShift (ustar p A) n := by
    ext m
    simp only [ustar, preShift, Set.mem_ofPred_eq, add_assoc]
  rwa [heq] at h1

private lemma posInts_mem_subseqDensity {R : ℕ → ℕ} {p : Ultrafilter ℕ}
    (hp : p ∈ subseqDensityCarrier R) : {n : ℕ | 1 ≤ n} ∈ p := by
  by_contra hnot
  have hc : {n : ℕ | 1 ≤ n}ᶜ ∈ p := Ultrafilter.compl_mem_iff_notMem.mpr hnot
  rcases hp _ hc with ⟨q, _, hq⟩
  rcases hq 0 with ⟨m, _, hRm, hle⟩
  have hzero : prefixCount {n : ℕ | 1 ≤ n}ᶜ (R m) = 0 := by
    have hemp : {n : ℕ | 1 ≤ n}ᶜ ∩ Set.Icc 1 (R m) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_Icc,
        Set.mem_empty_iff_false, iff_false]
      omega
    simp only [prefixCount, hemp, Set.ncard_empty]
  rw [hzero, mul_zero] at hle
  omega

private lemma exists_sublinear_scale {H : ℕ → ℕ} (hH : lowerGrowthRatio H = 0) :
    ∃ R : ℕ → ℕ, StrictMono R ∧ (∀ m : ℕ, 1 ≤ R m) ∧ ∀ m : ℕ, (m + 1) * H (R m) < R m := by
  have hnat := (lowerGrowthRatio_eq_zero_iff_nat H).mp hH
  let step : ℕ → ℕ → ℕ := fun m prev =>
    Classical.choose (hnat (m + 2) (by omega) (prev + 1))
  have hstep : ∀ m prev : ℕ, prev + 1 ≤ step m prev ∧ 1 ≤ step m prev ∧
      (m + 2) * H (step m prev) < step m prev :=
    fun m prev => Classical.choose_spec (hnat (m + 2) (by omega) (prev + 1))
  let R : ℕ → ℕ := fun m =>
    Nat.rec (Classical.choose (hnat 1 le_rfl 1)) (fun k prev => step k prev) m
  have hR0 := Classical.choose_spec (hnat 1 le_rfl 1)
  have hRlt : ∀ m : ℕ, R m < R (m + 1) := fun m => (hstep m (R m)).1
  refine ⟨R, strictMono_nat_of_lt_succ hRlt, ?_, ?_⟩
  · intro m
    cases m with
    | zero => exact hR0.2.1
    | succ k => exact (hstep k (R k)).2.1
  · intro m
    cases m with
    | zero => exact hR0.2.2
    | succ k => exact (hstep k (R k)).2.2

private lemma extract_block_along_scale {H R : ℕ → ℕ} (hR : StrictMono R)
    (hRsub : ∀ m : ℕ, (m + 1) * H (R m) < R m) {E : Set ℕ}
    (hE : HasPosSubseqDensity R E) (pad L : ℕ) :
    ∃ N : ℕ, L < N ∧ 1 ≤ N ∧
      ∃ F : Finset ℕ, F ⊆ Finset.Ioc L N ∧ (↑F : Set ℕ) ⊆ E ∧ H N + pad < F.card := by
  rcases hE with ⟨q, hq1, hq⟩
  let m₀ : ℕ := max (2 * q) (2 * q * (L + pad + 1) + 1)
  rcases hq m₀ with ⟨m, hm, hRm, hle⟩
  have hm1 : 2 * q ≤ m := (le_max_left _ _).trans hm
  have hm2 : 2 * q * (L + pad + 1) + 1 ≤ m := (le_max_right _ _).trans hm
  have hRm2 : 2 * q * (L + pad + 1) + 1 ≤ R m := hm2.trans (hR.id_le m)
  have hHlt : 2 * q * H (R m) < R m := by
    have h1 : 2 * q * H (R m) ≤ (m + 1) * H (R m) :=
      Nat.mul_le_mul_right (H (R m)) (by omega)
    exact lt_of_le_of_lt h1 (hRsub m)
  have hcnt : H (R m) + pad + L + 1 ≤ prefixCount E (R m) := by
    have hsum : 2 * q * (H (R m) + pad + L + 1) < 2 * R m := by
      have hLP : 2 * q * (L + pad + 1) < R m := by omega
      calc 2 * q * (H (R m) + pad + L + 1)
          = 2 * q * H (R m) + 2 * q * (L + pad + 1) := by ring
        _ < R m + R m := Nat.add_lt_add hHlt hLP
        _ = 2 * R m := by ring
    have h2q : 2 * R m ≤ 2 * q * prefixCount E (R m) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 hle
    have hlt2 : 2 * q * (H (R m) + pad + L + 1) < 2 * q * prefixCount E (R m) :=
      lt_of_lt_of_le hsum h2q
    exact le_of_lt ((Nat.mul_lt_mul_left (by omega : 0 < 2 * q)).mp hlt2)
  have hsp := prefixCount_split_le E L (R m)
  let F : Finset ℕ := finFilter E (Finset.Ioc L (R m))
  have hFcard : H (R m) + pad < F.card := by
    change H (R m) + pad < finCount E (Finset.Ioc L (R m))
    omega
  have hLRm : L < R m := by
    have h1 : L + 1 ≤ 2 * q * (L + pad + 1) :=
      (by omega : L + 1 ≤ L + pad + 1).trans (Nat.le_mul_of_pos_left _ (by omega))
    omega
  refine ⟨R m, hLRm, hRm, F, ?_, ?_, hFcard⟩
  · intro x hx
    exact (mem_finFilter.mp hx).1
  · intro x hx
    exact (mem_finFilter.mp hx).2

/-- General finite-block partial-sumset builder: given a target set `U ⊆ {n | 1 ≤ n}` and a block
selector producing, for every finite subset `S ⊆ U` and horizon `L`, a scale `N > L` and a block
`F ⊆ (L, N] ∩ U` with `F + S ⊆ U` and `g t N < F.card`, constructs `k` pairwise disjoint infinite
sets `B_0, ..., B_{k-1} ⊆ U` with every nonempty partial sum in `U` and infinitely many witness
scales per coordinate. -/
private lemma build_partial_sumset_family {k : ℕ} {U : Set ℕ} (hUpos : IsPosIntSet U)
    (g : ℕ → ℕ → ℕ)
    (hstep : ∀ (t L : ℕ) (S : Finset ℕ), (↑S : Set ℕ) ⊆ U →
      ∃ N : ℕ, L < N ∧ 1 ≤ N ∧
        ∃ F : Finset ℕ, F ⊆ Finset.Ioc L N ∧ (↑F : Set ℕ) ⊆ U ∧
          (∀ x ∈ F, ∀ s ∈ S, x + s ∈ U) ∧ g t N < F.card) :
    ∃ B : Fin k → Set ℕ,
      (∀ j : Fin k, B j ⊆ U) ∧
      (∀ j : Fin k, IsPosIntSet (B j)) ∧
      Pairwise (fun j₁ j₂ : Fin k => Disjoint (B j₁) (B j₂)) ∧
      (∀ j : Fin k, (B j).Infinite) ∧
      (∀ (I : Finset (Fin k)), I.Nonempty → ∀ f : Fin k → ℕ,
        (∀ j ∈ I, f j ∈ B j) → (∑ j ∈ I, f j) ∈ U) ∧
      (∀ j : Fin k, ∃ W : ℕ → ℕ, StrictMono W ∧ (∀ t : ℕ, 1 ≤ W t) ∧
        ∀ t : ℕ, g t (W t) < prefixCount (B j) (W t)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_, fun j => Fin.elim0 j⟩
    intro I hI
    rcases hI with ⟨j, _⟩
    exact Fin.elim0 j
  let PartialInv : (Fin k → Finset ℕ) → Prop := fun P =>
    (∀ j : Fin k, (P j : Set ℕ) ⊆ U) ∧
      (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧
      ∀ (I : Finset (Fin k)), I.Nonempty → ∀ f : Fin k → ℕ,
        (∀ j ∈ I, f j ∈ P j) → (∑ j ∈ I, f j) ∈ U
  let partialSums : (Fin k → Finset ℕ) → Fin k → Finset ℕ := fun P j₀ =>
    ((Finset.univ.erase j₀).powerset.filter Finset.Nonempty).biUnion fun I =>
      (Fintype.piFinset fun j : Fin k => if j ∈ I then P j else ({0} : Finset ℕ)).image
        fun f => ∑ j ∈ I, f j
  have hsums_sub : ∀ (P : Fin k → Finset ℕ) (j₀ : Fin k), PartialInv P →
      (partialSums P j₀ : Set ℕ) ⊆ U := by
    intro P j₀ hP s hs
    simp only [partialSums, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_powerset, Finset.mem_image, Fintype.mem_piFinset] at hs
    rcases hs with ⟨I, ⟨_, hIne⟩, f, hf, rfl⟩
    refine hP.2.2 I hIne f fun j hj => ?_
    have hfj := hf j
    simp only [hj, ↓reduceIte] at hfj
    exact hfj
  have hsingle : ∀ (t L : ℕ) (P : Fin k → Finset ℕ) (j₀ : Fin k),
      PartialInv P → (∀ j : Fin k, ∀ x ∈ P j, x ≤ L) →
      ∃ N : ℕ, L < N ∧ 1 ≤ N ∧ ∃ P' : Fin k → Finset ℕ,
        PartialInv P' ∧ (∀ j : Fin k, P j ⊆ P' j) ∧
        (∀ j : Fin k, ∀ x ∈ P' j, x ≤ N) ∧
        g t N < (P' j₀).card ∧
        ∃ F : Finset ℕ, F ⊆ P' j₀ ∧ F ⊆ Finset.Ioc L N ∧ g t N < F.card := by
    intro t L P j₀ hP hPL
    rcases hstep t L (partialSums P j₀) (hsums_sub P j₀ hP) with
      ⟨N, hLN, hN1, F, hFIoc, hFU, hFadd, hFcard⟩
    let P' : Fin k → Finset ℕ := fun j => if j = j₀ then P j₀ ∪ F else P j
    have hsub : ∀ j : Fin k, P j ⊆ P' j := by
      intro j
      by_cases hj : j = j₀
      · subst hj; simp only [P', ↓reduceIte, Finset.subset_union_left]
      · simp only [P', hj, ↓reduceIte, Finset.Subset.rfl]
    have hbound : ∀ j : Fin k, ∀ x ∈ P' j, x ≤ N := by
      intro j x hx
      by_cases hj : j = j₀
      · subst hj
        simp only [P', ↓reduceIte, Finset.mem_union] at hx
        rcases hx with hxp | hxf
        · exact (hPL j x hxp).trans (le_of_lt hLN)
        · exact (Finset.mem_Ioc.mp (hFIoc hxf)).2
      · simp only [P', hj, ↓reduceIte] at hx
        exact (hPL j x hx).trans (le_of_lt hLN)
    have hinv : PartialInv P' := by
      refine ⟨?_, ?_, ?_⟩
      · intro j x hx
        by_cases hj : j = j₀
        · subst hj
          simp only [P', ↓reduceIte, Finset.mem_coe, Finset.mem_union] at hx
          rcases hx with hxp | hxf
          · exact hP.1 j hxp
          · exact hFU hxf
        · simp only [P', hj, ↓reduceIte] at hx
          exact hP.1 j hx
      · intro j₁ j₂ hne
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        by_cases h1 : j₁ = j₀
        · subst h1
          simp only [P', ↓reduceIte, Finset.mem_union] at hx1
          simp only [P', hne.symm, ↓reduceIte] at hx2
          rcases hx1 with hxp | hxf
          · exact Finset.disjoint_left.mp (hP.2.1 j₁ j₂ hne) hxp hx2
          · have hgt : L < x := (Finset.mem_Ioc.mp (hFIoc hxf)).1
            have hle : x ≤ L := hPL j₂ x hx2
            omega
        · simp only [P', h1, ↓reduceIte] at hx1
          by_cases h2 : j₂ = j₀
          · subst h2
            simp only [P', ↓reduceIte, Finset.mem_union] at hx2
            rcases hx2 with hxp | hxf
            · exact Finset.disjoint_left.mp (hP.2.1 j₁ j₂ hne) hx1 hxp
            · have hgt : L < x := (Finset.mem_Ioc.mp (hFIoc hxf)).1
              have hle : x ≤ L := hPL j₁ x hx1
              omega
          · simp only [P', h2, ↓reduceIte] at hx2
            exact Finset.disjoint_left.mp (hP.2.1 j₁ j₂ hne) hx1 hx2
      · intro I hIne f hf
        by_cases hjI : j₀ ∈ I
        · have hfj₀ : f j₀ ∈ P j₀ ∪ F := by
            have h0 := hf j₀ hjI
            simpa only [P', ↓reduceIte] using h0
          have hfother : ∀ j ∈ I.erase j₀, f j ∈ P j := by
            intro j hj
            have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            have h0 := hf j (Finset.mem_of_mem_erase hj)
            simpa only [P', hne, ↓reduceIte] using h0
          rcases Finset.mem_union.mp hfj₀ with hxp | hxf
          · refine hP.2.2 I hIne f fun j hj => ?_
            by_cases hjj : j = j₀
            · subst hjj; exact hxp
            · exact hfother j (Finset.mem_erase.mpr ⟨hjj, hj⟩)
          · rw [← Finset.add_sum_erase I f hjI]
            by_cases hIer : (I.erase j₀).Nonempty
            · refine hFadd (f j₀) hxf (∑ j ∈ I.erase j₀, f j) ?_
              simp only [partialSums, Finset.mem_biUnion, Finset.mem_filter,
                Finset.mem_powerset, Finset.mem_image, Fintype.mem_piFinset]
              refine ⟨I.erase j₀, ⟨?_, hIer⟩,
                fun j => if j ∈ I.erase j₀ then f j else 0, ?_, ?_⟩
              · intro j hj
                exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩
              · intro j
                by_cases hj : j ∈ I.erase j₀
                · simp only [hj, ↓reduceIte]; exact hfother j hj
                · simp only [hj, ↓reduceIte, Finset.mem_singleton]
              · refine Finset.sum_congr rfl fun j hj => ?_
                simp only [hj, ↓reduceIte]
            · rw [Finset.not_nonempty_iff_eq_empty.mp hIer, Finset.sum_empty, add_zero]
              exact hFU hxf
        · refine hP.2.2 I hIne f fun j hj => ?_
          have hne : j ≠ j₀ := fun heq => hjI (heq ▸ hj)
          have h0 := hf j hj
          simpa only [P', hne, ↓reduceIte] using h0
    have hFP' : F ⊆ P' j₀ := by simp only [P', ↓reduceIte, Finset.subset_union_right]
    exact ⟨N, hLN, hN1, P', hinv, hsub, hbound,
      lt_of_lt_of_le hFcard (Finset.card_le_card hFP'), F, hFP', hFIoc, hFcard⟩
  -- Enumerate rounds via `s = t * k + j`, updating coordinate `s % k` at round `s / k`.
  let State := {st : ℕ × (Fin k → Finset ℕ) //
    PartialInv st.2 ∧ ∀ j : Fin k, ∀ x ∈ st.2 j, x ≤ st.1}
  have hinit : PartialInv (fun _ : Fin k => ∅) ∧
      ∀ j : Fin k, ∀ x ∈ (∅ : Finset ℕ), x ≤ 0 := by
    refine ⟨⟨fun _ _ hx => False.elim (Finset.notMem_empty _ hx),
      fun _ _ _ => Finset.disjoint_empty_left _, ?_⟩,
      fun _ _ hx => False.elim (Finset.notMem_empty _ hx)⟩
    intro I hI f hf
    rcases hI with ⟨j, hj⟩
    exact False.elim (Finset.notMem_empty _ (hf j hj))
  let nextState : ℕ → State → State := fun s st =>
    let j₀ : Fin k := ⟨s % k, Nat.mod_lt s hk⟩
    let ex := hsingle (s / k) st.1.1 st.1.2 j₀ st.2.1 st.2.2
    let N := Classical.choose ex
    let exP := (Classical.choose_spec ex).2.2
    let P' := Classical.choose exP
    ⟨(N, P'), (Classical.choose_spec exP).1, (Classical.choose_spec exP).2.2.1⟩
  let seq : ℕ → State := fun s => Nat.rec ⟨(0, fun _ => ∅), hinit⟩ nextState s
  have hseq_lt : ∀ s : ℕ, (seq s).1.1 < (seq (s + 1)).1.1 := fun s =>
    (Classical.choose_spec
      (hsingle (s / k) (seq s).1.1 (seq s).1.2 ⟨s % k, Nat.mod_lt s hk⟩
        (seq s).2.1 (seq s).2.2)).1
  have hseq_pos : ∀ s : ℕ, 1 ≤ (seq (s + 1)).1.1 := fun s =>
    (Classical.choose_spec
      (hsingle (s / k) (seq s).1.1 (seq s).1.2 ⟨s % k, Nat.mod_lt s hk⟩
        (seq s).2.1 (seq s).2.2)).2.1
  have hseq_mono_step : ∀ s : ℕ, ∀ j : Fin k, (seq s).1.2 j ⊆ (seq (s + 1)).1.2 j := fun s =>
    (Classical.choose_spec
      (Classical.choose_spec
        (hsingle (s / k) (seq s).1.1 (seq s).1.2 ⟨s % k, Nat.mod_lt s hk⟩
          (seq s).2.1 (seq s).2.2)).2.2).2.1
  have hseq_mono : ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → ∀ j : Fin k, (seq s₁).1.2 j ⊆ (seq s₂).1.2 j := by
    intro s₁ s₂ hle j
    induction hle with
    | refl => exact Finset.Subset.rfl
    | @step m _ ih => exact ih.trans (hseq_mono_step m j)
  have hseq_strict : StrictMono (fun s : ℕ => (seq s).1.1) :=
    strictMono_nat_of_lt_succ hseq_lt
  have hseq_block : ∀ s : ℕ, ∃ F : Finset ℕ,
      F ⊆ (seq (s + 1)).1.2 ⟨s % k, Nat.mod_lt s hk⟩ ∧
      F ⊆ Finset.Ioc (seq s).1.1 (seq (s + 1)).1.1 ∧
      g (s / k) (seq (s + 1)).1.1 < F.card := fun s =>
    (Classical.choose_spec
      (Classical.choose_spec
        (hsingle (s / k) (seq s).1.1 (seq s).1.2 ⟨s % k, Nat.mod_lt s hk⟩
          (seq s).2.1 (seq s).2.2)).2.2).2.2.2.2
  let B : Fin k → Set ℕ := fun j => ⋃ s : ℕ, ((seq s).1.2 j : Set ℕ)
  have hBU : ∀ j : Fin k, B j ⊆ U := by
    intro j x hx
    rcases Set.mem_iUnion.mp hx with ⟨s, hs⟩
    exact (seq s).2.1.1 j hs
  have hBpos : ∀ j : Fin k, IsPosIntSet (B j) := fun j x hx => hUpos x (hBU j hx)
  have hBdisj : Pairwise (fun j₁ j₂ : Fin k => Disjoint (B j₁) (B j₂)) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases Set.mem_iUnion.mp hx1 with ⟨s₁, hs₁⟩
    rcases Set.mem_iUnion.mp hx2 with ⟨s₂, hs₂⟩
    have h1 : x ∈ (seq (max s₁ s₂)).1.2 j₁ := hseq_mono (le_max_left _ _) j₁ hs₁
    have h2 : x ∈ (seq (max s₁ s₂)).1.2 j₂ := hseq_mono (le_max_right _ _) j₂ hs₂
    exact Finset.disjoint_left.mp ((seq (max s₁ s₂)).2.1.2.1 j₁ j₂ hne) h1 h2
  have hBwit : ∀ j : Fin k, ∃ W : ℕ → ℕ, StrictMono W ∧ (∀ t : ℕ, 1 ≤ W t) ∧
      ∀ t : ℕ, g t (W t) < prefixCount (B j) (W t) ∧
        ∃ x ∈ B j, (seq (t * k + j.1)).1.1 < x := by
    intro j
    let idx : ℕ → ℕ := fun t => t * k + j.1
    have hidx_strict : StrictMono idx := by
      intro t₁ t₂ ht
      dsimp only [idx]
      have hmul : t₁ * k < t₂ * k := Nat.mul_lt_mul_of_pos_right ht hk
      omega
    have hidx_mod : ∀ t : ℕ, (⟨idx t % k, Nat.mod_lt (idx t) hk⟩ : Fin k) = j := by
      intro t
      apply Fin.ext
      simp only [idx, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
    have hidx_div : ∀ t : ℕ, idx t / k = t := by
      intro t
      dsimp only [idx]
      rw [mul_comm t k, Nat.mul_add_div hk, Nat.div_eq_zero_iff.mpr (Or.inr j.2), add_zero]
    let W : ℕ → ℕ := fun t => (seq (idx t + 1)).1.1
    refine ⟨W, fun t₁ t₂ ht => hseq_strict (Nat.add_lt_add_right (hidx_strict ht) 1),
      fun t => hseq_pos (idx t), fun t => ?_⟩
    rcases hseq_block (idx t) with ⟨F, hFP, hFIoc, hFcard⟩
    rw [hidx_mod t] at hFP
    rw [hidx_div t] at hFcard
    have hFB : (↑F : Set ℕ) ⊆ B j := fun x hx =>
      Set.mem_iUnion.mpr ⟨idx t + 1, hFP hx⟩
    have hFN : ∀ x ∈ F, 1 ≤ x ∧ x ≤ W t := by
      intro x hx
      have hmem := Finset.mem_Ioc.mp (hFIoc hx)
      exact ⟨by omega, hmem.2⟩
    have hcnt : g t (W t) < prefixCount (B j) (W t) :=
      lt_of_lt_of_le hFcard (card_le_prefixCount_of_subset hFB hFN)
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    rcases hFne with ⟨x, hx⟩
    exact ⟨hcnt, x, hFB hx, (Finset.mem_Ioc.mp (hFIoc hx)).1⟩
  have hBinf : ∀ j : Fin k, (B j).Infinite := by
    intro j
    rcases hBwit j with ⟨_, _, _, hw⟩
    refine Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ => ?_
    rcases hw (M + 1) with ⟨_, x, hxB, hxgt⟩
    have hge : M + 1 ≤ (seq ((M + 1) * k + j.1)).1.1 := by
      have h1 : M + 1 ≤ (M + 1) * k + j.1 := by
        have hmk : M + 1 ≤ (M + 1) * k := Nat.le_mul_of_pos_right (M + 1) hk
        omega
      exact h1.trans (hseq_strict.id_le _)
    have hxle : x ≤ M := hM hxB
    omega
  have hBsum : ∀ (I : Finset (Fin k)), I.Nonempty → ∀ f : Fin k → ℕ,
      (∀ j ∈ I, f j ∈ B j) → (∑ j ∈ I, f j) ∈ U := by
    intro I hIne f hf
    let sOf : Fin k → ℕ := fun j =>
      if hj : j ∈ I then Classical.choose (Set.mem_iUnion.mp (hf j hj)) else 0
    let Smax : ℕ := I.sup sOf
    refine (seq Smax).2.1.2.2 I hIne f fun j hj => ?_
    have hsj : f j ∈ (seq (sOf j)).1.2 j := by
      have hdef : sOf j = Classical.choose (Set.mem_iUnion.mp (hf j hj)) := dif_pos hj
      rw [hdef]
      exact Classical.choose_spec (Set.mem_iUnion.mp (hf j hj))
    exact hseq_mono (Finset.le_sup hj) j hsj
  refine ⟨B, hBU, hBpos, hBdisj, hBinf, hBsum, fun j => ?_⟩
  rcases hBwit j with ⟨W, hWs, hWp, hw⟩
  exact ⟨W, hWs, hWp, fun t => (hw t).1⟩

private lemma idempotent_set_partial_sumsets {k : ℕ} {H R : ℕ → ℕ} (hR : StrictMono R)
    (hRsub : ∀ m : ℕ, (m + 1) * H (R m) < R m) {p : Ultrafilter ℕ}
    (hp : p ∈ subseqDensityCarrier R) (hidem : uadd p p = p) {A : Set ℕ} (hA : A ∈ p)
    (pad : ℕ) :
    ∃ B : Fin k → Set ℕ,
      (∀ j : Fin k, B j ⊆ A) ∧
      (∀ j : Fin k, IsPosIntSet (B j)) ∧
      Pairwise (fun j₁ j₂ : Fin k => Disjoint (B j₁) (B j₂)) ∧
      (∀ j : Fin k, (B j).Infinite) ∧
      (∀ (I : Finset (Fin k)), I.Nonempty → ∀ f : Fin k → ℕ,
        (∀ j ∈ I, f j ∈ B j) → (∑ j ∈ I, f j) ∈ A) ∧
      (∀ j : Fin k, {N : ℕ | 1 ≤ N ∧ H N + pad < prefixCount (B j) N}.Infinite) := by
  let Apos : Set ℕ := A ∩ {n : ℕ | 1 ≤ n}
  have hApos_mem : Apos ∈ p := Filter.inter_mem hA (posInts_mem_subseqDensity hp)
  let U : Set ℕ := ustar p Apos
  have hUmem : U ∈ p := ustar_mem_of_idempotent hidem hApos_mem
  have hUpos : IsPosIntSet U := fun _ hn => hn.1.2
  have hUA : U ⊆ A := fun _ hn => hn.1.1
  have hstep : ∀ (_ L : ℕ) (S : Finset ℕ), (↑S : Set ℕ) ⊆ U →
      ∃ N : ℕ, L < N ∧ 1 ≤ N ∧
        ∃ F : Finset ℕ, F ⊆ Finset.Ioc L N ∧ (↑F : Set ℕ) ⊆ U ∧
          (∀ x ∈ F, ∀ s ∈ S, x + s ∈ U) ∧ H N + pad < F.card := by
    intro _ L S hSU
    let E : Set ℕ := U ∩ ⋂ s ∈ S, preShift U s
    have hEmem : E ∈ p := by
      refine Filter.inter_mem hUmem ?_
      exact (Filter.biInter_finset_mem S).mpr fun s hs => preShift_ustar_mem hidem (hSU hs)
    rcases extract_block_along_scale hR hRsub (hp E hEmem) pad L with
      ⟨N, hLN, hN1, F, hFIoc, hFE, hFcard⟩
    refine ⟨N, hLN, hN1, F, hFIoc, fun x hx => (hFE hx).1, ?_, hFcard⟩
    intro x hx s hs
    exact Set.mem_iInter₂.mp (hFE hx).2 s hs
  rcases build_partial_sumset_family (k := k) hUpos (fun _ N => H N + pad) hstep with
    ⟨B, hBU, hBpos, hBdisj, hBinf, hBsum, hBwit⟩
  refine ⟨B, fun j => (hBU j).trans hUA, hBpos, hBdisj, hBinf,
    fun I hI f hf => hUA (hBsum I hI f hf), fun j => ?_⟩
  rcases hBwit j with ⟨W, hWs, hWp, hw⟩
  refine (Set.infinite_range_of_injective hWs.injective).mono ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨hWp t, hw t⟩

private lemma ultrafilter_biUnion_finset_mem {α : Type*} (p : Ultrafilter ℕ) (s : Finset α)
    (f : α → Set ℕ) (h : (⋃ a ∈ s, f a) ∈ p) : ∃ a ∈ s, f a ∈ p := by
  by_contra hnone
  have hcompl : ∀ a ∈ s, (f a)ᶜ ∈ p := fun a ha =>
    Ultrafilter.compl_mem_iff_notMem.mpr fun hfa => hnone ⟨a, ha, hfa⟩
  have hinter : (⋂ a ∈ s, (f a)ᶜ) ∈ p := (Filter.biInter_finset_mem s).mpr hcompl
  have hemp : (∅ : Set ℕ) ∈ (p : Filter ℕ) := by
    refine Filter.mem_of_superset (Filter.inter_mem h hinter) ?_
    rintro x ⟨h1, h2⟩
    rcases Set.mem_iUnion₂.mp h1 with ⟨a, ha, hxa⟩
    exact (Set.mem_iInter₂.mp h2 a ha) hxa
  exact Filter.empty_notMem (p : Filter ℕ) hemp

/-- For every `r ≥ 1`, `k ≥ 1`, function `H : ℕ → ℕ` with `lowerGrowthRatio H = 0`, and `r`-coloring
`c : ℕ → Fin r`, there exist a color `col : Fin r` and `k` pairwise disjoint infinite subsets
`B_0, ..., B_{k-1}` of `{1, 2, ...}` such that every nonempty partial sum `∑_{j ∈ I} f j` (with
`f j ∈ B_j`) has color `col` and `|B_j ∩ [1, N]| > H N` for infinitely many `N ≥ 1` for each `j`. -/
theorem subseq_idempotent_partial_sumsets {r k : ℕ} (_hr : 1 ≤ r) (_hk : 1 ≤ k) {H : ℕ → ℕ}
    (hH : lowerGrowthRatio H = 0) (c : ℕ → Fin r) :
    ∃ col : Fin r, ∃ B : Fin k → Set ℕ,
      (∀ j : Fin k, IsPosIntSet (B j)) ∧
      Pairwise (fun j₁ j₂ : Fin k => Disjoint (B j₁) (B j₂)) ∧
      (∀ j : Fin k, (B j).Infinite) ∧
      (∀ (I : Finset (Fin k)), I.Nonempty → ∀ f : Fin k → ℕ,
        (∀ j ∈ I, f j ∈ B j) → c (∑ j ∈ I, f j) = col) ∧
      (∀ j : Fin k, {N : ℕ | 1 ≤ N ∧ H N < prefixCount (B j) N}.Infinite) := by
  rcases exists_sublinear_scale hH with ⟨R, hR, _, hRsub⟩
  rcases exists_idempotent_subseqDensity hR with ⟨p, hp, hidem⟩
  have hcover : (⋃ col ∈ (Finset.univ : Finset (Fin r)), {n : ℕ | c n = col}) ∈ p := by
    have heq : (⋃ col ∈ (Finset.univ : Finset (Fin r)), {n : ℕ | c n = col}) = Set.univ := by
      ext n
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, Set.mem_ofPred_eq, Set.mem_univ,
        exists_eq']
    rw [heq]
    exact Filter.univ_mem
  rcases ultrafilter_biUnion_finset_mem p (Finset.univ : Finset (Fin r)) _ hcover with
    ⟨col, _, hcol⟩
  rcases idempotent_set_partial_sumsets (k := k) hR hRsub hp hidem hcol 0 with
    ⟨B, _, hBpos, hBdisj, hBinf, hBsum, hBinfN⟩
  refine ⟨col, B, hBpos, hBdisj, hBinf, hBsum, fun j => (hBinfN j).mono ?_⟩
  intro N hN
  exact ⟨hN.1, by simpa only [add_zero] using hN.2⟩

/-- Syndetic extension: for every `k ≥ 1`, function `H : ℕ → ℕ` with `lowerGrowthRatio H = 0`, and
syndetic subset `A` of `{1, 2, ...}`, there exist infinite subsets `B_0, ..., B_{k-1}` of
`{1, 2, ...}` with `B_0 + ... + B_{k-1} ⊆ A` and `|B_j ∩ [1, N]| > H N` for infinitely many `N ≥ 1`
for every `j`. -/
theorem syndetic_kfold_growth_unbounded {k : ℕ} (hk : 1 ≤ k) {H : ℕ → ℕ}
    (hH : lowerGrowthRatio H = 0) {A : Set ℕ} (hA : IsSyndeticPos A) :
    ∃ B : Fin k → Set ℕ,
      (∀ j : Fin k, IsPosIntSet (B j)) ∧
      (∀ j : Fin k, (B j).Infinite) ∧
      (∀ f : Fin k → ℕ, (∀ j : Fin k, f j ∈ B j) → (∑ j : Fin k, f j) ∈ A) ∧
      (∀ j : Fin k, {N : ℕ | 1 ≤ N ∧ H N < prefixCount (B j) N}.Infinite) := by
  rcases hA with ⟨_, G, hG⟩
  rcases exists_sublinear_scale hH with ⟨R, hR, _, hRsub⟩
  rcases exists_idempotent_subseqDensity hR with ⟨p, hp, hidem⟩
  have hcover : (⋃ g ∈ Finset.range (G + 1), preShift A g) ∈ p := by
    refine Filter.mem_of_superset (posInts_mem_subseqDensity hp) fun n hn => ?_
    rcases hG n hn with ⟨g, hg, hng⟩
    exact Set.mem_biUnion (Finset.mem_range.mpr (by omega)) hng
  rcases ultrafilter_biUnion_finset_mem p (Finset.range (G + 1)) _ hcover with
    ⟨g₀, _, hg₀mem⟩
  rcases idempotent_set_partial_sumsets (k := k) hR hRsub hp hidem hg₀mem g₀ with
    ⟨B', _, hB'pos, _, hB'inf, hB'sum, hB'infN⟩
  let j₀ : Fin k := ⟨0, hk⟩
  let B : Fin k → Set ℕ := fun j => if j = j₀ then (· + g₀) '' B' j₀ else B' j
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro j x hx
    by_cases hj : j = j₀
    · rw [hj] at hx
      simp only [B, ↓reduceIte, Set.mem_image] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact le_trans (hB'pos j₀ y hy) (Nat.le_add_right y g₀)
    · simp only [B, hj, ↓reduceIte] at hx
      exact hB'pos j x hx
  · intro j
    by_cases hj : j = j₀
    · rw [hj]
      simp only [B, ↓reduceIte]
      exact (hB'inf j₀).image fun _ _ _ _ hxy => Nat.add_right_cancel hxy
    · simp only [B, hj, ↓reduceIte]
      exact hB'inf j
  · intro f hf
    have hfj₀ : f j₀ ∈ (· + g₀) '' B' j₀ := by
      have h0 := hf j₀
      simpa only [B, ↓reduceIte] using h0
    rcases hfj₀ with ⟨y₀, hy₀, hy₀eq⟩
    let f' : Fin k → ℕ := fun j => if j = j₀ then y₀ else f j
    have hf'mem : ∀ j ∈ (Finset.univ : Finset (Fin k)), f' j ∈ B' j := by
      intro j _
      by_cases hj : j = j₀
      · subst hj; simp only [f', ↓reduceIte]; exact hy₀
      · have h0 := hf j
        simp only [B, f', hj, ↓reduceIte] at h0 ⊢
        exact h0
    have hpre : (∑ j : Fin k, f' j) ∈ preShift A g₀ :=
      hB'sum Finset.univ ⟨j₀, Finset.mem_univ j₀⟩ f' hf'mem
    have hsum_eq : (∑ j : Fin k, f j) = (∑ j : Fin k, f' j) + g₀ := by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀),
        ← Finset.add_sum_erase Finset.univ f' (Finset.mem_univ j₀)]
      have her : ∑ j ∈ Finset.univ.erase j₀, f j = ∑ j ∈ Finset.univ.erase j₀, f' j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp only [f', hne, ↓reduceIte]
      rw [her, ← hy₀eq]
      simp only [f', ↓reduceIte]
      ring
    rw [hsum_eq]
    exact hpre
  · intro j
    by_cases hj : j = j₀
    · rw [hj]
      refine (hB'infN j₀).mono fun N hN => ⟨hN.1, ?_⟩
      simp only [B, ↓reduceIte]
      have hshift_le : prefixCount (B' j₀) N ≤ prefixCount ((· + g₀) '' B' j₀) N + g₀ := by
        have hpre_eq : preShift ((· + g₀) '' B' j₀) g₀ = B' j₀ := by
          ext m
          simp only [preShift, Set.mem_ofPred_eq, Set.mem_image]
          constructor
          · rintro ⟨y, hy, hyeq⟩
            have : y = m := by omega
            rwa [← this]
          · intro hm
            exact ⟨m, hm, rfl⟩
        have h1 := prefixCount_preShift_le ((· + g₀) '' B' j₀) g₀ N
        rwa [hpre_eq] at h1
      have h2 := hN.2
      omega
    · refine (hB'infN j).mono fun N hN => ⟨hN.1, ?_⟩
      simp only [B, hj, ↓reduceIte]
      have h2 := hN.2
      omega

/-! ## Section 4: Universal Borel-normal colorings and the Question 3.4 dichotomy -/

private lemma blockLen_pos {r L : ℕ} (hr : 1 ≤ r) (hL : 1 ≤ L) : 0 < blockLen r L :=
  Nat.mul_pos hL (Nat.pow_pos hr)

private lemma stageReps_pos {r : ℕ} (hr : 1 ≤ r) (L : ℕ) : 0 < stageReps r L :=
  Nat.pow_pos hr

private lemma stageLen_pos {r L : ℕ} (hr : 1 ≤ r) (hL : 1 ≤ L) : 0 < stageLen r L :=
  Nat.mul_pos (stageReps_pos hr L) (blockLen_pos hr hL)

private lemma stageLen_eq (r L : ℕ) : stageLen r L = L * r ^ (L ^ 2 + L) := by
  unfold stageLen stageReps blockLen
  rw [pow_add]
  ring

private lemma stageStart_one (r : ℕ) : stageStart r 1 = 0 := by
  simp only [stageStart, Finset.Ico_self, Finset.sum_empty]

private lemma stageStart_succ (r : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    stageStart r (L + 1) = stageStart r L + stageLen r L := by
  unfold stageStart
  exact Finset.sum_Ico_succ_top hL (stageLen r)

private lemma stageStart_mono (r : ℕ) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    stageStart r L₁ ≤ stageStart r L₂ := by
  unfold stageStart
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right h)

private lemma stageStart_strictMono {r : ℕ} (hr : 1 ≤ r) {L₁ L₂ : ℕ} (h1 : 1 ≤ L₁)
    (hlt : L₁ < L₂) : stageStart r L₁ < stageStart r L₂ := by
  have hstep : stageStart r L₁ < stageStart r (L₁ + 1) := by
    rw [stageStart_succ r h1]
    exact Nat.lt_add_of_pos_right (stageLen_pos hr h1)
  exact lt_of_lt_of_le hstep (stageStart_mono r hlt)

private lemma stageStart_ge_pred {r : ℕ} (hr : 1 ≤ r) (L : ℕ) :
    L - 1 ≤ stageStart r L := by
  unfold stageStart
  have h1 : ∑ i ∈ Finset.Ico 1 L, (1 : ℕ) ≤ ∑ i ∈ Finset.Ico 1 L, stageLen r i := by
    refine Finset.sum_le_sum fun i hi => ?_
    exact stageLen_pos hr (Finset.mem_Ico.mp hi).1
  simpa only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] using h1

private def stageRec (r n : ℕ) (fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (fun cur => cur)
    (fun _ rec cur => if n < stageStart r (cur + 1) then cur else rec (cur + 1)) fuel

private lemma stageSearch_spec (r n : ℕ) :
    ∀ (fuel cur : ℕ), 1 ≤ cur → stageStart r cur ≤ n → n < stageStart r (cur + fuel) →
      1 ≤ stageRec r n fuel cur ∧
        stageStart r (stageRec r n fuel cur) ≤ n ∧
        n < stageStart r (stageRec r n fuel cur + 1)
  | 0, cur, _, hle, hlt => by
    rw [add_zero] at hlt
    exact False.elim ((not_lt_of_ge hle) hlt)
  | fuel + 1, cur, hcur, hle, hlt => by
    change 1 ≤ (if n < stageStart r (cur + 1) then cur else stageRec r n fuel (cur + 1)) ∧
      stageStart r (if n < stageStart r (cur + 1) then cur else stageRec r n fuel (cur + 1)) ≤ n ∧
      n < stageStart r
        ((if n < stageStart r (cur + 1) then cur else stageRec r n fuel (cur + 1)) + 1)
    by_cases hc : n < stageStart r (cur + 1)
    · rw [if_pos hc]
      exact ⟨hcur, hle, hc⟩
    · rw [if_neg hc]
      refine stageSearch_spec r n fuel (cur + 1) (by omega) (not_lt.mp hc) ?_
      have heq : cur + 1 + fuel = cur + (fuel + 1) := by omega
      rwa [heq]

private lemma stageOf_spec {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    1 ≤ stageOf r n ∧ stageStart r (stageOf r n) ≤ n ∧ n < stageStart r (stageOf r n + 1) := by
  refine stageSearch_spec r n (n + 1) 1 le_rfl ?_ ?_
  · rw [stageStart_one]; exact Nat.zero_le n
  · have hge := stageStart_ge_pred (by omega : 1 ≤ r) (1 + (n + 1))
    omega

private lemma stageOf_eq_of_mem {r L n : ℕ} (hr : 2 ≤ r) (_hL : 1 ≤ L)
    (hlo : stageStart r L ≤ n) (hhi : n < stageStart r (L + 1)) :
    stageOf r n = L := by
  rcases stageOf_spec hr n with ⟨h1, h2, h3⟩
  have hr1 : 1 ≤ r := by omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : stageStart r (stageOf r n + 1) ≤ stageStart r L := stageStart_mono r hlt
    omega
  · have : stageStart r (L + 1) ≤ stageStart r (stageOf r n) := stageStart_mono r hgt
    omega

/-- Every symbol of `normalWord r` lies strictly below `r` (for `r ≥ 2`). -/
theorem normalWord_lt {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : normalWord r n < r :=
  Nat.mod_lt _ (by omega)

private lemma normalWord_at {r L s m j : ℕ} (hr : 2 ≤ r) (hL : 1 ≤ L)
    (hs : s < stageReps r L) (hm : m < r ^ L) (hj : j < L) :
    normalWord r (stageStart r L + (s * blockLen r L + (m * L + j))) = (m / r ^ j) % r := by
  have hmj : m * L + j < blockLen r L := by
    unfold blockLen
    have h1 : (m + 1) * L ≤ r ^ L * L := Nat.mul_le_mul_right L hm
    have h2 : r ^ L * L = L * r ^ L := mul_comm _ _
    have h3 : (m + 1) * L = m * L + L := by ring
    omega
  have htot : s * blockLen r L + (m * L + j) < stageLen r L := by
    unfold stageLen
    have h1 : (s + 1) * blockLen r L ≤ stageReps r L * blockLen r L :=
      Nat.mul_le_mul_right (blockLen r L) hs
    have h2 : (s + 1) * blockLen r L = s * blockLen r L + blockLen r L := by ring
    omega
  let n : ℕ := stageStart r L + (s * blockLen r L + (m * L + j))
  have hstage : stageOf r n = L := by
    refine stageOf_eq_of_mem hr hL (Nat.le_add_right _ _) ?_
    rw [stageStart_succ r hL]
    exact Nat.add_lt_add_left htot _
  have hsub : n - stageStart r L = s * blockLen r L + (m * L + j) :=
    Nat.add_sub_cancel_left _ _
  have hoff : (n - stageStart r L) % blockLen r L = m * L + j := by
    rw [hsub, mul_comm s (blockLen r L), Nat.mul_add_mod, Nat.mod_eq_of_lt hmj]
  have hdiv : (m * L + j) / L = m := by
    rw [mul_comm m L, Nat.mul_add_div (by omega : 0 < L),
      Nat.div_eq_zero_iff.mpr (Or.inr hj), add_zero]
  have hmod : (m * L + j) % L = j := by
    rw [mul_comm m L, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  unfold normalWord
  change (((n - stageStart r (stageOf r n)) % blockLen r (stageOf r n) / stageOf r n) /
    r ^ ((n - stageStart r (stageOf r n)) % blockLen r (stageOf r n) % stageOf r n)) % r =
    (m / r ^ j) % r
  rw [hstage, hoff, hdiv, hmod]

/-- Exact base-`r` digit-pinning count on `{0, ..., r ^ L - 1}`: fixing the base-`r` digits at all
positions `i ∈ S ⊆ {0, ..., L - 1}` yields exactly `r ^ (L - |S|)` integers. -/
private lemma card_digits_fixed {r : ℕ} (hr : 2 ≤ r) :
    ∀ (L : ℕ) (S : Finset ℕ), (∀ i ∈ S, i < L) → ∀ (val : ℕ → ℕ), (∀ i ∈ S, val i < r) →
      ((Finset.range (r ^ L)).filter (fun m => ∀ i ∈ S, (m / r ^ i) % r = val i)).card =
        r ^ (L - S.card)
  | 0, S, hS, _, _ => by
    have hSemp : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
      have := hS i hi; omega
    subst hSemp
    simp only [pow_zero, Finset.card_empty, Nat.sub_zero, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, Finset.filter_true_of_mem, Finset.card_range]
  | L + 1, S, hS, val, hval => by
    have hrp : 0 < r := by omega
    have hrLp : 0 < r ^ L := Nat.pow_pos hrp
    let S' : Finset ℕ := S.erase L
    have hS'lt : ∀ i ∈ S', i < L := by
      intro i hi
      rcases Finset.mem_erase.mp hi with ⟨hne, hiS⟩
      have hlt := hS i hiS
      omega
    have hS'val : ∀ i ∈ S', val i < r := fun i hi => hval i (Finset.mem_of_mem_erase hi)
    have ih := card_digits_fixed hr L S' hS'lt val hS'val
    let Qset : Finset ℕ :=
      if L ∈ S then {val L} else Finset.range r
    let Dset : Finset ℕ :=
      (Finset.range (r ^ L)).filter (fun d => ∀ i ∈ S', (d / r ^ i) % r = val i)
    let Target : Finset ℕ :=
      (Finset.range (r ^ (L + 1))).filter (fun m => ∀ i ∈ S, (m / r ^ i) % r = val i)
    have hdigit_low : ∀ (q d i : ℕ), i < L → ((q * r ^ L + d) / r ^ i) % r = (d / r ^ i) % r := by
      intro q d i hi
      have hpow : r ^ L = r ^ (L - i) * r ^ i := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hi)]
      have hri : 0 < r ^ i := Nat.pow_pos hrp
      rw [hpow, ← mul_assoc, mul_comm (q * r ^ (L - i)) (r ^ i), Nat.mul_add_div hri]
      have hdvd : r ∣ q * r ^ (L - i) := by
        have hpos : 1 ≤ L - i := by omega
        refine dvd_mul_of_dvd_right ?_ q
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : L - i ≠ 0) with ⟨u, hu⟩
        rw [hu, pow_succ]
        exact dvd_mul_left r (r ^ u)
      rcases hdvd with ⟨w, hw⟩
      rw [hw, Nat.mul_add_mod]
    have hdigit_top : ∀ (q d : ℕ), q < r → d < r ^ L →
        ((q * r ^ L + d) / r ^ L) % r = q := by
      intro q d hq hd
      rw [mul_comm q (r ^ L), Nat.mul_add_div hrLp,
        Nat.div_eq_zero_iff.mpr (Or.inr hd), add_zero, Nat.mod_eq_of_lt hq]
    have hbij : Target.card = (Qset ×ˢ Dset).card := by
      symm
      refine Finset.card_bij (fun p _ => p.1 * r ^ L + p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hq, hd⟩
        rcases Finset.mem_filter.mp hd with ⟨hdr, hdcond⟩
        have hdl : p.2 < r ^ L := Finset.mem_range.mp hdr
        have hql : p.1 < r := by
          by_cases hLS : L ∈ S
          · simp only [Qset, hLS, ↓reduceIte, Finset.mem_singleton] at hq
            rw [hq]; exact hval L hLS
          · simp only [Qset, hLS, ↓reduceIte, Finset.mem_range] at hq
            exact hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · rw [pow_succ']
          have h1 : (p.1 + 1) * r ^ L ≤ r * r ^ L := Nat.mul_le_mul_right (r ^ L) hql
          have h2 : (p.1 + 1) * r ^ L = p.1 * r ^ L + r ^ L := by ring
          omega
        · intro i hi
          by_cases hiL : i = L
          · subst hiL
            rw [hdigit_top p.1 p.2 hql hdl]
            simp only [Qset, hi, ↓reduceIte, Finset.mem_singleton] at hq
            exact hq
          · have hiS' : i ∈ S' := Finset.mem_erase.mpr ⟨hiL, hi⟩
            rw [hdigit_low p.1 p.2 i (hS'lt i hiS')]
            exact hdcond i hiS'
      · intro p₁ hp₁ p₂ hp₂ heq
        have hd₁ : p₁.2 < r ^ L :=
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).1
        have hd₂ : p₂.2 < r ^ L :=
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).1
        have hqeq : p₁.1 = p₂.1 := by
          have h1 : (p₁.1 * r ^ L + p₁.2) / r ^ L = p₁.1 := by
            rw [mul_comm p₁.1, Nat.mul_add_div hrLp,
              Nat.div_eq_zero_iff.mpr (Or.inr hd₁), add_zero]
          have h2 : (p₂.1 * r ^ L + p₂.2) / r ^ L = p₂.1 := by
            rw [mul_comm p₂.1, Nat.mul_add_div hrLp,
              Nat.div_eq_zero_iff.mpr (Or.inr hd₂), add_zero]
          rw [← h1, heq, h2]
        have hdeq : p₁.2 = p₂.2 := by
          rw [hqeq] at heq
          exact Nat.add_left_cancel heq
        exact Prod.ext hqeq hdeq
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmr, hmcond⟩
        have hml : m < r ^ (L + 1) := Finset.mem_range.mp hmr
        let q : ℕ := m / r ^ L
        let d : ℕ := m % r ^ L
        have hdl : d < r ^ L := Nat.mod_lt m hrLp
        have hdecomp : q * r ^ L + d = m := by
          rw [mul_comm q (r ^ L)]
          exact Nat.div_add_mod m (r ^ L)
        have hql : q < r := by
          rw [pow_succ'] at hml
          exact (Nat.div_lt_iff_lt_mul hrLp).mpr hml
        refine ⟨(q, d), Finset.mem_product.mpr ⟨?_, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hdl, ?_⟩⟩, hdecomp⟩
        · by_cases hLS : L ∈ S
          · simp only [Qset, hLS, ↓reduceIte, Finset.mem_singleton]
            have hc := hmcond L hLS
            rw [← hdecomp, hdigit_top q d hql hdl] at hc
            exact hc
          · simp only [Qset, hLS, ↓reduceIte, Finset.mem_range]
            exact hql
        · intro i hi
          have hc := hmcond i (Finset.mem_of_mem_erase hi)
          rw [← hdecomp, hdigit_low q d i (hS'lt i hi)] at hc
          exact hc
    change Target.card = r ^ (L + 1 - S.card)
    rw [hbij, Finset.card_product, ih]
    by_cases hLS : L ∈ S
    · have hQ : Qset.card = 1 := by simp only [Qset, hLS, ↓reduceIte, Finset.card_singleton]
      have hScard : S.card = S'.card + 1 := (Finset.card_erase_add_one hLS).symm
      rw [hQ, one_mul, hScard, Nat.add_sub_add_right]
    · have hQ : Qset.card = r := by simp only [Qset, hLS, ↓reduceIte, Finset.card_range]
      have hS'eq : S' = S := Finset.erase_eq_of_notMem hLS
      have hSle : S.card ≤ L := by
        have hsub : S ⊆ Finset.range L := fun i hi =>
          Finset.mem_range.mpr (hS'lt i (hS'eq.symm ▸ hi))
        exact (Finset.card_le_card hsub).trans (Finset.card_range L).le
      rw [hQ, hS'eq, show L + 1 - S.card = (L - S.card) + 1 by omega, pow_succ']

private def cylHits (r m : ℕ) (shifts pat : Fin m → ℕ) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter (fun n => ∀ u : Fin m, normalWord r (n + shifts u) = pat u)).card

private lemma cylHits_split (r m : ℕ) (shifts pat : Fin m → ℕ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    cylHits r m shifts pat a c =
      cylHits r m shifts pat a b + cylHits r m shifts pat b c := by
  unfold cylHits
  have hun : Finset.Ico a b ∪ Finset.Ico b c = Finset.Ico a c := Finset.Ico_union_Ico_eq_Ico hab hbc
  have hdisj : Disjoint (Finset.Ico a b) (Finset.Ico b c) :=
    Finset.Ico_disjoint_Ico_consecutive a b c
  rw [← hun, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]

private lemma cylHits_le_len (r m : ℕ) (shifts pat : Fin m → ℕ) (a b : ℕ) :
    cylHits r m shifts pat a b ≤ b - a :=
  (Finset.card_filter_le _ _).trans (by simp only [Nat.card_Ico, le_rfl])

/-- Exact two-sided single-block count on `[stageStart r L + s * blockLen r L,
stageStart r L + (s + 1) * blockLen r L)` whenever `D < L`. -/
private lemma cylHits_single_block {r m D L s : ℕ} (hr : 2 ≤ r)
    {shifts pat : Fin m → ℕ} (hinj : Function.Injective shifts)
    (hpat : ∀ u : Fin m, pat u < r) (hD : ∀ u : Fin m, shifts u ≤ D)
    (hDL : D < L) (hs : s < stageReps r L) :
    (L - D) * r ^ (L - m) ≤
        cylHits r m shifts pat (stageStart r L + s * blockLen r L)
          (stageStart r L + (s + 1) * blockLen r L) ∧
      cylHits r m shifts pat (stageStart r L + s * blockLen r L)
          (stageStart r L + (s + 1) * blockLen r L) ≤
        (L - D) * r ^ (L - m) + D * r ^ L := by
  have hL1 : 1 ≤ L := by omega
  let base : ℕ := stageStart r L + s * blockLen r L
  let P : ℕ → Prop := fun n => ∀ u : Fin m, normalWord r (n + shifts u) = pat u
  have hrewrite :
      cylHits r m shifts pat base (stageStart r L + (s + 1) * blockLen r L) =
        ∑ j ∈ Finset.range L,
          ((Finset.range (r ^ L)).filter (fun w => P (base + (w * L + j)))).card := by
    unfold cylHits
    have hsum :
        ∑ j ∈ Finset.range L,
          ((Finset.range (r ^ L)).filter (fun w => P (base + (w * L + j)))).card =
        ((Finset.range L ×ˢ Finset.range (r ^ L)).filter
          (fun p => P (base + (p.2 * L + p.1)))).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_filter]
    rw [hsum]
    symm
    refine Finset.card_bij (fun p _ => base + (p.2 * L + p.1)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hP⟩
      rcases Finset.mem_product.mp hprod with ⟨hj, hw⟩
      have hjl : p.1 < L := Finset.mem_range.mp hj
      have hwl : p.2 < r ^ L := Finset.mem_range.mp hw
      have hlt : p.2 * L + p.1 < blockLen r L := by
        unfold blockLen
        have h1 : (p.2 + 1) * L ≤ r ^ L * L := Nat.mul_le_mul_right L hwl
        have h2 : (p.2 + 1) * L = p.2 * L + L := by ring
        have h3 : r ^ L * L = L * r ^ L := mul_comm _ _
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, ?_⟩, hP⟩
      have hend : stageStart r L + (s + 1) * blockLen r L = base + blockLen r L := by
        dsimp only [base]; ring
      rw [hend]
      exact Nat.add_lt_add_left hlt base
    · intro p₁ hp₁ p₂ hp₂ heq
      have hj₁ : p₁.1 < L :=
        Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
      have hj₂ : p₂.1 < L :=
        Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
      have hadd := Nat.add_left_cancel heq
      have h1 : p₁.1 = p₂.1 := by
        have hm1 : (p₁.2 * L + p₁.1) % L = p₁.1 := by
          rw [mul_comm p₁.2, Nat.mul_add_mod, Nat.mod_eq_of_lt hj₁]
        have hm2 : (p₂.2 * L + p₂.1) % L = p₂.1 := by
          rw [mul_comm p₂.2, Nat.mul_add_mod, Nat.mod_eq_of_lt hj₂]
        rw [← hm1, hadd, hm2]
      have h2 : p₁.2 = p₂.2 := by
        rw [h1] at hadd
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < L) (Nat.add_right_cancel hadd)
      exact Prod.ext h1 h2
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hIco, hP⟩
      rcases Finset.mem_Ico.mp hIco with ⟨hlo, hhi⟩
      have hend : stageStart r L + (s + 1) * blockLen r L = base + blockLen r L := by
        dsimp only [base]; ring
      rw [hend] at hhi
      let off : ℕ := n - base
      have hoff : off < blockLen r L := by omega
      let j : ℕ := off % L
      let w : ℕ := off / L
      have hjl : j < L := Nat.mod_lt off (by omega)
      have hdecomp : w * L + j = off := by
        rw [mul_comm w L]; exact Nat.div_add_mod off L
      have hwl : w < r ^ L := by
        unfold blockLen at hoff
        by_contra hge
        have h1 : r ^ L * L ≤ w * L := Nat.mul_le_mul_right L (not_lt.mp hge)
        have h2 : r ^ L * L = L * r ^ L := mul_comm _ _
        omega
      refine ⟨(j, w), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hjl, Finset.mem_range.mpr hwl⟩, ?_⟩, ?_⟩
      · have hbn : base + (w * L + j) = n := by rw [hdecomp]; omega
        rwa [hbn]
      · rw [hdecomp]; omega
  have hinterior : ∀ j : ℕ, j < L - D →
      ((Finset.range (r ^ L)).filter (fun w => P (base + (w * L + j)))).card = r ^ (L - m) := by
    intro j hj
    let S : Finset ℕ := Finset.univ.image (fun u : Fin m => j + shifts u)
    have hSinj : Function.Injective (fun u : Fin m => j + shifts u) := fun u₁ u₂ h =>
      hinj (Nat.add_left_cancel h)
    have hScard : S.card = m := by
      rw [Finset.card_image_of_injective _ hSinj, Finset.card_fin]
    have hSlt : ∀ i ∈ S, i < L := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨u, _, rfl⟩
      have := hD u
      omega
    let val : ℕ → ℕ := fun i =>
      if h : ∃ u : Fin m, j + shifts u = i then pat (Classical.choose h) else 0
    have hval_at : ∀ u : Fin m, val (j + shifts u) = pat u := by
      intro u
      have hex : ∃ u' : Fin m, j + shifts u' = j + shifts u := ⟨u, rfl⟩
      have hdef : val (j + shifts u) = pat (Classical.choose hex) := dif_pos hex
      rw [hdef, hSinj (Classical.choose_spec hex)]
    have hval_lt : ∀ i ∈ S, val i < r := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨u, _, rfl⟩
      rw [hval_at u]
      exact hpat u
    have hfeq : (Finset.range (r ^ L)).filter (fun w => P (base + (w * L + j))) =
        (Finset.range (r ^ L)).filter (fun w => ∀ i ∈ S, (w / r ^ i) % r = val i) := by
      refine Finset.filter_congr fun w hw => ?_
      have hwl : w < r ^ L := Finset.mem_range.mp hw
      constructor
      · intro hP i hi
        rcases Finset.mem_image.mp hi with ⟨u, _, rfl⟩
        rw [hval_at u]
        have hu := hP u
        have hju : j + shifts u < L := by have := hD u; omega
        have hpos : base + (w * L + j) + shifts u =
            stageStart r L + (s * blockLen r L + (w * L + (j + shifts u))) := by
          dsimp only [base]; ring
        rw [hpos, normalWord_at hr hL1 hs hwl hju] at hu
        exact hu
      · intro hdig u
        have hju : j + shifts u < L := by have := hD u; omega
        have hpos : base + (w * L + j) + shifts u =
            stageStart r L + (s * blockLen r L + (w * L + (j + shifts u))) := by
          dsimp only [base]; ring
        rw [hpos, normalWord_at hr hL1 hs hwl hju, ← hval_at u]
        exact hdig (j + shifts u) (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
    rw [hfeq, card_digits_fixed hr L S hSlt val hval_lt, hScard]
  rw [hrewrite]
  have hsplit_range :
      ∑ j ∈ Finset.range L,
        ((Finset.range (r ^ L)).filter (fun w => P (base + (w * L + j)))).card =
      (∑ j ∈ Finset.range (L - D),
        ((Finset.range (r ^ L)).filter (fun w => P (base + (w * L + j)))).card) +
      (∑ j ∈ Finset.Ico (L - D) L,
        ((Finset.range (r ^ L)).filter (fun w => P (base + (w * L + j)))).card) := by
    have h1 := Finset.sum_Ico_consecutive
      (fun j => ((Finset.range (r ^ L)).filter (fun w => P (base + (w * L + j)))).card)
      (Nat.zero_le (L - D)) (by omega : L - D ≤ L)
    rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico] at h1
    exact h1.symm
  rw [hsplit_range]
  have hfirst :
      ∑ j ∈ Finset.range (L - D),
        ((Finset.range (r ^ L)).filter (fun w => P (base + (w * L + j)))).card =
      (L - D) * r ^ (L - m) := by
    have hcongr : ∑ j ∈ Finset.range (L - D),
        ((Finset.range (r ^ L)).filter (fun w => P (base + (w * L + j)))).card =
        ∑ _ ∈ Finset.range (L - D), r ^ (L - m) :=
      Finset.sum_congr rfl fun j hj => hinterior j (Finset.mem_range.mp hj)
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsecond :
      ∑ j ∈ Finset.Ico (L - D) L,
        ((Finset.range (r ^ L)).filter (fun w => P (base + (w * L + j)))).card ≤
      D * r ^ L := by
    have hle : ∑ j ∈ Finset.Ico (L - D) L,
        ((Finset.range (r ^ L)).filter (fun w => P (base + (w * L + j)))).card ≤
        ∑ _ ∈ Finset.Ico (L - D) L, r ^ L :=
      Finset.sum_le_sum fun j _ =>
        (Finset.card_filter_le _ _).trans (Finset.card_range (r ^ L)).le
    refine hle.trans ?_
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    exact Nat.mul_le_mul_right (r ^ L) (by omega)
  rw [hfirst]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left hsecond _⟩

private lemma cylHits_multi_block {r m D L : ℕ} (hr : 2 ≤ r)
    {shifts pat : Fin m → ℕ} (hinj : Function.Injective shifts)
    (hpat : ∀ u : Fin m, pat u < r) (hD : ∀ u : Fin m, shifts u ≤ D)
    (hDL : D < L) :
    ∀ q : ℕ, q ≤ stageReps r L →
      q * ((L - D) * r ^ (L - m)) ≤
          cylHits r m shifts pat (stageStart r L) (stageStart r L + q * blockLen r L) ∧
        cylHits r m shifts pat (stageStart r L) (stageStart r L + q * blockLen r L) ≤
          q * ((L - D) * r ^ (L - m) + D * r ^ L)
  | 0, _ => by
    simp only [zero_mul, add_zero, cylHits, Finset.Ico_self, Finset.filter_empty,
      Finset.card_empty, le_rfl, and_self]
  | q + 1, hq => by
    rcases cylHits_multi_block hr hinj hpat hD hDL q (by omega) with ⟨hlo, hhi⟩
    rcases cylHits_single_block hr hinj hpat hD hDL (by omega : q < stageReps r L) with ⟨bs1, bs2⟩
    have hsp := cylHits_split r m shifts pat
      (Nat.le_add_right (stageStart r L) (q * blockLen r L))
      (Nat.add_le_add_left (Nat.mul_le_mul_right (blockLen r L) (Nat.le_succ q)) (stageStart r L))
    rw [hsp]
    constructor
    · rw [add_mul, one_mul]; exact Nat.add_le_add hlo bs1
    · rw [add_mul, one_mul]; exact Nat.add_le_add hhi bs2

private lemma pow_two_ge_succ_mul {r : ℕ} (hr : 2 ≤ r) :
    ∀ k : ℕ, 3 ≤ k → (k - 1) * k ≤ r ^ (2 * k)
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, _ => by
    have h1 : 64 ≤ r ^ 6 := (show 64 ≤ 2 ^ 6 by norm_num).trans (Nat.pow_le_pow_left hr 6)
    exact (show (3 - 1) * 3 ≤ 64 by norm_num).trans h1
  | k + 4, _ => by
    have ih := pow_two_ge_succ_mul hr (k + 3) (by omega)
    have hstep : r ^ (2 * (k + 4)) = r ^ (2 * (k + 3)) * r ^ 2 := by
      rw [← pow_add]; exact congrArg (r ^ ·) (by omega)
    have hr2 : 4 ≤ r ^ 2 := by
      have : 2 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hr 2
      omega
    have h4 : (k + 3) * (k + 4) ≤ (k + 2) * (k + 3) * 4 := by
      have hlin : (k + 2) * (k + 3) * 4 - (k + 3) * (k + 4) ≥ 0 := Nat.zero_le _
      let _ := hlin
      have hle : k + 4 ≤ 4 * (k + 2) := by omega
      calc (k + 3) * (k + 4) ≤ (k + 3) * (4 * (k + 2)) := Nat.mul_le_mul_left _ hle
        _ = (k + 2) * (k + 3) * 4 := by ring
    rw [hstep]
    exact h4.trans (Nat.mul_le_mul ih hr2)

private lemma stageStart_pred_ratio {r L : ℕ} (hr : 2 ≤ r) (hL : 4 ≤ L) :
    stageStart r (L - 1) * (L - 1) ≤ stageLen r (L - 1) := by
  have hbound_term : ∀ i ∈ Finset.Ico 1 (L - 1),
      stageLen r i ≤ (L - 1) * r ^ ((L - 2) ^ 2 + (L - 2)) := by
    intro i hi
    rcases Finset.mem_Ico.mp hi with ⟨_, hi2⟩
    have hile : i ≤ L - 2 := by omega
    rw [stageLen_eq]
    refine Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) ?_)
    exact Nat.add_le_add (Nat.pow_le_pow_left hile 2) hile
  have hsum : stageStart r (L - 1) ≤ (L - 2) * ((L - 1) * r ^ ((L - 2) ^ 2 + (L - 2))) := by
    unfold stageStart
    refine (Finset.sum_le_sum hbound_term).trans ?_
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hexp : (L - 1) ^ 2 + (L - 1) = ((L - 2) ^ 2 + (L - 2)) + 2 * (L - 1) := by
    rcases Nat.exists_eq_add_of_le hL with ⟨u, rfl⟩
    have h1 : 4 + u - 1 = u + 3 := by omega
    have h2 : 4 + u - 2 = u + 2 := by omega
    rw [h1, h2]
    ring
  have hpow : (L - 2) * (L - 1) ≤ r ^ (2 * (L - 1)) := by
    have h1 := pow_two_ge_succ_mul hr (L - 1) (by omega)
    have h2 : L - 1 - 1 = L - 2 := by omega
    rwa [h2] at h1
  rw [stageLen_eq, hexp, pow_add]
  calc stageStart r (L - 1) * (L - 1)
      ≤ (L - 2) * ((L - 1) * r ^ ((L - 2) ^ 2 + (L - 2))) * (L - 1) :=
        Nat.mul_le_mul_right _ hsum
    _ = (L - 1) * (r ^ ((L - 2) ^ 2 + (L - 2)) * ((L - 2) * (L - 1))) := by ring
    _ ≤ (L - 1) * (r ^ ((L - 2) ^ 2 + (L - 2)) * r ^ (2 * (L - 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)

private lemma nat_le_pow_self {r : ℕ} (hr : 2 ≤ r) : ∀ n : ℕ, n ≤ r ^ n
  | 0 => by simp only [pow_zero, zero_le]
  | n + 1 => by
    have ih := nat_le_pow_self hr n
    rw [pow_succ]
    have h1 : 1 ≤ r ^ n := Nat.one_le_pow n r (by omega)
    have h2 : (n + 1) ≤ r ^ n * 2 := by omega
    exact h2.trans (Nat.mul_le_mul_left (r ^ n) hr)

private lemma blockLen_ratio {r L : ℕ} (hr : 2 ≤ r) (hL : 4 ≤ L) :
    blockLen r L * (L - 1) ≤ stageLen r (L - 1) := by
  rw [stageLen_eq]
  unfold blockLen
  have hexp : (L - 1) ^ 2 + (L - 1) = L + (L * (L - 2)) := by
    rcases Nat.exists_eq_add_of_le hL with ⟨u, rfl⟩
    have h1 : 4 + u - 1 = u + 3 := by omega
    have h2 : 4 + u - 2 = u + 2 := by omega
    rw [h1, h2]
    ring
  have hge : L ≤ L * (L - 2) := Nat.le_mul_of_pos_right L (by omega)
  have hpow : L ≤ r ^ (L * (L - 2)) :=
    (nat_le_pow_self hr L).trans (Nat.pow_le_pow_right (by omega) hge)
  rw [hexp, pow_add]
  calc L * r ^ L * (L - 1) = (L - 1) * (r ^ L * L) := by ring
    _ ≤ (L - 1) * (r ^ L * r ^ (L * (L - 2))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)

/-- Explicit quantitative shifted-cylinder discrepancy for `normalWord r`: for every base `r ≥ 2`,
nonempty injective shift tuple `shifts : Fin m → ℕ` bounded by `D`, pattern `pat : Fin m → ℕ` in
`{0, ..., r - 1}`, stage `L ≥ max (D + 2) 4`, and prefix length `N ∈ [stageStart r L,
stageStart r (L + 1))`, the empirical frequency on `[0, N)` is within `(D + 2) / (L - 1)` of
`r ^ (-m)`. -/
theorem normalWord_cylinder_discrepancy {r m D L N : ℕ} (hr : 2 ≤ r)
    {shifts pat : Fin m → ℕ} (hinj : Function.Injective shifts)
    (hpat : ∀ u : Fin m, pat u < r) (hD : ∀ u : Fin m, shifts u ≤ D)
    (hL : max (D + 2) 4 ≤ L) (hNlo : stageStart r L ≤ N) (hNhi : N < stageStart r (L + 1)) :
    |(((Finset.range N).filter
          (fun n => ∀ u : Fin m, normalWord r (n + shifts u) = pat u)).card : ℝ) / (N : ℝ) -
        ((r : ℝ) ^ m)⁻¹| ≤ ((D : ℝ) + 2) / ((L - 1 : ℕ) : ℝ) := by
  have hLD : D + 2 ≤ L := (le_max_left _ _).trans hL
  have hL4 : 4 ≤ L := (le_max_right _ _).trans hL
  have hm_le : m ≤ D + 1 := by
    have hsub : Finset.univ.image shifts ⊆ Finset.range (D + 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hD u))
    have hc := (Finset.card_le_card hsub).trans (Finset.card_range (D + 1)).le
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hc
  have hmL1 : m ≤ L - 1 := by omega
  have hmL : m ≤ L := by omega
  have hblp : 0 < blockLen r L := blockLen_pos (by omega) (by omega)
  let q : ℕ := (N - stageStart r L) / blockLen r L
  have hqle : q ≤ stageReps r L := by
    rw [stageStart_succ r (by omega : 1 ≤ L)] at hNhi
    have hlt : N - stageStart r L < stageReps r L * blockLen r L := by
      unfold stageLen at hNhi; omega
    exact le_of_lt ((Nat.div_lt_iff_lt_mul hblp).mpr hlt)
  let Tprev : ℕ := stageStart r (L - 1)
  let TL : ℕ := stageStart r L
  let Tq : ℕ := stageStart r L + q * blockLen r L
  have hTL_eq : TL = Tprev + stageLen r (L - 1) := by
    dsimp only [TL, Tprev]
    have h1 := stageStart_succ r (by omega : 1 ≤ L - 1)
    have h2 : L - 1 + 1 = L := by omega
    rwa [h2] at h1
  have h0Tprev : 0 ≤ Tprev := Nat.zero_le _
  have hTprevTL : Tprev ≤ TL := by omega
  have hTLTq : TL ≤ Tq := Nat.le_add_right _ _
  have hTqN : Tq ≤ N := by
    dsimp only [Tq, q]
    have h1 : (N - stageStart r L) / blockLen r L * blockLen r L ≤ N - stageStart r L :=
      Nat.div_mul_le_self _ _
    omega
  have hrem : N - Tq ≤ blockLen r L := by
    dsimp only [Tq, q]
    have h1 := Nat.div_add_mod (N - stageStart r L) (blockLen r L)
    have h2 := Nat.mod_lt (N - stageStart r L) hblp
    have h3 : (N - stageStart r L) / blockLen r L * blockLen r L =
        blockLen r L * ((N - stageStart r L) / blockLen r L) := mul_comm _ _
    omega
  have htot :
      ((Finset.range N).filter
        (fun n => ∀ u : Fin m, normalWord r (n + shifts u) = pat u)).card =
      cylHits r m shifts pat 0 Tprev + cylHits r m shifts pat Tprev TL +
        cylHits r m shifts pat TL Tq + cylHits r m shifts pat Tq N := by
    have hr0 : ((Finset.range N).filter
        (fun n => ∀ u : Fin m, normalWord r (n + shifts u) = pat u)).card =
        cylHits r m shifts pat 0 N := by
      unfold cylHits; rw [← Finset.range_eq_Ico]
    rw [hr0, cylHits_split r m shifts pat h0Tprev (hTprevTL.trans (hTLTq.trans hTqN)),
      cylHits_split r m shifts pat hTprevTL (hTLTq.trans hTqN),
      cylHits_split r m shifts pat hTLTq hTqN]
    ring
  have hb_prev := cylHits_multi_block hr hinj hpat hD (by omega : D < L - 1)
    (stageReps r (L - 1)) le_rfl
  have hTL_end : stageStart r (L - 1) + stageReps r (L - 1) * blockLen r (L - 1) = TL := by
    rw [hTL_eq]; rfl
  rw [hTL_end] at hb_prev
  have hb_cur := cylHits_multi_block hr hinj hpat hD (by omega : D < L) q hqle
  have hc0 : cylHits r m shifts pat 0 Tprev ≤ Tprev := by
    simpa only [Nat.sub_zero] using cylHits_le_len r m shifts pat 0 Tprev
  have hc3 : cylHits r m shifts pat Tq N ≤ blockLen r L :=
    (cylHits_le_len r m shifts pat Tq N).trans hrem
  have hN_ge_S : stageLen r (L - 1) ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have hsp : 0 < stageLen r (L - 1) := stageLen_pos (by omega) (by omega)
    exact Nat.cast_pos.mpr (lt_of_lt_of_le hsp hN_ge_S)
  have hL1pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let p : ℝ := ((r : ℝ) ^ m)⁻¹
  have hp_nonneg : 0 ≤ p := inv_nonneg.mpr (pow_nonneg (le_of_lt hrpos) m)
  have hp_le_one : p ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r))
  have hpow_id : ∀ K : ℕ, m ≤ K → ((r : ℝ) ^ (K - m)) = (r : ℝ) ^ K * p := by
    intro K hK
    dsimp only [p]
    have h1 : (r : ℝ) ^ K = (r : ℝ) ^ (K - m) * (r : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hK]
    rw [h1, mul_assoc, mul_inv_cancel₀ (pow_ne_zero m (ne_of_gt hrpos)), mul_one]
  -- Cast bounds on stage `L - 1` (`S1`) and the `q` full blocks of stage `L` (`S2`).
  let S1 : ℝ := (stageLen r (L - 1) : ℝ)
  let S2 : ℝ := ((q * blockLen r L : ℕ) : ℝ)
  have hS1_eq : ((stageReps r (L - 1) : ℕ) : ℝ) * (((L - 1 : ℕ) : ℝ) * (r : ℝ) ^ (L - 1)) = S1 := by
    dsimp only [S1, stageLen, blockLen]
    push_cast
    ring
  have hS2_eq : (q : ℝ) * ((L : ℝ) * (r : ℝ) ^ L) = S2 := by
    dsimp only [S2, blockLen]
    push_cast
    ring
  have hS1_nonneg : 0 ≤ S1 := Nat.cast_nonneg _
  have hS2_nonneg : 0 ≤ S2 := Nat.cast_nonneg _
  have hS12_le_N : S1 + S2 ≤ (N : ℝ) := by
    dsimp only [S1, S2]
    have hnat : stageLen r (L - 1) + q * blockLen r L ≤ N := by omega
    exact_mod_cast hnat
  have hN_decomp : (N : ℝ) = (Tprev : ℝ) + S1 + S2 + ((N - Tq : ℕ) : ℝ) := by
    dsimp only [S1, S2]
    have hnat : N = Tprev + stageLen r (L - 1) + q * blockLen r L + (N - Tq) := by omega
    have hcast : (N : ℝ) = ((Tprev + stageLen r (L - 1) + q * blockLen r L + (N - Tq) : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    rw [hcast, Nat.cast_add, Nat.cast_add, Nat.cast_add]
  have hDL1_cast : ((L - 1 - D : ℕ) : ℝ) = ((L - 1 : ℕ) : ℝ) - (D : ℝ) := by
    rw [Nat.cast_sub (by omega : D ≤ L - 1)]
  have hDL_cast : ((L - D : ℕ) : ℝ) = (L : ℝ) - (D : ℝ) := by
    rw [Nat.cast_sub (by omega : D ≤ L)]
  have hD_over : (D : ℝ) / (L : ℝ) ≤ (D : ℝ) / ((L - 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg D) hL1pos
      (Nat.cast_le.mpr (by omega : L - 1 ≤ L))
  have hc1_hi : (cylHits r m shifts pat Tprev TL : ℝ) ≤
      (p + (D : ℝ) / ((L - 1 : ℕ) : ℝ)) * S1 := by
    have hcast : (cylHits r m shifts pat Tprev TL : ℝ) ≤
        (stageReps r (L - 1) : ℝ) *
          (((L - 1 - D : ℕ) : ℝ) * (r : ℝ) ^ (L - 1 - m) + (D : ℝ) * (r : ℝ) ^ (L - 1)) := by
      exact_mod_cast hb_prev.2
    rw [hpow_id (L - 1) hmL1, hDL1_cast] at hcast
    have hdrop : (stageReps r (L - 1) : ℝ) *
        ((((L - 1 : ℕ) : ℝ) - (D : ℝ)) * ((r : ℝ) ^ (L - 1) * p) +
          (D : ℝ) * (r : ℝ) ^ (L - 1)) ≤
        (p + (D : ℝ) / ((L - 1 : ℕ) : ℝ)) * S1 := by
      rw [← hS1_eq]
      have hcancel : (D : ℝ) / ((L - 1 : ℕ) : ℝ) * ((L - 1 : ℕ) : ℝ) = (D : ℝ) :=
        div_mul_cancel₀ (D : ℝ) (ne_of_gt hL1pos)
      have hdiff : (p + (D : ℝ) / ((L - 1 : ℕ) : ℝ)) *
          ((stageReps r (L - 1) : ℝ) * (((L - 1 : ℕ) : ℝ) * (r : ℝ) ^ (L - 1))) -
          (stageReps r (L - 1) : ℝ) *
            ((((L - 1 : ℕ) : ℝ) - (D : ℝ)) * ((r : ℝ) ^ (L - 1) * p) +
              (D : ℝ) * (r : ℝ) ^ (L - 1)) =
          (stageReps r (L - 1) : ℝ) * ((D : ℝ) * (r : ℝ) ^ (L - 1) * p) := by
        calc (p + (D : ℝ) / ((L - 1 : ℕ) : ℝ)) *
              ((stageReps r (L - 1) : ℝ) * (((L - 1 : ℕ) : ℝ) * (r : ℝ) ^ (L - 1))) -
              (stageReps r (L - 1) : ℝ) *
                ((((L - 1 : ℕ) : ℝ) - (D : ℝ)) * ((r : ℝ) ^ (L - 1) * p) +
                  (D : ℝ) * (r : ℝ) ^ (L - 1))
            = (stageReps r (L - 1) : ℝ) * (r : ℝ) ^ (L - 1) *
                ((D : ℝ) / ((L - 1 : ℕ) : ℝ) * ((L - 1 : ℕ) : ℝ) - (D : ℝ) + (D : ℝ) * p) := by
              ring
          _ = (stageReps r (L - 1) : ℝ) * ((D : ℝ) * (r : ℝ) ^ (L - 1) * p) := by
              rw [hcancel]; ring
      have hnn : 0 ≤ (stageReps r (L - 1) : ℝ) * ((D : ℝ) * (r : ℝ) ^ (L - 1) * p) :=
        mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg D) (pow_nonneg (le_of_lt hrpos) _)) hp_nonneg)
      linarith
    exact hcast.trans hdrop
  have hc1_lo : (p - (D : ℝ) / ((L - 1 : ℕ) : ℝ)) * S1 ≤
      (cylHits r m shifts pat Tprev TL : ℝ) := by
    have hcast : (stageReps r (L - 1) : ℝ) *
        (((L - 1 - D : ℕ) : ℝ) * (r : ℝ) ^ (L - 1 - m)) ≤
        (cylHits r m shifts pat Tprev TL : ℝ) := by
      exact_mod_cast hb_prev.1
    rw [hpow_id (L - 1) hmL1, hDL1_cast] at hcast
    have hlow : (p - (D : ℝ) / ((L - 1 : ℕ) : ℝ)) * S1 ≤
        (stageReps r (L - 1) : ℝ) *
          ((((L - 1 : ℕ) : ℝ) - (D : ℝ)) * ((r : ℝ) ^ (L - 1) * p)) := by
      rw [← hS1_eq]
      have hcancel : (D : ℝ) / ((L - 1 : ℕ) : ℝ) * ((L - 1 : ℕ) : ℝ) = (D : ℝ) :=
        div_mul_cancel₀ (D : ℝ) (ne_of_gt hL1pos)
      have hdiff : (stageReps r (L - 1) : ℝ) *
          ((((L - 1 : ℕ) : ℝ) - (D : ℝ)) * ((r : ℝ) ^ (L - 1) * p)) -
          (p - (D : ℝ) / ((L - 1 : ℕ) : ℝ)) *
            ((stageReps r (L - 1) : ℝ) * (((L - 1 : ℕ) : ℝ) * (r : ℝ) ^ (L - 1))) =
          (stageReps r (L - 1) : ℝ) * (r : ℝ) ^ (L - 1) * ((D : ℝ) * (1 - p)) := by
        calc (stageReps r (L - 1) : ℝ) *
              ((((L - 1 : ℕ) : ℝ) - (D : ℝ)) * ((r : ℝ) ^ (L - 1) * p)) -
              (p - (D : ℝ) / ((L - 1 : ℕ) : ℝ)) *
                ((stageReps r (L - 1) : ℝ) * (((L - 1 : ℕ) : ℝ) * (r : ℝ) ^ (L - 1)))
            = (stageReps r (L - 1) : ℝ) * (r : ℝ) ^ (L - 1) *
                ((D : ℝ) / ((L - 1 : ℕ) : ℝ) * ((L - 1 : ℕ) : ℝ) - (D : ℝ) * p) := by ring
          _ = (stageReps r (L - 1) : ℝ) * (r : ℝ) ^ (L - 1) * ((D : ℝ) * (1 - p)) := by
              rw [hcancel]; ring
      have hnn : 0 ≤ (stageReps r (L - 1) : ℝ) * (r : ℝ) ^ (L - 1) * ((D : ℝ) * (1 - p)) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hrpos) _))
          (mul_nonneg (Nat.cast_nonneg D) (sub_nonneg.mpr hp_le_one))
      linarith
    exact hlow.trans hcast
  have hc2_hi : (cylHits r m shifts pat TL Tq : ℝ) ≤
      (p + (D : ℝ) / ((L - 1 : ℕ) : ℝ)) * S2 := by
    have hcast : (cylHits r m shifts pat TL Tq : ℝ) ≤
        (q : ℝ) * (((L - D : ℕ) : ℝ) * (r : ℝ) ^ (L - m) + (D : ℝ) * (r : ℝ) ^ L) := by
      exact_mod_cast hb_cur.2
    rw [hpow_id L hmL, hDL_cast] at hcast
    have hstep1 : (q : ℝ) * (((L : ℝ) - (D : ℝ)) * ((r : ℝ) ^ L * p) + (D : ℝ) * (r : ℝ) ^ L) ≤
        (p + (D : ℝ) / (L : ℝ)) * S2 := by
      rw [← hS2_eq]
      have hcancel : (D : ℝ) / (L : ℝ) * (L : ℝ) = (D : ℝ) :=
        div_mul_cancel₀ (D : ℝ) (ne_of_gt hLpos)
      have hdiff : (p + (D : ℝ) / (L : ℝ)) * ((q : ℝ) * ((L : ℝ) * (r : ℝ) ^ L)) -
          (q : ℝ) * (((L : ℝ) - (D : ℝ)) * ((r : ℝ) ^ L * p) + (D : ℝ) * (r : ℝ) ^ L) =
          (q : ℝ) * ((D : ℝ) * (r : ℝ) ^ L * p) := by
        calc (p + (D : ℝ) / (L : ℝ)) * ((q : ℝ) * ((L : ℝ) * (r : ℝ) ^ L)) -
              (q : ℝ) * (((L : ℝ) - (D : ℝ)) * ((r : ℝ) ^ L * p) + (D : ℝ) * (r : ℝ) ^ L)
            = (q : ℝ) * (r : ℝ) ^ L *
                ((D : ℝ) / (L : ℝ) * (L : ℝ) - (D : ℝ) + (D : ℝ) * p) := by ring
          _ = (q : ℝ) * ((D : ℝ) * (r : ℝ) ^ L * p) := by rw [hcancel]; ring
      have hnn : 0 ≤ (q : ℝ) * ((D : ℝ) * (r : ℝ) ^ L * p) :=
        mul_nonneg (Nat.cast_nonneg q)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg D) (pow_nonneg (le_of_lt hrpos) L)) hp_nonneg)
      linarith
    have hstep2 : (p + (D : ℝ) / (L : ℝ)) * S2 ≤ (p + (D : ℝ) / ((L - 1 : ℕ) : ℝ)) * S2 :=
      mul_le_mul_of_nonneg_right (add_le_add_right hD_over p) hS2_nonneg
    exact hcast.trans (hstep1.trans hstep2)
  have hc2_lo : (p - (D : ℝ) / ((L - 1 : ℕ) : ℝ)) * S2 ≤
      (cylHits r m shifts pat TL Tq : ℝ) := by
    have hcast : (q : ℝ) * (((L - D : ℕ) : ℝ) * (r : ℝ) ^ (L - m)) ≤
        (cylHits r m shifts pat TL Tq : ℝ) := by
      exact_mod_cast hb_cur.1
    rw [hpow_id L hmL, hDL_cast] at hcast
    have hstep1 : (p - (D : ℝ) / (L : ℝ)) * S2 ≤
        (q : ℝ) * (((L : ℝ) - (D : ℝ)) * ((r : ℝ) ^ L * p)) := by
      rw [← hS2_eq]
      have hcancel : (D : ℝ) / (L : ℝ) * (L : ℝ) = (D : ℝ) :=
        div_mul_cancel₀ (D : ℝ) (ne_of_gt hLpos)
      have hdiff : (q : ℝ) * (((L : ℝ) - (D : ℝ)) * ((r : ℝ) ^ L * p)) -
          (p - (D : ℝ) / (L : ℝ)) * ((q : ℝ) * ((L : ℝ) * (r : ℝ) ^ L)) =
          (q : ℝ) * (r : ℝ) ^ L * ((D : ℝ) * (1 - p)) := by
        calc (q : ℝ) * (((L : ℝ) - (D : ℝ)) * ((r : ℝ) ^ L * p)) -
              (p - (D : ℝ) / (L : ℝ)) * ((q : ℝ) * ((L : ℝ) * (r : ℝ) ^ L))
            = (q : ℝ) * (r : ℝ) ^ L * ((D : ℝ) / (L : ℝ) * (L : ℝ) - (D : ℝ) * p) := by ring
          _ = (q : ℝ) * (r : ℝ) ^ L * ((D : ℝ) * (1 - p)) := by rw [hcancel]; ring
      have hnn : 0 ≤ (q : ℝ) * (r : ℝ) ^ L * ((D : ℝ) * (1 - p)) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg q) (pow_nonneg (le_of_lt hrpos) L))
          (mul_nonneg (Nat.cast_nonneg D) (sub_nonneg.mpr hp_le_one))
      linarith
    have hstep0 : (p - (D : ℝ) / ((L - 1 : ℕ) : ℝ)) * S2 ≤ (p - (D : ℝ) / (L : ℝ)) * S2 :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left hD_over p) hS2_nonneg
    exact (hstep0.trans hstep1).trans hcast
  have hTprev_err : (Tprev : ℝ) ≤ (N : ℝ) / ((L - 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hL1pos]
    have hnat : Tprev * (L - 1) ≤ N := (stageStart_pred_ratio hr hL4).trans hN_ge_S
    exact_mod_cast hnat
  have hbl_err : (blockLen r L : ℝ) ≤ (N : ℝ) / ((L - 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hL1pos]
    have hnat : blockLen r L * (L - 1) ≤ N := (blockLen_ratio hr hL4).trans hN_ge_S
    exact_mod_cast hnat
  have hc0R : (cylHits r m shifts pat 0 Tprev : ℝ) ≤ (Tprev : ℝ) := Nat.cast_le.mpr hc0
  have hc3R : (cylHits r m shifts pat Tq N : ℝ) ≤ (blockLen r L : ℝ) := Nat.cast_le.mpr hc3
  have hc0_nn : (0 : ℝ) ≤ (cylHits r m shifts pat 0 Tprev : ℝ) := Nat.cast_nonneg _
  have hc3_nn : (0 : ℝ) ≤ (cylHits r m shifts pat Tq N : ℝ) := Nat.cast_nonneg _
  have hremR : ((N - Tq : ℕ) : ℝ) ≤ (blockLen r L : ℝ) := Nat.cast_le.mpr hrem
  let Htot : ℝ := (((Finset.range N).filter
    (fun n => ∀ u : Fin m, normalWord r (n + shifts u) = pat u)).card : ℝ)
  have hHtot_eq : Htot = (cylHits r m shifts pat 0 Tprev : ℝ) +
      (cylHits r m shifts pat Tprev TL : ℝ) + (cylHits r m shifts pat TL Tq : ℝ) +
      (cylHits r m shifts pat Tq N : ℝ) := by
    dsimp only [Htot]
    rw [htot]
    push_cast
    ring
  have hDterm_le : (D : ℝ) / ((L - 1 : ℕ) : ℝ) * (S1 + S2) ≤
      (D : ℝ) / ((L - 1 : ℕ) : ℝ) * (N : ℝ) :=
    mul_le_mul_of_nonneg_left hS12_le_N (div_nonneg (Nat.cast_nonneg D) (le_of_lt hL1pos))
  have hpS_le : p * (S1 + S2) ≤ p * (N : ℝ) := mul_le_mul_of_nonneg_left hS12_le_N hp_nonneg
  have hupper : Htot - p * (N : ℝ) ≤ (((D : ℝ) + 2) / ((L - 1 : ℕ) : ℝ)) * (N : ℝ) := by
    have h1 : Htot ≤ (Tprev : ℝ) + (p + (D : ℝ) / ((L - 1 : ℕ) : ℝ)) * (S1 + S2) +
        (blockLen r L : ℝ) := by linarith
    have h2 : (((D : ℝ) + 2) / ((L - 1 : ℕ) : ℝ)) * (N : ℝ) =
        (D : ℝ) / ((L - 1 : ℕ) : ℝ) * (N : ℝ) + (N : ℝ) / ((L - 1 : ℕ) : ℝ) +
          (N : ℝ) / ((L - 1 : ℕ) : ℝ) := by ring
    linarith
  have hlower : p * (N : ℝ) - Htot ≤ (((D : ℝ) + 2) / ((L - 1 : ℕ) : ℝ)) * (N : ℝ) := by
    have h1 : (p - (D : ℝ) / ((L - 1 : ℕ) : ℝ)) * (S1 + S2) ≤ Htot := by linarith
    have hpdiff : p * ((N : ℝ) - (S1 + S2)) ≤ (Tprev : ℝ) + (blockLen r L : ℝ) := by
      have hsub : (N : ℝ) - (S1 + S2) = (Tprev : ℝ) + ((N - Tq : ℕ) : ℝ) := by linarith
      have hnn : 0 ≤ (N : ℝ) - (S1 + S2) := sub_nonneg.mpr hS12_le_N
      have hmul : p * ((N : ℝ) - (S1 + S2)) ≤ 1 * ((N : ℝ) - (S1 + S2)) :=
        mul_le_mul_of_nonneg_right hp_le_one hnn
      linarith
    have h2 : (((D : ℝ) + 2) / ((L - 1 : ℕ) : ℝ)) * (N : ℝ) =
        (D : ℝ) / ((L - 1 : ℕ) : ℝ) * (N : ℝ) + (N : ℝ) / ((L - 1 : ℕ) : ℝ) +
          (N : ℝ) / ((L - 1 : ℕ) : ℝ) := by ring
    linarith
  change |Htot / (N : ℝ) - p| ≤ ((D : ℝ) + 2) / ((L - 1 : ℕ) : ℝ)
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    have hdiv : p - Htot / (N : ℝ) ≤ ((D : ℝ) + 2) / ((L - 1 : ℕ) : ℝ) := by
      rw [show p - Htot / (N : ℝ) = (p * (N : ℝ) - Htot) / (N : ℝ) by
        field_simp [ne_of_gt hNpos]]
      rw [div_le_iff₀ hNpos]
      exact hlower
    linarith
  · rw [show Htot / (N : ℝ) - p = (Htot - p * (N : ℝ)) / (N : ℝ) by
      field_simp [ne_of_gt hNpos]]
    rw [div_le_iff₀ hNpos]
    exact hupper

/-- Full shifted-cylinder Borel normality of `normalWord r` on the positive integers: for every
`r ≥ 2`, `m : ℕ`, injective shifts `shifts : Fin m → ℕ`, and digits `pat : Fin m → ℕ` in
`{0, ..., r - 1}`, the set `{n ≥ 1 : ∀ u, normalWord r (n + shifts u) = pat u}` has exact natural
density `r ^ (-m)`. -/
theorem normalWord_cylinder_density {r m : ℕ} (hr : 2 ≤ r) {shifts pat : Fin m → ℕ}
    (hinj : Function.Injective shifts) (hpat : ∀ u : Fin m, pat u < r) :
    HasNaturalDensity
      {n : ℕ | 1 ≤ n ∧ ∀ u : Fin m, normalWord r (n + shifts u) = pat u}
      (((r : ℝ) ^ m)⁻¹) := by
  let D : ℕ := Finset.univ.sup shifts
  have hD : ∀ u : Fin m, shifts u ≤ D := fun u => Finset.le_sup (Finset.mem_univ u)
  let E : Set ℕ := {n : ℕ | 1 ≤ n ∧ ∀ u : Fin m, normalWord r (n + shifts u) = pat u}
  rw [HasNaturalDensity, Metric.tendsto_atTop]
  intro ε hε
  rcases exists_nat_gt ((2 * ((D : ℝ) + 2)) / ε) with ⟨K₁, hK₁⟩
  rcases exists_nat_gt (2 / ε) with ⟨K₂, hK₂⟩
  let L₀ : ℕ := max (max (D + 2) 4) (K₁ + 2)
  let N₀ : ℕ := max (stageStart r L₀) (K₂ + 1)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN_stage : stageStart r L₀ ≤ N := (le_max_left _ _).trans hN
  have hN_K2 : K₂ + 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let L : ℕ := stageOf r N
  rcases stageOf_spec hr N with ⟨_, hLlo, hLhi⟩
  have hL_ge : L₀ ≤ L := by
    by_contra hlt
    have hle : stageStart r (L + 1) ≤ stageStart r L₀ := stageStart_mono r (by omega : L + 1 ≤ L₀)
    have : N < stageStart r (L + 1) := hLhi
    omega
  have hL_max : max (D + 2) 4 ≤ L := (le_max_left _ _).trans hL_ge
  have hL_K1 : K₁ + 2 ≤ L := (le_max_right _ _).trans hL_ge
  have hdisc := normalWord_cylinder_discrepancy hr hinj hpat hD hL_max hLlo hLhi
  -- Compare `prefixCount E N` (on `[1, N]`) with the filter count on `Finset.range N` (`[0, N)`)
  let cr : ℕ := ((Finset.range N).filter
    (fun n => ∀ u : Fin m, normalWord r (n + shifts u) = pat u)).card
  have hcmp : |(prefixCount E N : ℝ) - (cr : ℝ)| ≤ 1 := by
    let P : ℕ → Prop := fun n => ∀ u : Fin m, normalWord r (n + shifts u) = pat u
    have hE_eq : prefixCount E N = ((Finset.Icc 1 N).filter P).card := by
      rw [← finCount_eq_prefixCount]
      unfold finCount
      congr 1
      ext n
      simp only [mem_finFilter, Finset.mem_filter, Finset.mem_Icc, E, P, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩
    let mid : ℕ := ((Finset.Ico 1 N).filter P).card
    have h1 : mid ≤ ((Finset.Icc 1 N).filter P).card ∧
        ((Finset.Icc 1 N).filter P).card ≤ mid + 1 := by
      have hun : Finset.Ico 1 N ∪ {N} = Finset.Icc 1 N := by
        ext x
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton, Finset.mem_Icc]
        omega
      have hdisj : Disjoint (Finset.Ico 1 N) ({N} : Finset ℕ) := by
        simp only [Finset.disjoint_singleton_right, Finset.mem_Ico]; omega
      rw [← hun, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      have hsc : (({N} : Finset ℕ).filter P).card ≤ 1 :=
        (Finset.card_filter_le _ _).trans (Finset.card_singleton N).le
      exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left hsc _⟩
    have h2 : mid ≤ cr ∧ cr ≤ mid + 1 := by
      have hun : ({0} : Finset ℕ) ∪ Finset.Ico 1 N = Finset.range N := by
        ext x
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico, Finset.mem_range]
        omega
      have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 N) := by
        simp only [Finset.disjoint_singleton_left, Finset.mem_Ico]; omega
      have hcr : cr = (({0} : Finset ℕ).filter P).card + mid := by
        dsimp only [cr, mid]
        rw [← hun, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      have hsc : (({0} : Finset ℕ).filter P).card ≤ 1 :=
        (Finset.card_filter_le _ _).trans (Finset.card_singleton 0).le
      omega
    rw [hE_eq, abs_le]
    have hlo : (cr : ℝ) - 1 ≤ (((Finset.Icc 1 N).filter P).card : ℝ) := by
      have hnat : cr ≤ ((Finset.Icc 1 N).filter P).card + 1 := by omega
      have hcast : (cr : ℝ) ≤ (((Finset.Icc 1 N).filter P).card : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    have hhi : (((Finset.Icc 1 N).filter P).card : ℝ) ≤ (cr : ℝ) + 1 := by
      have hnat : ((Finset.Icc 1 N).filter P).card ≤ cr + 1 := by omega
      exact_mod_cast hnat
    exact ⟨by linarith, by linarith⟩
  have hshift_err : |(prefixCount E N : ℝ) / (N : ℝ) - (cr : ℝ) / (N : ℝ)| < ε / 2 := by
    rw [← sub_div, abs_div, abs_of_pos hNpos]
    have h1 : |(prefixCount E N : ℝ) - (cr : ℝ)| / (N : ℝ) ≤ 1 / (N : ℝ) :=
      div_le_div_of_nonneg_right hcmp (le_of_lt hNpos)
    have h2 : 1 / (N : ℝ) < ε / 2 := by
      rw [div_lt_div_iff₀ hNpos zero_lt_two]
      have hK2' : 2 < (K₂ : ℝ) * ε := (div_lt_iff₀ hε).mp hK₂
      have hNK : (K₂ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
      have hmul : (K₂ : ℝ) * ε ≤ (N : ℝ) * ε := mul_le_mul_of_nonneg_right hNK (le_of_lt hε)
      linarith
    exact lt_of_le_of_lt h1 h2
  have hdisc_lt : ((D : ℝ) + 2) / ((L - 1 : ℕ) : ℝ) < ε / 2 := by
    have hL1p : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_div_iff₀ hL1p zero_lt_two]
    have hK1' : 2 * ((D : ℝ) + 2) < (K₁ : ℝ) * ε := (div_lt_iff₀ hε).mp hK₁
    have hKL : (K₁ : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hmul : (K₁ : ℝ) * ε ≤ ((L - 1 : ℕ) : ℝ) * ε :=
      mul_le_mul_of_nonneg_right hKL (le_of_lt hε)
    linarith
  rw [Real.dist_eq]
  have htri : |(prefixCount E N : ℝ) / (N : ℝ) - ((r : ℝ) ^ m)⁻¹| ≤
      |(prefixCount E N : ℝ) / (N : ℝ) - (cr : ℝ) / (N : ℝ)| +
        |(cr : ℝ) / (N : ℝ) - ((r : ℝ) ^ m)⁻¹| := by
    have heq : (prefixCount E N : ℝ) / (N : ℝ) - ((r : ℝ) ^ m)⁻¹ =
        ((prefixCount E N : ℝ) / (N : ℝ) - (cr : ℝ) / (N : ℝ)) +
          ((cr : ℝ) / (N : ℝ) - ((r : ℝ) ^ m)⁻¹) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith

/-- Every color class `{n ≥ 1 : normalWord r n = a}` (`a < r`, `r ≥ 2`) has exact natural density
(and hence lower natural density) equal to `1 / r`, contrasting the lower-density-`0` word
construction in Remark 3.1 of Hernandez and Hetzel. -/
theorem normalWord_color_density {r a : ℕ} (hr : 2 ≤ r) (ha : a < r) :
    HasNaturalDensity {n : ℕ | 1 ≤ n ∧ normalWord r n = a} ((r : ℝ)⁻¹) ∧
      lowerNaturalDensity {n : ℕ | 1 ≤ n ∧ normalWord r n = a} = (r : ℝ)⁻¹ := by
  have hinj : Function.Injective (fun _ : Fin 1 => (0 : ℕ)) := fun u₁ u₂ _ =>
    Subsingleton.elim u₁ u₂
  have hd := normalWord_cylinder_density hr hinj (fun _ : Fin 1 => ha)
  have hset : {n : ℕ | 1 ≤ n ∧ ∀ u : Fin 1, normalWord r (n + 0) = a} =
      {n : ℕ | 1 ≤ n ∧ normalWord r n = a} := by
    ext n
    simp only [add_zero, Set.mem_ofPred_eq, Fin.forall_fin_one]
  rw [hset, pow_one] at hd
  exact ⟨hd, hasNaturalDensity_imp_lower hd⟩

private lemma exists_fin_embed_of_infinite {C : Set ℕ} (hC : C.Infinite) (m : ℕ) :
    ∃ shifts : Fin m → ℕ, Function.Injective shifts ∧ ∀ u : Fin m, shifts u ∈ C := by
  rcases hC.exists_subset_card_eq m with ⟨F, hFC, hFcard⟩
  let e : Fin m ≃ F := (finCongr hFcard.symm).trans F.equivFin.symm
  refine ⟨fun u => (e u).1, fun u₁ u₂ h => e.injective (Subtype.ext h),
    fun u => hFC (e u).2⟩

private lemma normalWord_monochromatic_pair_zero_density {r a : ℕ} (hr : 2 ≤ r) (ha : a < r)
    {B C : Set ℕ} (hBpos : IsPosIntSet B) (hCinf : C.Infinite)
    (hmono : ∀ b ∈ B, ∀ d ∈ C, normalWord r (b + d) = a) :
    upperNaturalDensity B = 0 ∧ HasNaturalDensity B 0 := by
  have hle_pow : ∀ m : ℕ, upperNaturalDensity B ≤ ((r : ℝ) ^ m)⁻¹ := by
    intro m
    rcases exists_fin_embed_of_infinite hCinf m with ⟨shifts, hinj, hshC⟩
    let E : Set ℕ := {n : ℕ | 1 ≤ n ∧ ∀ u : Fin m, normalWord r (n + shifts u) = a}
    have hsub : B ⊆ E := fun b hb => ⟨hBpos b hb, fun u => hmono b hb (shifts u) (hshC u)⟩
    have hdE : HasNaturalDensity E (((r : ℝ) ^ m)⁻¹) :=
      normalWord_cylinder_density hr hinj (fun _ => ha)
    have hupE : upperNaturalDensity E = ((r : ℝ) ^ m)⁻¹ := hasNaturalDensity_imp_upper hdE
    rw [← hupE]
    exact Filter.limsup_le_limsup
      (Filter.Eventually.of_forall fun N =>
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (prefixCount_mono hsub N)) (Nat.cast_nonneg N))
      (densityRatio_isCobounded_le B) (densityRatio_isBounded_le E)
  have hup0 : upperNaturalDensity B = 0 := by
    refine le_antisymm ?_ (upperNaturalDensity_nonneg B)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    rcases exists_nat_gt (1 / ε) with ⟨m, hm⟩
    have hpow : (m : ℝ) ≤ (r : ℝ) ^ m := by exact_mod_cast nat_le_pow_self hr m
    have hmpos : (0 : ℝ) < (m : ℝ) := lt_trans (one_div_pos.mpr hε) hm
    have hinv : ((r : ℝ) ^ m)⁻¹ ≤ ε := by
      have h1 : ((r : ℝ) ^ m)⁻¹ ≤ (m : ℝ)⁻¹ := inv_anti₀ hmpos hpow
      have h2 : (m : ℝ)⁻¹ ≤ ε := by
        rw [← one_div, div_le_iff₀ hmpos, mul_comm]
        exact le_of_lt ((div_lt_iff₀ hε).mp hm)
      exact h1.trans h2
    exact (hle_pow m).trans hinv
  exact ⟨hup0, hasNaturalDensity_zero_of_upper_eq_zero hup0⟩

/-- Universal zero-density summand theorem for `normalWord r`: for every `r ≥ 2`, `k ≥ 2`, color
`a < r`, and `k`-tuple of infinite subsets `B_0, ..., B_{k-1}` of `{1, 2, ...}` whose `k`-fold
sumset is monochromatic of color `a` under `normalWord r`, every summand `B_j` has exact natural
density `0` (and upper natural density `0`). -/
theorem normalWord_monochromatic_kfold_zero_density {r k a : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (ha : a < r) {B : Fin k → Set ℕ} (hBpos : ∀ j : Fin k, IsPosIntSet (B j))
    (hBinf : ∀ j : Fin k, (B j).Infinite)
    (hmono : ∀ f : Fin k → ℕ, (∀ j : Fin k, f j ∈ B j) → normalWord r (∑ j : Fin k, f j) = a) :
    ∀ j : Fin k, upperNaturalDensity (B j) = 0 ∧ HasNaturalDensity (B j) 0 := by
  intro j₀
  obtain ⟨j₁, hj₁ne⟩ : ∃ j₁ : Fin k, j₁ ≠ j₀ := by
    by_cases h0 : j₀.1 = 0
    · refine ⟨⟨1, hk⟩, fun heq => ?_⟩
      have : (1 : ℕ) = j₀.1 := congrArg Fin.val heq
      omega
    · refine ⟨⟨0, by omega⟩, fun heq => ?_⟩
      have : (0 : ℕ) = j₀.1 := congrArg Fin.val heq
      omega
  let base : Fin k → ℕ := fun j => Classical.choose (hBinf j).nonempty
  have hbase : ∀ j : Fin k, base j ∈ B j := fun j => Classical.choose_spec (hBinf j).nonempty
  let rest : ℕ := ∑ j ∈ (Finset.univ.erase j₀).erase j₁, base j
  let C : Set ℕ := (· + rest) '' B j₁
  have hCinf : C.Infinite := (hBinf j₁).image fun x _ y _ hxy => by omega
  have hpair : ∀ b ∈ B j₀, ∀ d ∈ C, normalWord r (b + d) = a := by
    intro b hb d hd
    rcases hd with ⟨y, hy, rfl⟩
    let f : Fin k → ℕ := fun j => if j = j₀ then b else if j = j₁ then y else base j
    have hfmem : ∀ j : Fin k, f j ∈ B j := by
      intro j
      by_cases h0 : j = j₀
      · subst h0; simp only [f, ↓reduceIte]; exact hb
      · by_cases h1 : j = j₁
        · subst h1; simp only [f, h0, ↓reduceIte]; exact hy
        · simp only [f, h0, h1, ↓reduceIte]; exact hbase j
    have hsum : ∑ j : Fin k, f j = b + (y + rest) := by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀)]
      have hj₁mem : j₁ ∈ Finset.univ.erase j₀ :=
        Finset.mem_erase.mpr ⟨hj₁ne, Finset.mem_univ j₁⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase j₀) f hj₁mem]
      have hfj₀ : f j₀ = b := by simp only [f, ↓reduceIte]
      have hfj₁ : f j₁ = y := by simp only [f, hj₁ne, ↓reduceIte]
      have hfrest : ∑ j ∈ (Finset.univ.erase j₀).erase j₁, f j = rest := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
        have hne0 : j ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
        simp only [f, hne0, hne1, ↓reduceIte]
      rw [hfj₀, hfj₁, hfrest]
    rw [← hsum]
    exact hmono f hfmem
  exact normalWord_monochromatic_pair_zero_density hr ha (hBpos j₀) hCinf hpair

/-- **Theorem 1 (All-Color, All-Arity Dichotomy for Question 3.4).** For all integers `r ≥ 2` and
`k ≥ 2` and every function `H : ℕ → ℕ`, there exists an `r`-coloring of the positive integers
forcing `max_{0 ≤ j < k} |B_j ∩ [1, N]| < H N` eventually on all infinite `B_0, ..., B_{k-1} ⊆
{1, 2, ...}` with `B_0 + ... + B_{k-1}` monochromatic if and only if `0 < lowerGrowthRatio H`. -/
theorem eventual_coloring_bound_iff {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (H : ℕ → ℕ) :
    HasEventualColoringBound r k H ↔ 0 < lowerGrowthRatio H := by
  constructor
  · intro ⟨c, hc⟩
    by_contra hnot
    have hzero : lowerGrowthRatio H = 0 := le_antisymm (not_lt.mp hnot) (bot_le)
    rcases subseq_idempotent_partial_sumsets (by omega : 1 ≤ r) (by omega : 1 ≤ k) hzero c with
      ⟨col, B, hBpos, _, hBinf, hBsum, hBinfN⟩
    have hmono : IsMonochromaticKFold r k c B :=
      ⟨col, fun f hf => hBsum Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ f (fun j _ => hf j)⟩
    rcases hc B hBpos hBinf hmono with ⟨N₀, _, hN₀⟩
    let j₀ : Fin k := ⟨0, by omega⟩
    rcases (hBinfN j₀).exists_gt N₀ with ⟨N, hNmem, hNgt⟩
    have hlt := hN₀ N (le_of_lt hNgt) j₀
    have hgt := hNmem.2
    omega
  · intro hpos
    rcases (lowerGrowthRatio_pos_iff H).mp hpos with ⟨δ, hδ, N₁, hN₁, hbound⟩
    let c : ℕ → Fin r := fun n => ⟨normalWord r n, normalWord_lt hr n⟩
    refine ⟨c, fun B hBpos hBinf ⟨col, hcol⟩ => ?_⟩
    have hmono : ∀ f : Fin k → ℕ, (∀ j : Fin k, f j ∈ B j) →
        normalWord r (∑ j : Fin k, f j) = col.1 :=
      fun f hf => congrArg Fin.val (hcol f hf)
    have hzero := normalWord_monochromatic_kfold_zero_density hr hk col.2 hBpos hBinf hmono
    have hev_each : ∀ j : Fin k, ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
        (prefixCount (B j) N : ℝ) / (N : ℝ) < δ := by
      intro j
      rcases Metric.tendsto_atTop.mp (hzero j).2 δ hδ with ⟨M, hM⟩
      refine ⟨M, fun N hN => ?_⟩
      have hd := hM N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (densityRatio_nonneg (B j) N)] at hd
      exact hd
    let Mof : Fin k → ℕ := fun j => Classical.choose (hev_each j)
    let N₀ : ℕ := max N₁ (Finset.univ.sup Mof)
    refine ⟨N₀, hN₁.trans (le_max_left _ _), fun N hN j => ?_⟩
    have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
    have hNp : 1 ≤ N := hN₁.trans hN1
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNM : Mof j ≤ N := (Finset.le_sup (Finset.mem_univ j)).trans ((le_max_right _ _).trans hN)
    have hlt : (prefixCount (B j) N : ℝ) < δ * (N : ℝ) :=
      (div_lt_iff₀ hNr).mp (Classical.choose_spec (hev_each j) N hNM)
    have hle : δ * (N : ℝ) ≤ (H N : ℝ) := hbound N hN1
    exact_mod_cast lt_of_lt_of_le hlt hle

private lemma sum_fin_two (f : Fin 2 → ℕ) : ∑ j : Fin 2, f j = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext ⟨v, hv⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, true_iff]
    omega
  rw [huniv, Finset.sum_pair (by intro h; exact absurd (congrArg Fin.val h) (by omega))]

/-- **Exact IFF Characterization for Question 3.4 of Hernandez and Hetzel (`arXiv:2606.07310`).**
For every function `H : ℕ → ℕ`, a `2`-coloring of `{1, 2, ...}` with the eventual
`max (|B ∩ [1, N]|) (|C ∩ [1, N]|) < H N` property for all infinite monochromatic sumsets `B + C`
exists if and only if `0 < lowerGrowthRatio H`. -/
theorem question_3_4_iff (H : ℕ → ℕ) :
    (∃ c : ℕ → Bool,
      ∀ B C : Set ℕ,
        (∀ b ∈ B, 1 ≤ b) →
        (∀ d ∈ C, 1 ≤ d) →
        B.Infinite →
        C.Infinite →
        (∃ col : Bool, ∀ b ∈ B, ∀ d ∈ C, c (b + d) = col) →
        ∃ N₀ : ℕ, 1 ≤ N₀ ∧
          ∀ N : ℕ, N₀ ≤ N →
            max (Set.ncard (B ∩ Set.Icc 1 N)) (Set.ncard (C ∩ Set.Icc 1 N)) < H N) ↔
      0 < lowerGrowthRatio H := by
  rw [← eventual_coloring_bound_iff (by omega : 2 ≤ 2) (by omega : 2 ≤ 2) H]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun n => if c n then 1 else 0, fun B hBpos hBinf ⟨col, hcol⟩ => ?_⟩
    let bcol : Bool := if col = 1 then true else false
    have hmono : ∀ b ∈ B 0, ∀ d ∈ B 1, c (b + d) = bcol := by
      intro b hb d hd
      let f : Fin 2 → ℕ := fun j => if j = 0 then b else d
      have hf : ∀ j : Fin 2, f j ∈ B j := by
        intro ⟨v, hv⟩
        rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
        · exact hb
        · exact hd
      have hsum : ∑ j : Fin 2, f j = b + d := sum_fin_two f
      have hcval := hcol f hf
      rw [hsum] at hcval
      have hcol2 : col = 0 ∨ col = 1 := by
        rcases col with ⟨v, hv⟩
        rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hcol2 with rfl | rfl <;> cases hcb : c (b + d) <;>
        simp only [bcol, hcb, Bool.false_eq_true, ↓reduceIte,
          one_ne_zero, zero_ne_one] at hcval ⊢
    rcases hc (B 0) (B 1) (hBpos 0) (hBpos 1) (hBinf 0) (hBinf 1) ⟨bcol, hmono⟩ with
      ⟨N₀, hN₀, hbound⟩
    refine ⟨N₀, hN₀, fun N hN ⟨v, hv⟩ => ?_⟩
    have hm := max_lt_iff.mp (hbound N hN)
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · exact hm.1
    · exact hm.2
  · rintro ⟨c, hc⟩
    refine ⟨fun n => if c n = 1 then true else false,
      fun B C hBpos hCpos hBinf hCinf ⟨col, hcol⟩ => ?_⟩
    let pair : Fin 2 → Set ℕ := fun j => if j = 0 then B else C
    have hppos : ∀ j : Fin 2, IsPosIntSet (pair j) := by
      intro ⟨v, hv⟩
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · exact hBpos
      · exact hCpos
    have hpinf : ∀ j : Fin 2, (pair j).Infinite := by
      intro ⟨v, hv⟩
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · exact hBinf
      · exact hCinf
    let fcol : Fin 2 := if col then 1 else 0
    have hpmono : IsMonochromaticKFold 2 2 c pair := by
      refine ⟨fcol, fun f hf => ?_⟩
      have hf0 : f 0 ∈ B := hf 0
      have hf1 : f 1 ∈ C := hf 1
      have hcval := hcol (f 0) hf0 (f 1) hf1
      rw [sum_fin_two]
      have hcn : c (f 0 + f 1) = 0 ∨ c (f 0 + f 1) = 1 := by
        rcases c (f 0 + f 1) with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hcn with h0 | h1
      · rw [h0]
        cases col <;> simp only [fcol, h0, zero_ne_one, ↓reduceIte, Bool.false_eq_true] at hcval ⊢
      · rw [h1]
        cases col <;> simp only [fcol, h1, ↓reduceIte, Bool.true_eq_false] at hcval ⊢
    rcases hc pair hppos hpinf hpmono with ⟨N₀, hN₀, hbound⟩
    refine ⟨N₀, hN₀, fun N hN => max_lt_iff.mpr ⟨hbound N hN 0, hbound N hN 1⟩⟩

private lemma isGrowthFunction_sqrt : IsGrowthFunction Nat.sqrt := by
  refine ⟨fun N hN => Nat.sqrt_pos.mpr (by omega),
    fun _ _ _ hMN => Nat.sqrt_le_sqrt hMN, ?_⟩
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b * b, fun N hN => ?_⟩
  exact (Nat.sqrt_eq b) ▸ Nat.sqrt_le_sqrt hN

private lemma lowerGrowthRatio_sqrt : lowerGrowthRatio Nat.sqrt = 0 := by
  rw [lowerGrowthRatio_eq_zero_iff_nat]
  intro M hM N₀
  let K : ℕ := max (M + 1) N₀
  let N : ℕ := K * K
  have hK1 : 2 ≤ K := by omega
  have hN0 : N₀ ≤ N := (le_max_right _ _).trans (Nat.le_mul_of_pos_left K (by omega))
  have hMK : M * K < K * K := Nat.mul_lt_mul_of_pos_right (by omega : M < K) (by omega)
  refine ⟨N, hN0, by dsimp only [N]; exact Nat.mul_pos (by omega) (by omega), ?_⟩
  dsimp only [N]
  rw [Nat.sqrt_eq K]
  exact hMK

/-- **Negative Resolution of Question 3.4 of Hernandez and Hetzel (`arXiv:2606.07310`, p. 7).** -/
theorem not_question_3_4 :
    ¬ (∀ H : ℕ → ℕ,
      (∀ N : ℕ, 1 ≤ N → 1 ≤ H N) →
      (∀ M N : ℕ, 1 ≤ M → M ≤ N → H M ≤ H N) →
      Filter.Tendsto H Filter.atTop Filter.atTop →
      ∃ c : ℕ → Bool,
        ∀ B C : Set ℕ,
          (∀ b ∈ B, 1 ≤ b) →
          (∀ d ∈ C, 1 ≤ d) →
          B.Infinite →
          C.Infinite →
          (∃ col : Bool, ∀ b ∈ B, ∀ d ∈ C, c (b + d) = col) →
          ∃ N₀ : ℕ, 1 ≤ N₀ ∧
            ∀ N : ℕ, N₀ ≤ N →
              max (Set.ncard (B ∩ Set.Icc 1 N)) (Set.ncard (C ∩ Set.Icc 1 N)) < H N) := by
  intro hall
  rcases isGrowthFunction_sqrt with ⟨h1, h2, h3⟩
  have hpos := (question_3_4_iff Nat.sqrt).mp (hall Nat.sqrt h1 h2 h3)
  rw [lowerGrowthRatio_sqrt] at hpos
  exact lt_irrefl 0 hpos

private def factStepRec (N fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (fun cur => Nat.factorial (cur + 1))
    (fun _ rec cur =>
      if N < Nat.factorial (cur + 2) then Nat.factorial (cur + 1) else rec (cur + 1)) fuel

private lemma factStepAux_eq {N m : ℕ} (hlo : Nat.factorial (m + 1) ≤ N)
    (hhi : N < Nat.factorial (m + 2)) :
    ∀ (fuel cur : ℕ), cur ≤ m → m ≤ cur + fuel →
      factStepRec N fuel cur = Nat.factorial (m + 1)
  | 0, cur, hle, hge => by
    have : cur = m := by omega
    subst this
    rfl
  | fuel + 1, cur, hle, hge => by
    change (if N < Nat.factorial (cur + 2) then Nat.factorial (cur + 1)
      else factStepRec N fuel (cur + 1)) = Nat.factorial (m + 1)
    by_cases hcm : cur = m
    · subst hcm
      simp only [hhi, ↓reduceIte]
    · have hlt : cur + 2 ≤ m + 1 := by omega
      have hfac : Nat.factorial (cur + 2) ≤ N := (Nat.factorial_le hlt).trans hlo
      have hnot : ¬ N < Nat.factorial (cur + 2) := not_lt_of_ge hfac
      simp only [hnot, ↓reduceIte]
      exact factStepAux_eq hlo hhi fuel (cur + 1) (by omega) (by omega)

private lemma factorialStep_eq_of_mem {N m : ℕ} (hlo : Nat.factorial (m + 1) ≤ N)
    (hhi : N < Nat.factorial (m + 2)) :
    factorialStep N = Nat.factorial (m + 1) := by
  have hmN : m ≤ N := (by omega : m ≤ m + 1).trans ((Nat.self_le_factorial (m + 1)).trans hlo)
  exact factStepAux_eq hlo hhi N 0 (Nat.zero_le m) (by omega)

private lemma exists_factorial_bracket {N : ℕ} (hN : 1 ≤ N) :
    ∃ m : ℕ, Nat.factorial (m + 1) ≤ N ∧ N < Nat.factorial (m + 2) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, by norm_num, by norm_num⟩
    · rcases ih hk with ⟨m, hlo, hhi⟩
      by_cases hlt : k + 1 < Nat.factorial (m + 2)
      · exact ⟨m, le_trans hlo (Nat.le_succ k), hlt⟩
      · have heq : k + 1 = Nat.factorial (m + 2) := by omega
        refine ⟨m + 1, le_of_eq heq.symm, ?_⟩
        rw [heq, Nat.factorial_succ (m + 2)]
        have hp : 0 < Nat.factorial (m + 2) := Nat.factorial_pos _
        have h1 : 1 * Nat.factorial (m + 2) < (m + 3) * Nat.factorial (m + 2) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hp
        linarith

/-- Sharpness of `liminf` vs `limsup` in Theorem 1: the admissible growth function `factorialStep`
attains `limsup_{N → ∞} H(N) / N = 1` (indeed `factorialStep ((m + 1)!) = (m + 1)!` for all `m`),
yet has `lowerGrowthRatio factorialStep = 0` and therefore fails `HasEventualColoringBound r k` for
every `r ≥ 2` and `k ≥ 2`. -/
theorem factorialStep_no_coloring_bound :
    IsGrowthFunction factorialStep ∧
      Filter.limsup (fun N : ℕ => (factorialStep N : ℝ) / (N : ℝ)) Filter.atTop = 1 ∧
      lowerGrowthRatio factorialStep = 0 ∧
      ∀ r k : ℕ, 2 ≤ r → 2 ≤ k → ¬ HasEventualColoringBound r k factorialStep := by
  have hle_self : ∀ N : ℕ, 1 ≤ N → 1 ≤ factorialStep N ∧ factorialStep N ≤ N := by
    intro N hN
    rcases exists_factorial_bracket hN with ⟨m, hlo, hhi⟩
    rw [factorialStep_eq_of_mem hlo hhi]
    exact ⟨Nat.factorial_pos _, hlo⟩
  have hat_fac : ∀ m : ℕ, factorialStep (Nat.factorial (m + 1)) = Nat.factorial (m + 1) := by
    intro m
    refine factorialStep_eq_of_mem le_rfl ?_
    rw [Nat.factorial_succ (m + 1)]
    have hp : 0 < Nat.factorial (m + 1) := Nat.factorial_pos _
    have h1 : 1 * Nat.factorial (m + 1) < (m + 2) * Nat.factorial (m + 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hp
    linarith
  have hgrowth : IsGrowthFunction factorialStep := by
    refine ⟨fun N hN => (hle_self N hN).1, ?_, ?_⟩
    · intro M N hM hMN
      rcases exists_factorial_bracket hM with ⟨m₁, hlo₁, hhi₁⟩
      rcases exists_factorial_bracket (hM.trans hMN) with ⟨m₂, hlo₂, hhi₂⟩
      rw [factorialStep_eq_of_mem hlo₁ hhi₁, factorialStep_eq_of_mem hlo₂ hhi₂]
      apply Nat.factorial_le
      by_contra hgt
      have hle : m₂ + 2 ≤ m₁ + 1 := by omega
      have hf : Nat.factorial (m₂ + 2) ≤ Nat.factorial (m₁ + 1) := Nat.factorial_le hle
      omega
    · rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨Nat.factorial (b + 1), fun N hN => ?_⟩
      rcases exists_factorial_bracket
        (le_trans (Nat.factorial_pos (b + 1)) hN) with ⟨m, hlo, hhi⟩
      rw [factorialStep_eq_of_mem hlo hhi]
      have hbm : b + 1 ≤ m + 1 := by
        by_contra hgt
        have hf : Nat.factorial (m + 2) ≤ Nat.factorial (b + 1) := Nat.factorial_le (by omega)
        omega
      exact (by omega : b ≤ b + 1).trans ((Nat.self_le_factorial (b + 1)).trans
        (Nat.factorial_le hbm))
  have hlimsup : Filter.limsup (fun N : ℕ => (factorialStep N : ℝ) / (N : ℝ)) Filter.atTop = 1 := by
    have hrat_le : ∀ N : ℕ, (factorialStep N : ℝ) / (N : ℝ) ≤ 1 := by
      intro N
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp only [Nat.cast_zero, div_zero, zero_le_one]
      · rw [div_le_one (Nat.cast_pos.mpr hN)]
        exact Nat.cast_le.mpr (hle_self N hN).2
    have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun N : ℕ => (factorialStep N : ℝ) / (N : ℝ)) :=
      ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun N : ℕ =>
        div_nonneg (Nat.cast_nonneg (factorialStep N)) (Nat.cast_nonneg N))⟩
    have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
        (fun N : ℕ => (factorialStep N : ℝ) / (N : ℝ)) :=
      hbdd_ge.isCobounded_le
    have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun N : ℕ => (factorialStep N : ℝ) / (N : ℝ)) :=
      ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall hrat_le)⟩
    refine le_antisymm (Filter.limsup_le_of_le hcob (Filter.Eventually.of_forall hrat_le)) ?_
    refine Filter.le_limsup_of_frequently_le ?_ hbdd
    rw [Filter.frequently_atTop]
    intro N₀
    refine ⟨Nat.factorial (N₀ + 1),
      (by omega : N₀ ≤ N₀ + 1).trans (Nat.self_le_factorial (N₀ + 1)), ?_⟩
    rw [hat_fac N₀, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  have hlow : lowerGrowthRatio factorialStep = 0 := by
    rw [lowerGrowthRatio_eq_zero_iff_nat]
    intro M hM N₀
    let m : ℕ := max M N₀
    let N : ℕ := Nat.factorial (m + 2) - 1
    have hfac_eq : Nat.factorial (m + 2) = (m + 2) * Nat.factorial (m + 1) :=
      Nat.factorial_succ (m + 1)
    have hfp : 2 ≤ Nat.factorial (m + 1) := by
      have : Nat.factorial 2 ≤ Nat.factorial (m + 1) := Nat.factorial_le (by omega)
      norm_num at this
      exact this
    have hlo : Nat.factorial (m + 1) ≤ N := by
      dsimp only [N]
      rw [hfac_eq]
      have h1 : 2 * Nat.factorial (m + 1) ≤ (m + 2) * Nat.factorial (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hhi : N < Nat.factorial (m + 2) := by dsimp only [N]; omega
    have hN0 : N₀ ≤ N := by
      have h1 : N₀ ≤ m + 1 := by omega
      exact (h1.trans (Nat.self_le_factorial (m + 1))).trans hlo
    refine ⟨N, hN0, by omega, ?_⟩
    rw [factorialStep_eq_of_mem hlo hhi]
    dsimp only [N]
    rw [hfac_eq]
    have h1 : M * Nat.factorial (m + 1) ≤ m * Nat.factorial (m + 1) :=
      Nat.mul_le_mul_right _ (le_max_left _ _)
    have h2 : (m + 2) * Nat.factorial (m + 1) =
        m * Nat.factorial (m + 1) + 2 * Nat.factorial (m + 1) := by ring
    omega
  refine ⟨hgrowth, hlimsup, hlow, fun r k hr hk hcol => ?_⟩
  have hpos := (eventual_coloring_bound_iff hr hk factorialStep).mp hcol
  rw [hlow] at hpos
  exact lt_irrefl 0 hpos

/-! ## Section 5: Lower-density-1 sumsets, Question 3.3 dichotomy, and three-phase law -/

private def IsDensityOne (E : Set ℕ) : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → M * prefixCount Eᶜ N < N

private lemma isDensityOne_of_lowerNaturalDensity {A : Set ℕ}
    (hA : lowerNaturalDensity A = 1) : IsDensityOne A := by
  intro M hM
  have hlt : (1 : ℝ) - 1 / (M : ℝ) < lowerNaturalDensity A := by
    rw [hA]
    have hp : (0 : ℝ) < 1 / (M : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
    linarith
  have hev := Filter.eventually_lt_of_lt_liminf hlt (densityRatio_isBounded_ge A)
  rcases Filter.eventually_atTop.mp hev with ⟨N₁, hN₁⟩
  refine ⟨max N₁ 1, le_max_right _ _, fun N hN => ?_⟩
  have hNp : 1 ≤ N := (le_max_right _ _).trans hN
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrat := hN₁ N ((le_max_left _ _).trans hN)
  have hsum : (prefixCount A N : ℝ) + (prefixCount Aᶜ N : ℝ) = (N : ℝ) := by
    exact_mod_cast prefixCount_add_compl A N
  have h1 : ((1 : ℝ) - 1 / (M : ℝ)) * (N : ℝ) < (prefixCount A N : ℝ) :=
    (lt_div_iff₀ hNr).mp hrat
  have h2 : (prefixCount Aᶜ N : ℝ) < 1 / (M : ℝ) * (N : ℝ) := by linarith
  have h3 : (M : ℝ) * (prefixCount Aᶜ N : ℝ) < (N : ℝ) := by
    rw [one_div, mul_comm ((M : ℝ)⁻¹), ← div_eq_mul_inv, lt_div_iff₀ hMr, mul_comm] at h2
    exact h2
  exact_mod_cast h3

private lemma lowerNaturalDensity_eq_one_of_isDensityOne {A : Set ℕ} (hA : IsDensityOne A) :
    lowerNaturalDensity A = 1 := by
  have hle : lowerNaturalDensity A ≤ 1 :=
    Filter.liminf_le_of_frequently_le
      (Filter.Frequently.of_forall (densityRatio_le_one A))
      (densityRatio_isBounded_ge A)
  refine le_antisymm hle ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rcases exists_nat_gt (1 / ε) with ⟨M, hM⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_trans (one_div_pos.mpr hε) hM
  have hM1 : 1 ≤ M := by exact_mod_cast (show 0 < M from Nat.cast_pos.mp hMpos)
  rcases hA M hM1 with ⟨N₀, hN₀, hbound⟩
  have hge : 1 - 1 / (M : ℝ) ≤ lowerNaturalDensity A := by
    refine Filter.le_liminf_of_le (densityRatio_isCobounded_ge A) ?_
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
    have hNp : 1 ≤ N := hN₀.trans hN
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : (M : ℝ) * (prefixCount Aᶜ N : ℝ) < (N : ℝ) := by exact_mod_cast hbound N hN
    have hsum : (prefixCount A N : ℝ) + (prefixCount Aᶜ N : ℝ) = (N : ℝ) := by
      exact_mod_cast prefixCount_add_compl A N
    rw [le_div_iff₀ hNr]
    have hc : (prefixCount Aᶜ N : ℝ) ≤ 1 / (M : ℝ) * (N : ℝ) := by
      rw [one_div, mul_comm ((M : ℝ)⁻¹), ← div_eq_mul_inv, le_div_iff₀ hMpos, mul_comm]
      exact le_of_lt hlt
    linarith
  have hinv : 1 / (M : ℝ) ≤ ε := by
    rw [div_le_iff₀ hMpos, mul_comm]
    exact le_of_lt ((div_lt_iff₀ hε).mp hM)
  linarith

private lemma isDensityOne_inter {E₁ E₂ : Set ℕ} (h1 : IsDensityOne E₁) (h2 : IsDensityOne E₂) :
    IsDensityOne (E₁ ∩ E₂) := by
  intro M hM
  rcases h1 (2 * M) (by omega) with ⟨N₁, hN₁, hb₁⟩
  rcases h2 (2 * M) (by omega) with ⟨N₂, hN₂, hb₂⟩
  refine ⟨max N₁ N₂, hN₁.trans (le_max_left _ _), fun N hN => ?_⟩
  have hc1 := hb₁ N ((le_max_left _ _).trans hN)
  have hc2 := hb₂ N ((le_max_right _ _).trans hN)
  have hun : prefixCount (E₁ ∩ E₂)ᶜ N ≤ prefixCount E₁ᶜ N + prefixCount E₂ᶜ N := by
    rw [Set.compl_inter]
    exact prefixCount_union_le E₁ᶜ E₂ᶜ N
  have hmul : 2 * M * prefixCount (E₁ ∩ E₂)ᶜ N ≤
      2 * M * prefixCount E₁ᶜ N + 2 * M * prefixCount E₂ᶜ N := by
    rw [← mul_add]; exact Nat.mul_le_mul_left (2 * M) hun
  have hlt2 : 2 * (M * prefixCount (E₁ ∩ E₂)ᶜ N) < 2 * N := by
    rw [← mul_assoc]; omega
  exact (Nat.mul_lt_mul_left (by omega : 0 < 2)).mp hlt2

private lemma isDensityOne_preShift {E : Set ℕ} (hE : IsDensityOne E) (a : ℕ) :
    IsDensityOne (preShift E a) := by
  intro M hM
  rcases hE (2 * M) (by omega) with ⟨N₁, hN₁, hb⟩
  refine ⟨max N₁ (2 * M * a + 1), hN₁.trans (le_max_left _ _), fun N hN => ?_⟩
  have hc := hb N ((le_max_left _ _).trans hN)
  have haN : 2 * M * a + 1 ≤ N := (le_max_right _ _).trans hN
  have hcompl : (preShift E a)ᶜ = preShift Eᶜ a := rfl
  rw [hcompl]
  have hsh := prefixCount_preShift_le Eᶜ a N
  have hmul : 2 * M * prefixCount (preShift Eᶜ a) N ≤ 2 * M * prefixCount Eᶜ N + 2 * M * a := by
    rw [← mul_add]; exact Nat.mul_le_mul_left (2 * M) hsh
  have hlt2 : 2 * (M * prefixCount (preShift Eᶜ a) N) < 2 * N := by
    rw [← mul_assoc]; omega
  exact (Nat.mul_lt_mul_left (by omega : 0 < 2)).mp hlt2

private lemma isDensityOne_biInter {S : Finset ℕ} {E : Set ℕ} (hE : IsDensityOne E) :
    IsDensityOne (E ∩ ⋂ s ∈ S, preShift E s) := by
  refine Finset.induction_on S ?_ ?_
  · have heq : (E ∩ ⋂ s ∈ (∅ : Finset ℕ), preShift E s) = E := by
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Set.inter_univ]
    rw [heq]; exact hE
  · intro a S' _ ih
    have heq : (E ∩ ⋂ s ∈ insert a S', preShift E s) =
        (E ∩ ⋂ s ∈ S', preShift E s) ∩ preShift E a := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert]
      exact ⟨fun h => ⟨⟨h.1, fun s hs => h.2 s (Or.inr hs)⟩, h.2 a (Or.inl rfl)⟩,
        fun h => ⟨h.1.1, fun s hs => hs.elim (fun h1 => h1 ▸ h.2) (fun h2 => h.1.2 s h2)⟩⟩
    rw [heq]
    exact isDensityOne_inter ih (isDensityOne_preShift hE a)

/-- Universal lower-density-`1` sumset extraction (independent of `H`): for every `k ≥ 1` and
subset `A ⊆ {1, 2, ...}` with `lowerNaturalDensity A = 1`, there exist `k` pairwise disjoint
infinite subsets `B_0, ..., B_{k-1} ⊆ A` with every nonempty partial sum in `A` and
`upperNaturalDensity (B_j) = 1` for every `j`. -/
theorem density_one_partial_sumsets_upper_density_one {k : ℕ} (_hk : 1 ≤ k) {A : Set ℕ}
    (hApos : IsPosIntSet A) (hAdens : lowerNaturalDensity A = 1) :
    ∃ B : Fin k → Set ℕ,
      (∀ j : Fin k, B j ⊆ A) ∧
      Pairwise (fun j₁ j₂ : Fin k => Disjoint (B j₁) (B j₂)) ∧
      (∀ j : Fin k, (B j).Infinite) ∧
      (∀ (I : Finset (Fin k)), I.Nonempty → ∀ f : Fin k → ℕ,
        (∀ j ∈ I, f j ∈ B j) → (∑ j ∈ I, f j) ∈ A) ∧
      (∀ j : Fin k, upperNaturalDensity (B j) = 1) := by
  have hA1 : IsDensityOne A := isDensityOne_of_lowerNaturalDensity hAdens
  let g : ℕ → ℕ → ℕ := fun t N => N - N / (t + 2)
  have hstep : ∀ (t L : ℕ) (S : Finset ℕ), (↑S : Set ℕ) ⊆ A →
      ∃ N : ℕ, L < N ∧ 1 ≤ N ∧
        ∃ F : Finset ℕ, F ⊆ Finset.Ioc L N ∧ (↑F : Set ℕ) ⊆ A ∧
          (∀ x ∈ F, ∀ s ∈ S, x + s ∈ A) ∧ g t N < F.card := by
    intro t L S _
    let E : Set ℕ := A ∩ ⋂ s ∈ S, preShift A s
    have hE1 : IsDensityOne E := isDensityOne_biInter hA1
    let M : ℕ := 2 * (t + 2)
    rcases hE1 M (by omega) with ⟨N₀, _, hN₀⟩
    let N : ℕ := max N₀ (M * (L + 2) + 1)
    have hc : M * prefixCount Eᶜ N < N := hN₀ N (le_max_left _ _)
    have hNL : M * (L + 2) + 1 ≤ N := le_max_right _ _
    have hcompl := prefixCount_add_compl E N
    have hsp := prefixCount_split_le E L N
    let F : Finset ℕ := finFilter E (Finset.Ioc L N)
    have hFcard : g t N < F.card := by
      dsimp only [g]
      change N - N / (t + 2) < finCount E (Finset.Ioc L N)
      have hdiv : N ≤ (t + 2) * (N / (t + 2)) + (t + 2) := by
        have h1 := Nat.div_add_mod N (t + 2)
        have h2 := Nat.mod_lt N (by omega : 0 < t + 2)
        omega
      have hsum : M * (prefixCount Eᶜ N + L + 2) < 2 * N := by
        have h2 : M * (L + 2) < N := by omega
        calc M * (prefixCount Eᶜ N + L + 2)
            = M * prefixCount Eᶜ N + M * (L + 2) := by ring
          _ < N + N := Nat.add_lt_add hc h2
          _ = 2 * N := by ring
      have h2div : 2 * N ≤ M * (N / (t + 2) + 1) := by
        dsimp only [M]
        have h1 : 2 * ((t + 2) * (N / (t + 2)) + (t + 2)) =
            2 * (t + 2) * (N / (t + 2) + 1) := by ring
        omega
      have hltM : M * (prefixCount Eᶜ N + L + 2) < M * (N / (t + 2) + 1) :=
        lt_of_lt_of_le hsum h2div
      have hlt1 : prefixCount Eᶜ N + L + 2 < N / (t + 2) + 1 :=
        (Nat.mul_lt_mul_left (by omega : 0 < M)).mp hltM
      have hqle : N / (t + 2) ≤ N := Nat.div_le_self N (t + 2)
      omega
    have hLN : L < N := by
      have h1 : L + 2 ≤ M * (L + 2) := Nat.le_mul_of_pos_left (L + 2) (by dsimp only [M]; omega)
      omega
    have hN1 : 1 ≤ N := by omega
    refine ⟨N, hLN, hN1, F,
      fun x hx => (mem_finFilter.mp hx).1,
      fun x hx => ((mem_finFilter.mp hx).2).1,
      fun x hx s hs => Set.mem_iInter₂.mp ((mem_finFilter.mp hx).2).2 s hs, hFcard⟩
  rcases build_partial_sumset_family (k := k) hApos g hstep with
    ⟨B, hBA, _, hBdisj, hBinf, hBsum, hBwit⟩
  refine ⟨B, hBA, hBdisj, hBinf, hBsum, fun j => ?_⟩
  rcases hBwit j with ⟨W, hWs, hWp, hw⟩
  refine le_antisymm (upperNaturalDensity_le_one (B j)) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rcases exists_nat_gt (1 / ε) with ⟨T, hT⟩
  have hTpos : (0 : ℝ) < (T : ℝ) := lt_trans (one_div_pos.mpr hε) hT
  have hge : 1 - 1 / (T : ℝ) ≤ upperNaturalDensity (B j) := by
    refine Filter.le_limsup_of_frequently_le ?_ (densityRatio_isBounded_le (B j))
    rw [Filter.frequently_atTop]
    intro N₀
    let t : ℕ := max N₀ T
    refine ⟨W t, (le_max_left _ _).trans (hWs.id_le t), ?_⟩
    have hWr : (0 : ℝ) < (W t : ℝ) := Nat.cast_pos.mpr (hWp t)
    rw [le_div_iff₀ hWr]
    have hwt := hw t
    dsimp only [g] at hwt
    have hnat : W t ≤ prefixCount (B j) (W t) + W t / (t + 2) := by omega
    have hdiv_le : ((W t / (t + 2) : ℕ) : ℝ) ≤ (W t : ℝ) / ((t + 2 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
      have h1 : W t / (t + 2) * (t + 2) ≤ W t := Nat.div_mul_le_self _ _
      exact_mod_cast h1
    have htT : (W t : ℝ) / ((t + 2 : ℕ) : ℝ) ≤ 1 / (T : ℝ) * (W t : ℝ) := by
      rw [one_div, mul_comm ((T : ℝ)⁻¹), ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (le_of_lt hWr) hTpos
        (Nat.cast_le.mpr (by have : T ≤ t := le_max_right _ _; omega))
    have hcast : (W t : ℝ) ≤ (prefixCount (B j) (W t) : ℝ) + ((W t / (t + 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hinv : 1 / (T : ℝ) ≤ ε := by
    rw [div_le_iff₀ hTpos, mul_comm]
    exact le_of_lt ((div_lt_iff₀ hε).mp hT)
  linarith

private lemma density_one_violates_when_lt_one {k : ℕ} (hk : 1 ≤ k) {H : ℕ → ℕ}
    (hH : ¬ 1 ≤ lowerGrowthRatio H) {A : Set ℕ} (hApos : IsPosIntSet A)
    (hAdens : lowerNaturalDensity A = 1) :
    ∃ B : Fin k → Set ℕ,
      (∀ j : Fin k, IsPosIntSet (B j)) ∧
      (∀ j : Fin k, (B j).Infinite) ∧
      (∀ f : Fin k → ℕ, (∀ j : Fin k, f j ∈ B j) → (∑ j : Fin k, f j) ∈ A) ∧
      (∀ j : Fin k, {N : ℕ | 1 ≤ N ∧ H N < prefixCount (B j) N}.Infinite) := by
  rw [lowerGrowthRatio_ge_one_iff] at hH
  have hex_c : ∃ M : ℕ, 1 ≤ M ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧
      M * H N < (M - 1) * N := by
    by_contra hall
    apply hH
    intro c hc
    rcases exists_nat_gt (1 / (1 - c)) with ⟨M, hM⟩
    have h1c : 0 < 1 - c := sub_pos.mpr hc
    have hMpos : (0 : ℝ) < (M : ℝ) := lt_trans (one_div_pos.mpr h1c) hM
    have hM1 : 1 ≤ M := by exact_mod_cast (show 0 < M from Nat.cast_pos.mp hMpos)
    have hN₀ : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → (M - 1) * N ≤ M * H N := by
      by_contra hnone
      refine hall ⟨M, hM1, fun N₀ => ?_⟩
      by_contra hn
      exact hnone ⟨N₀, fun N hN hNp => by
        by_contra hlt
        exact hn ⟨N, hN, hNp, by omega⟩⟩
    rcases hN₀ with ⟨N₀, hN₀⟩
    refine ⟨max N₀ 1, le_max_right _ _, fun N hN => ?_⟩
    have hNp : 1 ≤ N := (le_max_right _ _).trans hN
    have hnat := hN₀ N ((le_max_left _ _).trans hN) hNp
    have hcM : c ≤ 1 - 1 / (M : ℝ) := by
      have h1 : 1 / (M : ℝ) < 1 - c := by
        rw [div_lt_iff₀ hMpos, mul_comm]
        exact (div_lt_iff₀ h1c).mp hM
      linarith
    have hcast : (((M - 1 : ℕ) : ℝ)) * (N : ℝ) ≤ (M : ℝ) * (H N : ℝ) := by exact_mod_cast hnat
    have hMsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM1, Nat.cast_one]
    rw [hMsub] at hcast
    have hrat : (1 - 1 / (M : ℝ)) * (N : ℝ) ≤ (H N : ℝ) := by
      have heq : (1 - 1 / (M : ℝ)) * (N : ℝ) = ((M : ℝ) - 1) * (N : ℝ) / (M : ℝ) := by
        field_simp [ne_of_gt hMpos]
      rw [heq, div_le_iff₀ hMpos, mul_comm (H N : ℝ) (M : ℝ)]
      exact hcast
    exact (mul_le_mul_of_nonneg_right hcM (Nat.cast_nonneg N)).trans hrat
  rcases hex_c with ⟨M, hM1, hfreq⟩
  have hA1 : IsDensityOne A := isDensityOne_of_lowerNaturalDensity hAdens
  have hstep : ∀ (_ L : ℕ) (S : Finset ℕ), (↑S : Set ℕ) ⊆ A →
      ∃ N : ℕ, L < N ∧ 1 ≤ N ∧
        ∃ F : Finset ℕ, F ⊆ Finset.Ioc L N ∧ (↑F : Set ℕ) ⊆ A ∧
          (∀ x ∈ F, ∀ s ∈ S, x + s ∈ A) ∧ H N < F.card := by
    intro _ L S _
    let E : Set ℕ := A ∩ ⋂ s ∈ S, preShift A s
    have hE1 : IsDensityOne E := isDensityOne_biInter hA1
    rcases hE1 (2 * M) (by omega) with ⟨N₁, _, hN₁⟩
    rcases hfreq (max N₁ (2 * M * (L + 1) + 1)) with ⟨N, hN0, hNp, hHN⟩
    have hc : 2 * M * prefixCount Eᶜ N < N := hN₁ N ((le_max_left _ _).trans hN0)
    have hNL : 2 * M * (L + 1) + 1 ≤ N := (le_max_right _ _).trans hN0
    have hcompl := prefixCount_add_compl E N
    have hsp := prefixCount_split_le E L N
    let F : Finset ℕ := finFilter E (Finset.Ioc L N)
    have hFcard : H N < F.card := by
      change H N < finCount E (Finset.Ioc L N)
      have hMN : (M - 1) * N + N = M * N := by
        rcases Nat.exists_eq_add_of_le hM1 with ⟨u, rfl⟩
        simp only [add_tsub_cancel_left]
        ring
      have h1 : 2 * M * (H N + prefixCount Eᶜ N + L + 1) < 2 * M * N := by
        have hL2 : 2 * M * (L + 1) < N := by omega
        calc 2 * M * (H N + prefixCount Eᶜ N + L + 1)
            = 2 * (M * H N) + 2 * M * prefixCount Eᶜ N + 2 * M * (L + 1) := by ring
          _ < 2 * ((M - 1) * N) + N + N :=
              Nat.add_lt_add (Nat.add_lt_add ((Nat.mul_lt_mul_left (by omega)).mpr hHN) hc) hL2
          _ = 2 * ((M - 1) * N + N) := by ring
          _ = 2 * (M * N) := by rw [hMN]
          _ = 2 * M * N := by ring
      have h2 : H N + prefixCount Eᶜ N + L + 1 < N :=
        (Nat.mul_lt_mul_left (by omega : 0 < 2 * M)).mp h1
      omega
    have hLlt : L < N := by
      have : L + 1 ≤ 2 * M * (L + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    refine ⟨N, hLlt, hNp, F,
      fun x hx => (mem_finFilter.mp hx).1,
      fun x hx => ((mem_finFilter.mp hx).2).1,
      fun x hx s hs => Set.mem_iInter₂.mp ((mem_finFilter.mp hx).2).2 s hs, hFcard⟩
  rcases build_partial_sumset_family (k := k) hApos (fun _ N => H N) hstep with
    ⟨B, _, hBpos, _, hBinf, hBsum, hBwit⟩
  refine ⟨B, hBpos, hBinf,
    fun f hf => hBsum Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩ f (fun j _ => hf j),
    fun j => ?_⟩
  rcases hBwit j with ⟨W, hWs, hWp, hw⟩
  refine (Set.infinite_range_of_injective hWs.injective).mono ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨hWp t, hw t⟩

private lemma card_dvd_Icc_one {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => m ∣ n)).card = N / m := by
  have hcard : (Finset.Icc 1 (N / m)).card = N / m := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  rw [← hcard]
  symm
  refine Finset.card_bij (fun q _ => q * m) ?_ ?_ ?_
  · intro q hq
    rcases Finset.mem_Icc.mp hq with ⟨hq1, hq2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_left m q⟩
    · exact le_trans hm (Nat.le_mul_of_pos_left m (by omega))
    · exact (Nat.mul_le_mul_right m hq2).trans (Nat.div_mul_le_self N m)
  · intro q₁ _ q₂ _ heq
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) heq
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIcc, ⟨q, rfl⟩⟩
    rcases Finset.mem_Icc.mp hIcc with ⟨h1, h2⟩
    have hqp : 1 ≤ q := by
      by_contra h0
      have : q = 0 := by omega
      subst this; omega
    have hqhi : q ≤ N / m := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by rwa [mul_comm])
    exact ⟨q, Finset.mem_Icc.mpr ⟨hqp, hqhi⟩, mul_comm q m⟩

private lemma card_dvd_Icc {m a : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) (b : ℕ) :
    ((Finset.Icc a b).filter (fun n => m ∣ n)).card = b / m - (a - 1) / m := by
  by_cases hab : a ≤ b
  · have hun : Finset.Icc 1 (a - 1) ∪ Finset.Icc a b = Finset.Icc 1 b := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (a - 1)) (Finset.Icc a b) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    have htot := card_dvd_Icc_one hm b
    rw [← hun, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      card_dvd_Icc_one hm (a - 1)] at htot
    omega
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    have hle : b / m ≤ (a - 1) / m := Nat.div_le_div_right (by omega)
    rw [hemp, Finset.filter_empty, Finset.card_empty]
    omega

private lemma card_dvd_Icc_upper {m a : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) (b : ℕ) :
    m * ((Finset.Icc a b).filter (fun n => m ∣ n)).card ≤ (b + 1 - a) + m := by
  rw [card_dvd_Icc hm ha b]
  by_cases hab : a ≤ b
  · have h1 : m * (b / m) ≤ b := Nat.mul_div_le b m
    have h2 : a - 1 < m * ((a - 1) / m) + m := by
      have hd := Nat.div_add_mod (a - 1) m
      have hr := Nat.mod_lt (a - 1) (by omega : 0 < m)
      omega
    have h3 : m * (b / m - (a - 1) / m) = m * (b / m) - m * ((a - 1) / m) := Nat.mul_sub _ _ _
    omega
  · have hle : b / m ≤ (a - 1) / m := Nat.div_le_div_right (by omega)
    have h0 : b / m - (a - 1) / m = 0 := by omega
    rw [h0, mul_zero]
    omega

private lemma card_dvd_Icc_lower {m a : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) (b : ℕ) :
    b + 1 - a < m * (((Finset.Icc a b).filter (fun n => m ∣ n)).card + 1) := by
  rw [card_dvd_Icc hm ha b]
  by_cases hab : a ≤ b
  · have h1 : b < m * (b / m) + m := by
      have hd := Nat.div_add_mod b m
      have hr := Nat.mod_lt b (by omega : 0 < m)
      omega
    have h2 : m * ((a - 1) / m) ≤ a - 1 := Nat.mul_div_le (a - 1) m
    have hle : (a - 1) / m ≤ b / m := Nat.div_le_div_right (by omega)
    have h3 : m * (b / m - (a - 1) / m + 1) = m * (b / m) - m * ((a - 1) / m) + m := by
      rw [mul_add, mul_one, Nat.mul_sub]
    have h4 : m * ((a - 1) / m) ≤ m * (b / m) := Nat.mul_le_mul_left m hle
    omega
  · have h0 : b + 1 - a = 0 := by omega
    rw [h0]
    exact Nat.mul_pos hm (Nat.succ_pos _)

private lemma exists_density_one_avoiding_of_ge_one {H : ℕ → ℕ}
    (hH : 1 ≤ lowerGrowthRatio H) :
    ∃ A : Set ℕ, IsPosIntSet A ∧ lowerNaturalDensity A = 1 ∧
      ∀ t : ℕ, 1 ≤ t → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ B : Set ℕ, (∀ b ∈ B, b + t ∈ A) → prefixCount B N < H N := by
  have hall := (lowerGrowthRatio_ge_one_iff H).mp hH
  have hthresh : ∀ m : ℕ, 1 ≤ m → ∃ T : ℕ, 1 ≤ T ∧
      ∀ N : ℕ, T ≤ N → 4 * m * (N + 1 - H N) < N := by
    intro m hm
    have hc : (1 : ℝ) - 1 / (8 * (m : ℝ)) < 1 := by
      have hp : (0 : ℝ) < 1 / (8 * (m : ℝ)) :=
        one_div_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega)))
      linarith
    rcases hall _ hc with ⟨N₁, hN₁, hb⟩
    refine ⟨max N₁ (8 * m + 1), hN₁.trans (le_max_left _ _), fun N hN => ?_⟩
    by_cases hle : N + 1 ≤ H N
    · have h0 : N + 1 - H N = 0 := by omega
      rw [h0, mul_zero]
      have : 8 * m + 1 ≤ N := (le_max_right _ _).trans hN
      omega
    · have hNr := hb N ((le_max_left _ _).trans hN)
      have hNm : 8 * m + 1 ≤ N := (le_max_right _ _).trans hN
      have hmr : (0 : ℝ) < 8 * (m : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
      have hsub : ((N + 1 - H N : ℕ) : ℝ) = (N : ℝ) + 1 - (H N : ℝ) := by
        rw [Nat.cast_sub (by omega : H N ≤ N + 1), Nat.cast_add, Nat.cast_one]
      have h1 : (N : ℝ) - (H N : ℝ) ≤ 1 / (8 * (m : ℝ)) * (N : ℝ) := by linarith
      have h2 : (4 : ℝ) * (m : ℝ) * (1 / (8 * (m : ℝ)) * (N : ℝ)) = (N : ℝ) / 2 := by
        field_simp [ne_of_gt (Nat.cast_pos.mpr (by omega : 0 < m))]
        ring
      have h3 : (4 : ℝ) * (m : ℝ) * ((N + 1 - H N : ℕ) : ℝ) < (N : ℝ) := by
        rw [hsub]
        have hmul : (4 : ℝ) * (m : ℝ) * ((N : ℝ) - (H N : ℝ)) ≤ (N : ℝ) / 2 := by
          rw [← h2]
          exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (Nat.cast_nonneg m))
        have hNmR : (8 : ℝ) * (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hNm
        linarith
      exact_mod_cast h3
  let M : ℕ → ℕ := fun m =>
    Nat.rec 1 (fun j prev =>
      max (max (2 * prev) (8 * (j + 1) ^ 3))
        (Classical.choose (hthresh (j + 1) (by omega)))) m
  have hM_double : ∀ j : ℕ, 2 * M j ≤ M (j + 1) := fun j =>
    (le_max_left _ _).trans (le_max_left _ _)
  have hM_cube : ∀ m : ℕ, 1 ≤ m → 8 * m ^ 3 ≤ M m := by
    intro m hm
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨j, rfl⟩
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hM_pos : ∀ m : ℕ, 1 ≤ M m := by
    intro m
    cases m with
    | zero => exact le_rfl
    | succ j =>
      have hc := hM_cube (j + 1) (by omega)
      have hp : 1 ≤ (j + 1) ^ 3 := Nat.one_le_pow 3 (j + 1) (by omega)
      omega
  have hM_strict : StrictMono M :=
    strictMono_nat_of_lt_succ fun j => by
      have hd := hM_double j
      have hp := hM_pos j
      omega
  have hM_thresh : ∀ m : ℕ, 1 ≤ m → ∀ N : ℕ, M m ≤ N → 4 * m * (N + 1 - H N) < N := by
    intro m hm N hN
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨j, rfl⟩
    have hT : Classical.choose (hthresh (j + 1) (by omega)) ≤ M (j + 1) := le_max_right _ _
    exact (Classical.choose_spec (hthresh (j + 1) (by omega))).2 N (hT.trans hN)
  have hbracket : ∀ N : ℕ, M 1 ≤ N → ∃ m : ℕ, 1 ≤ m ∧ M m ≤ N ∧ N < M (m + 1) := by
    intro N hN
    have hex : ∀ k : ℕ, M 1 ≤ k → ∃ m : ℕ, 1 ≤ m ∧ M m ≤ k ∧ k < M (m + 1) := by
      intro k
      induction k with
      | zero => intro h; have := hM_pos 1; omega
      | succ u ih =>
        intro hu
        rcases le_or_gt (M 1) u with h1 | h1
        · rcases ih h1 with ⟨m, hm1, hlo, hhi⟩
          rcases Nat.lt_or_ge (u + 1) (M (m + 1)) with hlt | hge
          · exact ⟨m, hm1, le_trans hlo (Nat.le_succ u), hlt⟩
          · have heq : u + 1 = M (m + 1) := le_antisymm hhi hge
            exact ⟨m + 1, by omega, le_of_eq heq.symm,
              heq ▸ hM_strict (Nat.lt_succ_self (m + 1))⟩
        · have heq : u + 1 = M 1 := le_antisymm h1 hu
          exact ⟨1, le_rfl, le_of_eq heq.symm, heq ▸ hM_strict (by omega : 1 < 2)⟩
    exact hex N hN
  let S : Set ℕ := {n : ℕ | ∃ m : ℕ, 1 ≤ m ∧ M m ≤ n ∧ n < M (m + 1) ∧ m ∣ n}
  have hS_stage : ∀ {m n : ℕ}, 1 ≤ m → M m ≤ n → n < M (m + 1) → (n ∈ S ↔ m ∣ n) := by
    intro m n hm hlo hhi
    constructor
    · rintro ⟨m', _, hlo', hhi', hdvd⟩
      have heq : m' = m := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hM_strict.monotone (show m' + 1 ≤ m by omega); omega
        · have := hM_strict.monotone (show m + 1 ≤ m' by omega); omega
      rwa [← heq]
    · intro hdvd; exact ⟨m, hm, hlo, hhi, hdvd⟩
  let A : Set ℕ := {n : ℕ | 1 ≤ n ∧ n ∉ S}
  have hApos : IsPosIntSet A := fun _ hn => hn.1
  have hAc_eq : ∀ N : ℕ, prefixCount Aᶜ N = prefixCount S N := by
    intro N
    unfold prefixCount
    congr 1
    ext n
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, A, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hna, h1, h2⟩
      exact ⟨by by_contra hnS; exact hna ⟨h1, hnS⟩, h1, h2⟩
    · rintro ⟨hS, h1, h2⟩
      exact ⟨fun ha => ha.2 hS, h1, h2⟩
  have hAdens : lowerNaturalDensity A = 1 := by
    apply lowerNaturalDensity_eq_one_of_isDensityOne
    intro Q hQ
    let m₀ : ℕ := 3 * Q
    have hm₀1 : 1 ≤ m₀ := by omega
    let N₀ : ℕ := m₀ * M m₀ + 1
    have hN₀M : M m₀ ≤ N₀ :=
      (Nat.le_mul_of_pos_left (M m₀) (by omega : 0 < m₀)).trans (Nat.le_succ _)
    refine ⟨N₀, by omega, fun N hN => ?_⟩
    rw [hAc_eq N]
    have hNM0 : M m₀ ≤ N := hN₀M.trans hN
    have hNM1 : M 1 ≤ N := (hM_strict.monotone hm₀1).trans hNM0
    rcases hbracket N hNM1 with ⟨K, hK1, hKlo, hKhi⟩
    have hm₀K : m₀ ≤ K := by
      by_contra hlt
      have := hM_strict.monotone (show K + 1 ≤ m₀ by omega)
      omega
    have hcover : finFilter S (Finset.Icc 1 N) ⊆
        Finset.Icc 1 (M m₀ - 1) ∪
          (Finset.Icc m₀ K).biUnion (fun m =>
            (Finset.Icc (M m) (min (M (m + 1) - 1) N)).filter (fun n => m ∣ n)) := by
      intro n hn
      rcases mem_finFilter.mp hn with ⟨hIcc, hSn⟩
      rcases Finset.mem_Icc.mp hIcc with ⟨hn1, hnN⟩
      rw [Finset.mem_union]
      rcases Nat.lt_or_ge n (M m₀) with hlow | _
      · exact Or.inl (Finset.mem_Icc.mpr ⟨hn1, Nat.le_sub_one_of_lt hlow⟩)
      · right
        rcases hSn with ⟨m, hm1, hmlo, hmhi, hdvd⟩
        have hmem : m ∈ Finset.Icc m₀ K := by
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · by_contra hlt
            have := hM_strict.monotone (show m + 1 ≤ m₀ by omega); omega
          · by_contra hgt
            have := hM_strict.monotone (show K + 1 ≤ m by omega); omega
        have hnhi : n ≤ min (M (m + 1) - 1) N :=
          le_min (Nat.le_sub_one_of_lt hmhi) hnN
        exact Finset.mem_biUnion.mpr ⟨m, hmem,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmlo, hnhi⟩, hdvd⟩⟩
    have hcnt_le : prefixCount S N ≤ (M m₀ - 1) +
        ∑ m ∈ Finset.Icc m₀ K,
          ((Finset.Icc (M m) (min (M (m + 1) - 1) N)).filter (fun n => m ∣ n)).card := by
      rw [← finCount_eq_prefixCount]
      unfold finCount
      refine ((Finset.card_le_card hcover).trans (Finset.card_union_le _ _)).trans ?_
      have h1 : (Finset.Icc 1 (M m₀ - 1)).card = M m₀ - 1 := by
        simp only [Nat.card_Icc]; omega
      rw [h1]
      exact Nat.add_le_add_left Finset.card_biUnion_le _
    have hsum_mul : m₀ * ∑ m ∈ Finset.Icc m₀ K,
        ((Finset.Icc (M m) (min (M (m + 1) - 1) N)).filter (fun n => m ∣ n)).card ≤
        N + K * K := by
      rw [Finset.mul_sum]
      have hterm : ∀ m ∈ Finset.Icc m₀ K,
          m₀ * ((Finset.Icc (M m) (min (M (m + 1) - 1) N)).filter (fun n => m ∣ n)).card ≤
            (min (M (m + 1)) (N + 1) - M m) + K := by
        intro m hm
        rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
        have hup := card_dvd_Icc_upper (by omega : 1 ≤ m) (hM_pos m) (min (M (m + 1) - 1) N)
        have h1' : m₀ * ((Finset.Icc (M m) (min (M (m + 1) - 1) N)).filter
            (fun n => m ∣ n)).card ≤
            m * ((Finset.Icc (M m) (min (M (m + 1) - 1) N)).filter (fun n => m ∣ n)).card :=
          Nat.mul_le_mul_right _ h1
        have hmin : min (M (m + 1) - 1) N + 1 = min (M (m + 1)) (N + 1) := by
          have := hM_pos (m + 1); omega
        rw [hmin] at hup
        omega
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib]
      have hlen_sum : ∑ m ∈ Finset.Icc m₀ K, (min (M (m + 1)) (N + 1) - M m) ≤ N := by
        have htel : ∀ u : ℕ, m₀ ≤ u →
            ∑ m ∈ Finset.Icc m₀ u, (min (M (m + 1)) (N + 1) - M m) ≤
              min (M (u + 1)) (N + 1) - M m₀ := by
          intro u hu
          induction u with
          | zero => omega
          | succ v ih =>
            by_cases hmv : m₀ ≤ v
            · have hsp : Finset.Icc m₀ (v + 1) = insert (v + 1) (Finset.Icc m₀ v) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnot : v + 1 ∉ Finset.Icc m₀ v := by simp only [Finset.mem_Icc]; omega
              rw [hsp, Finset.sum_insert hnot]
              have ihv := ih hmv
              have hmon : min (M (v + 1)) (N + 1) ≤ min (M (v + 1 + 1)) (N + 1) :=
                min_le_min_right (N + 1) (hM_strict.monotone (Nat.le_succ (v + 1)))
              have hle1 : min (M (v + 1)) (N + 1) ≤ M (v + 1) := min_le_left _ _
              have hle0 : M m₀ ≤ min (M (v + 1)) (N + 1) :=
                le_min (hM_strict.monotone (by omega : m₀ ≤ v + 1)) (by omega)
              omega
            · have heq : v + 1 = m₀ := by omega
              rw [heq]
              simp only [Finset.Icc_self, Finset.sum_singleton, le_rfl]
        have ht := htel K hm₀K
        have := hM_pos m₀
        omega
      have hK_sum : ∑ _ ∈ Finset.Icc m₀ K, K ≤ K * K := by
        simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        exact Nat.mul_le_mul_right K (by omega)
      exact Nat.add_le_add hlen_sum hK_sum
    have hK2_le : 8 * (K * K) ≤ N := by
      have hc := hM_cube K hK1
      have h1 : 8 * (K * K) ≤ 8 * K ^ 3 := by
        refine Nat.mul_le_mul_left 8 ?_
        have hk3 : K ^ 3 = K * K * K := by ring
        rw [hk3]
        exact Nat.le_mul_of_pos_right (K * K) (by omega)
      exact h1.trans (hc.trans hKlo)
    have htot_m0 : m₀ * prefixCount S N < 3 * N := by
      have h1 : m₀ * prefixCount S N ≤ m₀ * (M m₀ - 1) + (N + K * K) := by
        have hm := Nat.mul_le_mul_left m₀ hcnt_le
        rw [mul_add] at hm
        exact hm.trans (Nat.add_le_add_left hsum_mul _)
      have h2 : m₀ * (M m₀ - 1) < N := by
        have h3 : m₀ * (M m₀ - 1) ≤ m₀ * M m₀ := Nat.mul_le_mul_left m₀ (Nat.sub_le _ _)
        dsimp only [N₀] at hN
        omega
      omega
    dsimp only [m₀] at htot_m0
    have h3 : 3 * (Q * prefixCount S N) < 3 * N := by
      have heq : 3 * (Q * prefixCount S N) = 3 * Q * prefixCount S N := (mul_assoc 3 Q _).symm
      rw [heq]; exact htot_m0
    exact (Nat.mul_lt_mul_left (by omega : 0 < 3)).mp h3
  refine ⟨A, hApos, hAdens, fun t ht => ?_⟩
  let N₀ : ℕ := max (M 2) (2 * t + 2)
  refine ⟨N₀, (hM_pos 2).trans (le_max_left _ _), fun N hN B hBA => ?_⟩
  have hNM2 : M 2 ≤ N := (le_max_left _ _).trans hN
  have hNt : 2 * t + 2 ≤ N := (le_max_right _ _).trans hN
  have hNM1 : M 1 ≤ N := (hM_strict.monotone (by omega : 1 ≤ 2)).trans hNM2
  rcases hbracket N hNM1 with ⟨m, _, hmlo, hmhi⟩
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m + 1 = 2 := by omega
    rw [hm1] at hmhi
    exact (not_lt_of_ge hNM2) hmhi
  let u : ℕ := max (M (m - 1)) (t + 1)
  have hu1 : 1 ≤ u := (by omega : 1 ≤ t + 1).trans (le_max_right _ _)
  have h2u : 2 * u ≤ N := by
    have hd : 2 * M (m - 1) ≤ N := by
      have h1 := hM_double (m - 1)
      have h2 : m - 1 + 1 = m := by omega
      rw [h2] at h1
      exact h1.trans hmlo
    dsimp only [u]
    rcases le_total (M (m - 1)) (t + 1) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; exact hd
  let F₁ : Finset ℕ := (Finset.Icc u (M m - 1)).filter (fun n => (m - 1) ∣ n)
  let F₂ : Finset ℕ := (Finset.Icc (max u (M m)) N).filter (fun n => m ∣ n)
  have hFdisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn2).1).1
    have h3 : M m ≤ max u (M m) := le_max_right _ _
    omega
  have hFsub : ∀ n ∈ F₁ ∪ F₂, n ∈ S ∧ t + 1 ≤ n ∧ n ≤ N + t := by
    intro n hn
    have hut : t + 1 ≤ u := le_max_right _ _
    rcases Finset.mem_union.mp hn with h1 | h2
    · rcases Finset.mem_filter.mp h1 with ⟨hI, hdvd⟩
      rcases Finset.mem_Icc.mp hI with ⟨hlo, hhi⟩
      have hMm : M (m - 1) ≤ n := (le_max_left _ _).trans hlo
      have hlt : n < M (m - 1 + 1) := by
        have heq : m - 1 + 1 = m := by omega
        have hp := hM_pos m
        rw [heq]; omega
      exact ⟨(hS_stage (by omega) hMm hlt).mpr hdvd, hut.trans hlo, by omega⟩
    · rcases Finset.mem_filter.mp h2 with ⟨hI, hdvd⟩
      rcases Finset.mem_Icc.mp hI with ⟨hlo, hhi⟩
      exact ⟨(hS_stage (by omega) ((le_max_right _ _).trans hlo) (by omega)).mpr hdvd,
        hut.trans ((le_max_left _ _).trans hlo), by omega⟩
  have hlow1 := card_dvd_Icc_lower (by omega : 1 ≤ m - 1) hu1 (M m - 1)
  have hlow1' : M m - 1 + 1 - u < m * (F₁.card + 1) :=
    lt_of_lt_of_le hlow1 (Nat.mul_le_mul_right _ (by omega))
  have hlow2 : N + 1 - max u (M m) < m * (F₂.card + 1) :=
    card_dvd_Icc_lower (by omega : 1 ≤ m) (hu1.trans (le_max_left _ _)) N
  have hlen_sum : (M m - 1 + 1 - u) + (N + 1 - max u (M m)) = N + 1 - u := by
    have hp := hM_pos m
    rcases le_total u (M m) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have h8m : 8 * m ≤ N := by
    have hc := hM_cube m (by omega)
    have h1 : m ≤ m ^ 3 := by
      have hm3 : m ^ 3 = m * (m * m) := by ring
      rw [hm3]
      exact Nat.le_mul_of_pos_right m (Nat.mul_pos (by omega) (by omega))
    exact (Nat.mul_le_mul_left 8 h1).trans (hc.trans hmlo)
  have h4m_gt : N < 4 * m * (F₁ ∪ F₂).card := by
    rw [Finset.card_union_of_disjoint hFdisj]
    have hadd : N + 1 - u + 2 ≤ m * (F₁.card + F₂.card) + 2 * m := by
      have hsum : (M m - 1 + 1 - u) + 1 + ((N + 1 - max u (M m)) + 1) ≤
          m * (F₁.card + 1) + m * (F₂.card + 1) := Nat.add_le_add hlow1' hlow2
      have hrhs : m * (F₁.card + 1) + m * (F₂.card + 1) =
          m * (F₁.card + F₂.card) + 2 * m := by ring
      omega
    have h4 : 4 * (N + 1 - u + 2) ≤ 4 * m * (F₁.card + F₂.card) + 8 * m := by
      calc 4 * (N + 1 - u + 2) ≤ 4 * (m * (F₁.card + F₂.card) + 2 * m) :=
            Nat.mul_le_mul_left 4 hadd
        _ = 4 * m * (F₁.card + F₂.card) + 8 * m := by ring
    omega
  have h4m_lt : 4 * m * (N + 1 - H N) < N := hM_thresh m (by omega) N hmlo
  have hgap : N + 1 - H N < (F₁ ∪ F₂).card :=
    (Nat.mul_lt_mul_left (by omega : 0 < 4 * m)).mp (lt_trans h4m_lt h4m_gt)
  -- Every `n ∈ F₁ ∪ F₂` yields a distinct `n - t ∈ [1, N] \ B`
  let miss : Finset ℕ := (F₁ ∪ F₂).image (· - t)
  have hmiss_card : miss.card = (F₁ ∪ F₂).card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have hxt := (hFsub x hx).2.1
    have hyt := (hFsub y hy).2.1
    omega
  have hmiss_sub : miss ⊆ finFilter Bᶜ (Finset.Icc 1 N) := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨n, hn, rfl⟩
    rcases hFsub n hn with ⟨hnS, hnlo, hnhi⟩
    rw [mem_finFilter, Finset.mem_Icc, Set.mem_compl_iff]
    refine ⟨⟨by omega, by omega⟩, fun hbB => ?_⟩
    have hbt : n - t + t = n := by omega
    have hmemA := hBA (n - t) hbB
    rw [hbt] at hmemA
    exact hmemA.2 hnS
  have hcompl_ge : (F₁ ∪ F₂).card ≤ prefixCount Bᶜ N := by
    rw [← hmiss_card, ← finCount_eq_prefixCount]
    exact Finset.card_le_card hmiss_sub
  have htot := prefixCount_add_compl B N
  omega

/-- **Theorem 2 (All-Arity Dichotomy for Question 3.3).** For every integer `k ≥ 2` and every
function `H : ℕ → ℕ`, there exists a subset `A ⊆ {1, 2, ...}` with `lowerNaturalDensity A = 1`
forcing `max_{0 ≤ j < k} |B_j ∩ [1, N]| < H N` eventually on all infinite `B_0, ..., B_{k-1} ⊆
{1, 2, ...}` with `B_0 + ... + B_{k-1} ⊆ A` if and only if `1 ≤ lowerGrowthRatio H`. -/
theorem eventual_density_one_bound_iff {k : ℕ} (hk : 2 ≤ k) (H : ℕ → ℕ) :
    HasEventualDensityOneBound k H ↔ 1 ≤ lowerGrowthRatio H := by
  constructor
  · rintro ⟨A, hApos, hAdens, hA⟩
    by_contra hnot
    rcases density_one_violates_when_lt_one (by omega : 1 ≤ k) hnot hApos hAdens with
      ⟨B, hBpos, hBinf, hBsum, hBinfN⟩
    rcases hA B hBpos hBinf hBsum with ⟨N₀, _, hN₀⟩
    let j₀ : Fin k := ⟨0, by omega⟩
    rcases (hBinfN j₀).exists_gt N₀ with ⟨N, hNmem, hNgt⟩
    have hlt := hN₀ N (le_of_lt hNgt) j₀
    have hgt := hNmem.2
    omega
  · intro hge
    rcases exists_density_one_avoiding_of_ge_one hge with ⟨A, hApos, hAdens, havoid⟩
    refine ⟨A, hApos, hAdens, fun B hBpos hBinf hBsum => ?_⟩
    let base : Fin k → ℕ := fun j => Classical.choose (hBinf j).nonempty
    have hbase : ∀ j : Fin k, base j ∈ B j := fun j => Classical.choose_spec (hBinf j).nonempty
    let tOf : Fin k → ℕ := fun j₀ => ∑ j ∈ Finset.univ.erase j₀, base j
    have ht_pos : ∀ j₀ : Fin k, 1 ≤ tOf j₀ := by
      intro j₀
      obtain ⟨j₁, hj₁ne⟩ : ∃ j₁ : Fin k, j₁ ≠ j₀ := by
        by_cases h0 : j₀.1 = 0
        · refine ⟨⟨1, hk⟩, fun h => ?_⟩
          have : (1 : ℕ) = j₀.1 := congrArg Fin.val h; omega
        · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
          have : (0 : ℕ) = j₀.1 := congrArg Fin.val h; omega
      have hmem : j₁ ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj₁ne, Finset.mem_univ j₁⟩
      exact (hBpos j₁ (base j₁) (hbase j₁)).trans
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
    let Nof : Fin k → ℕ := fun j₀ => Classical.choose (havoid (tOf j₀) (ht_pos j₀))
    let N₀ : ℕ := max 1 (Finset.univ.sup Nof)
    refine ⟨N₀, le_max_left _ _, fun N hN j₀ => ?_⟩
    have hNj : Nof j₀ ≤ N :=
      (Finset.le_sup (Finset.mem_univ j₀)).trans ((le_max_right _ _).trans hN)
    refine (Classical.choose_spec (havoid (tOf j₀) (ht_pos j₀))).2 N hNj (B j₀) fun b hb => ?_
    let f : Fin k → ℕ := fun j => if j = j₀ then b else base j
    have hf : ∀ j : Fin k, f j ∈ B j := by
      intro j
      by_cases hj : j = j₀
      · subst hj; simp only [f, ↓reduceIte]; exact hb
      · simp only [f, hj, ↓reduceIte]; exact hbase j
    have hsum : ∑ j : Fin k, f j = b + tOf j₀ := by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀)]
      have hf0 : f j₀ = b := by simp only [f, ↓reduceIte]
      have hfr : ∑ j ∈ Finset.univ.erase j₀, f j = tOf j₀ := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp only [f, hne, ↓reduceIte]
      rw [hf0, hfr]
    rw [← hsum]
    exact hBsum f hf

/-- **Exact IFF Characterization for Companion Question 3.3 of Hernandez and Hetzel
(`arXiv:2606.07310`, p. 7).** -/
theorem question_3_3_iff (H : ℕ → ℕ) :
    (∃ A : Set ℕ,
      IsPosIntSet A ∧
        lowerNaturalDensity A = 1 ∧
        ∀ B C : Set ℕ,
          (∀ b ∈ B, 1 ≤ b) →
          (∀ d ∈ C, 1 ≤ d) →
          B.Infinite →
          C.Infinite →
          (∀ b ∈ B, ∀ d ∈ C, b + d ∈ A) →
          ∃ N₀ : ℕ, 1 ≤ N₀ ∧
            ∀ N : ℕ, N₀ ≤ N →
              max (Set.ncard (B ∩ Set.Icc 1 N)) (Set.ncard (C ∩ Set.Icc 1 N)) < H N) ↔
      1 ≤ lowerGrowthRatio H := by
  rw [← eventual_density_one_bound_iff (by omega : 2 ≤ 2) H]
  constructor
  · rintro ⟨A, hApos, hAdens, hA⟩
    refine ⟨A, hApos, hAdens, fun B hBpos hBinf hBsum => ?_⟩
    have hpair : ∀ b ∈ B 0, ∀ d ∈ B 1, b + d ∈ A := by
      intro b hb d hd
      let f : Fin 2 → ℕ := fun j => if j = 0 then b else d
      have hf : ∀ j : Fin 2, f j ∈ B j := by
        intro ⟨v, hv⟩
        rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
        · exact hb
        · exact hd
      have hsum : ∑ j : Fin 2, f j = b + d := sum_fin_two f
      rw [← hsum]
      exact hBsum f hf
    rcases hA (B 0) (B 1) (hBpos 0) (hBpos 1) (hBinf 0) (hBinf 1) hpair with ⟨N₀, hN₀, hb⟩
    refine ⟨N₀, hN₀, fun N hN ⟨v, hv⟩ => ?_⟩
    have hm := max_lt_iff.mp (hb N hN)
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · exact hm.1
    · exact hm.2
  · rintro ⟨A, hApos, hAdens, hA⟩
    refine ⟨A, hApos, hAdens, fun B C hBpos hCpos hBinf hCinf hBC => ?_⟩
    let pair : Fin 2 → Set ℕ := fun j => if j = 0 then B else C
    have hppos : ∀ j : Fin 2, IsPosIntSet (pair j) := by
      intro ⟨v, hv⟩
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · exact hBpos
      · exact hCpos
    have hpinf : ∀ j : Fin 2, (pair j).Infinite := by
      intro ⟨v, hv⟩
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · exact hBinf
      · exact hCinf
    have hpsum : ∀ f : Fin 2 → ℕ, (∀ j : Fin 2, f j ∈ pair j) → (∑ j : Fin 2, f j) ∈ A := by
      intro f hf
      rw [sum_fin_two]
      exact hBC (f 0) (hf 0) (f 1) (hf 1)
    rcases hA pair hppos hpinf hpsum with ⟨N₀, hN₀, hb⟩
    exact ⟨N₀, hN₀, fun N hN => max_lt_iff.mpr ⟨hb N hN 0, hb N hN 1⟩⟩

/-- **Negative Resolution of Companion Question 3.3 of Hernandez and Hetzel
(`arXiv:2606.07310`, p. 7).** -/
theorem not_question_3_3 :
    ¬ (∀ H : ℕ → ℕ,
      (∀ N : ℕ, 1 ≤ N → 1 ≤ H N) →
      (∀ M N : ℕ, 1 ≤ M → M ≤ N → H M ≤ H N) →
      Filter.Tendsto H Filter.atTop Filter.atTop →
      ∃ A : Set ℕ,
        IsPosIntSet A ∧
          lowerNaturalDensity A = 1 ∧
          ∀ B C : Set ℕ,
            (∀ b ∈ B, 1 ≤ b) →
            (∀ d ∈ C, 1 ≤ d) →
            B.Infinite →
            C.Infinite →
            (∀ b ∈ B, ∀ d ∈ C, b + d ∈ A) →
            ∃ N₀ : ℕ, 1 ≤ N₀ ∧
              ∀ N : ℕ, N₀ ≤ N →
                max (Set.ncard (B ∩ Set.Icc 1 N)) (Set.ncard (C ∩ Set.Icc 1 N)) < H N) := by
  intro hall
  rcases isGrowthFunction_sqrt with ⟨h1, h2, h3⟩
  have hge := (question_3_3_iff Nat.sqrt).mp (hall Nat.sqrt h1 h2 h3)
  rw [lowerGrowthRatio_sqrt] at hge
  exact not_le_of_gt zero_lt_one hge

/-- **Theorem 3 (Explicit Three-Phase Separation).** Among admissible growth rates `H : ℕ → ℕ`,
all three non-trivial phase regimes occur (for all `r ≥ 2`, `k ≥ 2`):
1. `H₁(N) = Nat.sqrt N` (`lowerGrowthRatio = 0`): both Question 3.4 and Question 3.3 fail;
2. `H₂(N) = (N + 1) / 2` (`0 < lowerGrowthRatio < 1`): Question 3.4 holds while Question 3.3 fails;
3. `H₃(N) = max 1 (N - Nat.sqrt N)` (`lowerGrowthRatio = 1`, strictly below `N` for all `N ≥ 2`):
   both Question 3.4 and Question 3.3 hold. -/
theorem three_phase_separation :
    (IsGrowthFunction Nat.sqrt ∧
      (∀ r k : ℕ, 2 ≤ r → 2 ≤ k → ¬ HasEventualColoringBound r k Nat.sqrt) ∧
      (∀ k : ℕ, 2 ≤ k → ¬ HasEventualDensityOneBound k Nat.sqrt)) ∧
    (IsGrowthFunction (fun N => (N + 1) / 2) ∧
      (∀ r k : ℕ, 2 ≤ r → 2 ≤ k → HasEventualColoringBound r k (fun N => (N + 1) / 2)) ∧
      (∀ k : ℕ, 2 ≤ k → ¬ HasEventualDensityOneBound k (fun N => (N + 1) / 2))) ∧
    (IsGrowthFunction (fun N => max 1 (N - Nat.sqrt N)) ∧
      (∀ N : ℕ, 2 ≤ N → max 1 (N - Nat.sqrt N) < N) ∧
      (∀ r k : ℕ, 2 ≤ r → 2 ≤ k →
        HasEventualColoringBound r k (fun N => max 1 (N - Nat.sqrt N))) ∧
      (∀ k : ℕ, 2 ≤ k → HasEventualDensityOneBound k (fun N => max 1 (N - Nat.sqrt N)))) := by
  have h2_growth : IsGrowthFunction (fun N => (N + 1) / 2) := by
    refine ⟨fun N hN => by dsimp only; omega, fun M N _ hMN => by dsimp only; omega, ?_⟩
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨2 * b, fun N hN => by omega⟩
  have h2_pos : 0 < lowerGrowthRatio (fun N => (N + 1) / 2) := by
    rw [lowerGrowthRatio_pos_iff]
    refine ⟨1 / 2, by norm_num, 1, le_rfl, fun N _ => ?_⟩
    have hnat : N ≤ 2 * ((N + 1) / 2) := by omega
    have hcast : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have h2_lt1 : ¬ 1 ≤ lowerGrowthRatio (fun N => (N + 1) / 2) := by
    rw [lowerGrowthRatio_ge_one_iff]
    intro hall
    rcases hall (3 / 4) (by norm_num) with ⟨N₀, _, hb⟩
    let N : ℕ := max N₀ 5
    have hc := hb N (le_max_left _ _)
    have h5 : 5 ≤ N := le_max_right _ _
    have hnat : 4 * ((N + 1) / 2) < 3 * N := by omega
    have hcast : (4 : ℝ) * (((N + 1) / 2 : ℕ) : ℝ) < 3 * (N : ℝ) := by exact_mod_cast hnat
    linarith
  have h3_step : ∀ N : ℕ, N - Nat.sqrt N ≤ N + 1 - Nat.sqrt (N + 1) := by
    intro N
    have hsq : Nat.sqrt (N + 1) ≤ Nat.sqrt N + 1 :=
      Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (lt_of_le_of_lt (Nat.lt_succ_sqrt N)
        (by
          have h1 : (Nat.sqrt N + 1) ^ 2 < (Nat.sqrt N + 1 + 1) ^ 2 :=
            Nat.pow_lt_pow_left (by omega) (by omega)
          have h2 : (Nat.sqrt N + 1) ^ 2 = (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := sq _
          rwa [h2] at h1)))
    omega
  have h3_mono : ∀ M N : ℕ, M ≤ N → M - Nat.sqrt M ≤ N - Nat.sqrt N := by
    intro M N hMN
    induction hMN with
    | refl => exact le_rfl
    | @step u _ ih => exact ih.trans (h3_step u)
  have h3_growth : IsGrowthFunction (fun N => max 1 (N - Nat.sqrt N)) := by
    refine ⟨fun _ _ => le_max_left _ _,
      fun M N _ hMN => max_le_max_left 1 (h3_mono M N hMN), ?_⟩
    rw [Filter.tendsto_atTop_atTop]
    intro b
    let K : ℕ := b + 2
    refine ⟨K * K, fun N hN => ?_⟩
    have h1 : K * K - Nat.sqrt (K * K) ≤ N - Nat.sqrt N := h3_mono (K * K) N hN
    rw [Nat.sqrt_eq K] at h1
    have h2 : b ≤ K * K - K := by
      have hk : K * K = (b + 1) * K + K := by dsimp only [K]; ring
      have hbK : b ≤ (b + 1) * K := by
        have : 1 ≤ K := by dsimp only [K]; omega
        exact (Nat.le_succ b).trans (Nat.le_mul_of_pos_right (b + 1) (by omega))
      omega
    exact (h2.trans h1).trans (le_max_right _ _)
  have h3_ltN : ∀ N : ℕ, 2 ≤ N → max 1 (N - Nat.sqrt N) < N := by
    intro N hN
    have hsp : 1 ≤ Nat.sqrt N := Nat.sqrt_pos.mpr (by omega)
    exact max_lt (by omega) (by omega)
  have h3_ge1 : 1 ≤ lowerGrowthRatio (fun N => max 1 (N - Nat.sqrt N)) := by
    rw [lowerGrowthRatio_ge_one_iff]
    intro c hc
    have h1c : 0 < 1 - c := sub_pos.mpr hc
    rcases exists_nat_gt (1 / (1 - c)) with ⟨M, hM⟩
    have hMpos : (0 : ℝ) < (M : ℝ) := lt_trans (one_div_pos.mpr h1c) hM
    refine ⟨max (M * M) 1, le_max_right _ _, fun N hN => ?_⟩
    have hNM : M * M ≤ N := (le_max_left _ _).trans hN
    have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have hMsq : M * Nat.sqrt N ≤ N := by
      by_cases hs0 : Nat.sqrt N = 0
      · rw [hs0, mul_zero]; exact Nat.zero_le N
      · have hMs : M ≤ Nat.sqrt N := (Nat.sqrt_eq M) ▸ Nat.sqrt_le_sqrt hNM
        exact (Nat.mul_le_mul_right (Nat.sqrt N) hMs).trans hsq
    have hnat : Nat.sqrt N ≤ N := by
      rcases Nat.eq_zero_or_pos (Nat.sqrt N) with h0 | hp
      · rw [h0]; exact Nat.zero_le N
      · exact (Nat.le_mul_of_pos_right (Nat.sqrt N) hp).trans hsq
    have hle_max : (N : ℝ) - (Nat.sqrt N : ℝ) ≤ ((max 1 (N - Nat.sqrt N) : ℕ) : ℝ) := by
      have h1 : N - Nat.sqrt N ≤ max 1 (N - Nat.sqrt N) := le_max_right _ _
      have h2 : ((N - Nat.sqrt N : ℕ) : ℝ) ≤ ((max 1 (N - Nat.sqrt N) : ℕ) : ℝ) :=
        Nat.cast_le.mpr h1
      rwa [Nat.cast_sub hnat] at h2
    have hsqR : (Nat.sqrt N : ℝ) ≤ (1 - c) * (N : ℝ) := by
      have h1 : (M : ℝ) * (Nat.sqrt N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMsq
      have h2 : (Nat.sqrt N : ℝ) ≤ 1 / (M : ℝ) * (N : ℝ) := by
        rw [one_div, mul_comm ((M : ℝ)⁻¹), ← div_eq_mul_inv, le_div_iff₀ hMpos, mul_comm]
        exact h1
      have h3 : 1 / (M : ℝ) ≤ 1 - c := by
        rw [div_le_iff₀ hMpos, mul_comm]
        exact le_of_lt ((div_lt_iff₀ h1c).mp hM)
      exact h2.trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg N))
    linarith
  refine ⟨⟨isGrowthFunction_sqrt, ?_, ?_⟩, ⟨h2_growth, ?_, ?_⟩,
    ⟨h3_growth, h3_ltN, ?_, ?_⟩⟩
  · intro r k hr hk h
    have hp := (eventual_coloring_bound_iff hr hk Nat.sqrt).mp h
    rw [lowerGrowthRatio_sqrt] at hp
    exact lt_irrefl 0 hp
  · intro k hk h
    have hp := (eventual_density_one_bound_iff hk Nat.sqrt).mp h
    rw [lowerGrowthRatio_sqrt] at hp
    exact not_le_of_gt zero_lt_one hp
  · intro r k hr hk; exact (eventual_coloring_bound_iff hr hk _).mpr h2_pos
  · intro k hk h; exact h2_lt1 ((eventual_density_one_bound_iff hk _).mp h)
  · intro r k hr hk
    exact (eventual_coloring_bound_iff hr hk _).mpr (lt_of_lt_of_le zero_lt_one h3_ge1)
  · intro k hk; exact (eventual_density_one_bound_iff hk _).mpr h3_ge1

/-! ## Section 6: Symmetric and IP-set contrast under the dyadic parity coloring -/

private lemma dyadicColoring_eq_iff (n : ℕ) (col : Bool) :
    dyadicColoring n = col ↔ Nat.log 2 n % 2 = col.toNat := by
  unfold dyadicColoring
  have hmod : Nat.log 2 n % 2 = 0 ∨ Nat.log 2 n % 2 = 1 := by omega
  rcases hmod with hm | hm <;> cases col <;>
    simp only [Nat.testBit_zero, hm, Bool.toNat_false, Bool.toNat_true] <;> norm_num

private lemma log_two_bounds {n : ℕ} (hn : 1 ≤ n) :
    2 ^ Nat.log 2 n ≤ n ∧ n < 2 ^ (Nat.log 2 n + 1) :=
  ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by omega) n⟩

private lemma log_two_eq_of_mem {n m : ℕ} (hlo : 2 ^ m ≤ n) (hhi : n < 2 ^ (m + 1)) :
    Nat.log 2 n = m :=
  (Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)).mpr ⟨hlo, hhi⟩

private lemma sum_same_shell_log {b₁ b₂ m : ℕ} (h1lo : 2 ^ m ≤ b₁) (h1hi : b₁ < 2 ^ (m + 1))
    (h2lo : 2 ^ m ≤ b₂) (h2hi : b₂ < 2 ^ (m + 1)) :
    Nat.log 2 (b₁ + b₂) = m + 1 := by
  apply log_two_eq_of_mem
  · rw [pow_succ]; omega
  · rw [pow_succ (2 : ℕ) (m + 1), pow_succ (2 : ℕ) m]; omega

/-- **Sharp Dyadic IP-Set Growth Ceiling.** Under the universal dyadic parity `2`-coloring
`dyadicColoring`, every set `B ⊆ {1, 2, ...}` whose finite-sums IP-set `finiteSums B` is
monochromatic satisfies `|B ∩ [1, N]| ≤ Nat.log 2 N / 2 + 1` for every `N ≥ 1`. -/
theorem dyadicColoring_finiteSums_bound {B : Set ℕ} (hBpos : IsPosIntSet B)
    (hmono : ∃ col : Bool, ∀ s ∈ finiteSums B, dyadicColoring s = col) :
    ∀ N : ℕ, 1 ≤ N → prefixCount B N ≤ Nat.log 2 N / 2 + 1 := by
  rcases hmono with ⟨col, hcol⟩
  have hsingle : ∀ b ∈ B, Nat.log 2 b % 2 = col.toNat := by
    intro b hb
    refine (dyadicColoring_eq_iff b col).mp (hcol b ?_)
    exact ⟨{b}, Finset.singleton_nonempty b,
      by simp only [Finset.coe_singleton, Set.singleton_subset_iff]; exact hb,
      by simp only [Finset.sum_singleton, id_eq]⟩
  have hinj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, Nat.log 2 b₁ = Nat.log 2 b₂ → b₁ = b₂ := by
    intro b₁ hb₁ b₂ hb₂ hlog
    by_contra hne
    let m : ℕ := Nat.log 2 b₁
    rcases log_two_bounds (hBpos b₁ hb₁) with ⟨h1lo, h1hi⟩
    rcases log_two_bounds (hBpos b₂ hb₂) with ⟨h2lo, h2hi⟩
    rw [← hlog] at h2lo h2hi
    have hsum_in : b₁ + b₂ ∈ finiteSums B := by
      refine ⟨{b₁, b₂}, Finset.insert_nonempty _ _, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hb₁
        · exact hb₂
      · rw [Finset.sum_pair hne]; rfl
    have hsum_par := (dyadicColoring_eq_iff (b₁ + b₂) col).mp (hcol (b₁ + b₂) hsum_in)
    rw [sum_same_shell_log h1lo h1hi h2lo h2hi] at hsum_par
    have hb₁_par := hsingle b₁ hb₁
    change m % 2 = col.toNat at hb₁_par
    change (m + 1) % 2 = col.toNat at hsum_par
    omega
  intro N hN
  rw [← finCount_eq_prefixCount]
  let F : Finset ℕ := finFilter B (Finset.Icc 1 N)
  let T : Finset ℕ := (Finset.range (Nat.log 2 N + 1)).filter (fun m => m % 2 = col.toNat)
  have hmap : F.image (fun b => Nat.log 2 b) ⊆ T := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨b, hb, rfl⟩
    rcases mem_finFilter.mp hb with ⟨hI, hbB⟩
    have hbN : b ≤ N := (Finset.mem_Icc.mp hI).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hbN)), hsingle b hbB⟩
  have hcardF : F.card = (F.image (fun b => Nat.log 2 b)).card :=
    (Finset.card_image_of_injOn fun x hx y hy hxy =>
      hinj x (mem_finFilter.mp hx).2 y (mem_finFilter.mp hy).2 hxy).symm
  have hcardT : T.card ≤ Nat.log 2 N / 2 + 1 := by
    let half : Finset ℕ := Finset.range (Nat.log 2 N / 2 + 1)
    have hsub : T ⊆ half.image (fun j => 2 * j + col.toNat) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hr, hpar⟩
      have hml : m ≤ Nat.log 2 N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      refine Finset.mem_image.mpr ⟨m / 2, Finset.mem_range.mpr (by omega), by omega⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (Finset.card_range _).le)
  change F.card ≤ Nat.log 2 N / 2 + 1
  rw [hcardF]
  exact (Finset.card_le_card hmap).trans hcardT

/-- **Exact Attainment of the Dyadic IP-Set Ceiling.** The infinite set `B = {4 ^ j : j ∈ ℕ}` of
positive integers has `finiteSums B` monochromatic under `dyadicColoring` and attains
`|B ∩ [1, N]| = Nat.log 2 N / 2 + 1` for every `N ≥ 1`. -/
theorem dyadicColoring_finiteSums_sharp :
    let B : Set ℕ := Set.range (fun j : ℕ => 4 ^ j)
    IsPosIntSet B ∧
      B.Infinite ∧
      (∀ s ∈ finiteSums B, dyadicColoring s = false) ∧
      ∀ N : ℕ, 1 ≤ N → prefixCount B N = Nat.log 2 N / 2 + 1 := by
  intro B
  have hpow4 : ∀ j : ℕ, (4 : ℕ) ^ j = 2 ^ (2 * j) := by
    intro j
    rw [pow_mul]
    norm_num
  have hgeom : ∀ K : ℕ, ∑ j ∈ Finset.range (K + 1), (4 : ℕ) ^ j < 2 * 4 ^ K := by
    intro K
    induction K with
    | zero => norm_num
    | succ u ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hBpos : IsPosIntSet B := by
    rintro _ ⟨j, rfl⟩
    exact Nat.one_le_pow j 4 (by omega)
  have hBinf : B.Infinite :=
    Set.infinite_range_of_injective (Nat.pow_right_injective (by omega : 2 ≤ 4))
  have hmono : ∀ s ∈ finiteSums B, dyadicColoring s = false := by
    rintro s ⟨F, hFne, hFB, rfl⟩
    let jOf : ℕ → ℕ := fun x => Nat.log 2 x / 2
    have hx_eq : ∀ x ∈ F, x = 4 ^ jOf x := by
      intro x hx
      rcases hFB hx with ⟨j, rfl⟩
      dsimp only [jOf]
      rw [hpow4 j, Nat.log_pow (by omega : 1 < 2), Nat.mul_div_right j (by omega : 0 < 2),
        ← hpow4 j]
    let J : Finset ℕ := F.image jOf
    have hJne : J.Nonempty := hFne.image jOf
    let K : ℕ := J.max' hJne
    have hKF : 4 ^ K ∈ F := by
      rcases Finset.mem_image.mp (J.max'_mem hJne) with ⟨x, hxF, hxK⟩
      have hxeq := hx_eq x hxF
      rw [hxK] at hxeq
      rwa [← hxeq]
    have hsum_lo : 2 ^ (2 * K) ≤ F.sum id := by
      rw [← hpow4 K]
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hKF
    have hsum_hi : F.sum id < 2 ^ (2 * K + 1) := by
      have hFsub : F ⊆ (Finset.range (K + 1)).image (fun j => 4 ^ j) := by
        intro x hx
        refine Finset.mem_image.mpr ⟨jOf x, Finset.mem_range.mpr ?_, (hx_eq x hx).symm⟩
        exact Nat.lt_succ_of_le (J.le_max' (jOf x) (Finset.mem_image_of_mem jOf hx))
      have hle : F.sum id ≤ ((Finset.range (K + 1)).image (fun j => 4 ^ j)).sum id :=
        Finset.sum_le_sum_of_subset hFsub
      have himg : ((Finset.range (K + 1)).image (fun j => 4 ^ j)).sum id =
          ∑ j ∈ Finset.range (K + 1), (4 : ℕ) ^ j :=
        Finset.sum_image fun j₁ _ j₂ _ h => Nat.pow_right_injective (by omega : 2 ≤ 4) h
      rw [himg] at hle
      have hlt := lt_of_le_of_lt hle (hgeom K)
      rw [pow_succ', ← hpow4 K]
      exact hlt
    rw [dyadicColoring_eq_iff, log_two_eq_of_mem hsum_lo hsum_hi, Bool.toNat_false]
    omega
  refine ⟨hBpos, hBinf, hmono, fun N hN => ?_⟩
  let S : Finset ℕ := (Finset.range (Nat.log 2 N / 2 + 1)).image (fun j => 4 ^ j)
  have hSeq : (S : Set ℕ) = B ∩ Set.Icc 1 N := by
    ext x
    simp only [S, Finset.mem_coe, Finset.mem_image, Finset.mem_range, B, Set.mem_inter_iff,
      Set.mem_range, Set.mem_Icc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨j, rfl⟩, Nat.one_le_pow j 4 (by omega), ?_⟩
      rw [hpow4 j]
      have h2j : 2 * j ≤ Nat.log 2 N := by omega
      exact (Nat.pow_le_pow_right (by omega) h2j).trans (log_two_bounds hN).1
    · rintro ⟨⟨j, rfl⟩, _, hxN⟩
      refine ⟨j, ?_, rfl⟩
      rw [hpow4 j] at hxN
      have h2j : 2 * j ≤ Nat.log 2 N := by
        have h1 : Nat.log 2 (2 ^ (2 * j)) ≤ Nat.log 2 N := Nat.log_mono_right hxN
        rwa [Nat.log_pow (by omega : 1 < 2)] at h1
      omega
  unfold prefixCount
  rw [← hSeq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (Nat.pow_right_injective (by omega : 2 ≤ 4)),
    Finset.card_range]

/-- **Dyadic Growth Ceiling for Monochromatic Distinct-Pair and Symmetric Self-Sumsets.** Under
`dyadicColoring`, for every set `B ⊆ {1, 2, ...}` with `distinctPairSums B` monochromatic (in
particular, whenever `selfSums B = B + B` is monochromatic) and every element `b₀ ∈ B`,
`|B ∩ [1, N]| ≤ b₀ * (Nat.log 2 N + 1)` holds for all `N ≥ 1`. -/
theorem dyadicColoring_distinctPairSums_bound {B : Set ℕ} (hBpos : IsPosIntSet B)
    (hmono : ∃ col : Bool, ∀ s ∈ distinctPairSums B, dyadicColoring s = col)
    {b₀ : ℕ} (hb₀ : b₀ ∈ B) :
    ∀ N : ℕ, 1 ≤ N → prefixCount B N ≤ b₀ * (Nat.log 2 N + 1) := by
  rcases hmono with ⟨col, hcol⟩
  have hb₀1 : 1 ≤ b₀ := hBpos b₀ hb₀
  have hpair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → Nat.log 2 (x + y) % 2 = col.toNat := fun x hx y hy hne =>
    (dyadicColoring_eq_iff (x + y) col).mp (hcol (x + y) ⟨x, hx, y, hy, hne, rfl⟩)
  intro N hN
  rw [← finCount_eq_prefixCount]
  let low : Finset ℕ := finFilter B (Finset.Icc 1 (min b₀ N))
  let shell : ℕ → Finset ℕ := fun m =>
    (finFilter B (Finset.Icc 1 N)).filter (fun b => b₀ < b ∧ Nat.log 2 b = m)
  have hcover : finFilter B (Finset.Icc 1 N) ⊆
      low ∪ (Finset.Icc 1 (Nat.log 2 N)).biUnion shell := by
    intro b hb
    rcases mem_finFilter.mp hb with ⟨hI, hbB⟩
    rcases Finset.mem_Icc.mp hI with ⟨hb1, hbN⟩
    rw [Finset.mem_union]
    by_cases hle : b ≤ b₀
    · exact Or.inl (mem_finFilter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, le_min hle hbN⟩, hbB⟩)
    · right
      have hgt : b₀ < b := not_le.mp hle
      have hb2 : 2 ≤ b := by omega
      have hm1 : 1 ≤ Nat.log 2 b := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 1 ≤ b)
      have hmN : Nat.log 2 b ≤ Nat.log 2 N := Nat.log_mono_right hbN
      exact Finset.mem_biUnion.mpr ⟨Nat.log 2 b, Finset.mem_Icc.mpr ⟨hm1, hmN⟩,
        Finset.mem_filter.mpr ⟨hb, hgt, rfl⟩⟩
  have hlow_card : low.card ≤ b₀ :=
    (finCount_le_card B (Finset.Icc 1 (min b₀ N))).trans
      (by simp only [Nat.card_Icc]; omega)
  have hshell_card : ∀ m ∈ Finset.Icc 1 (Nat.log 2 N), (shell m).card ≤ b₀ := by
    intro m _
    by_cases hpar : m % 2 = col.toNat
    · have hle1 : (shell m).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy => ?_
        by_contra hne
        rcases Finset.mem_filter.mp hx with ⟨hxF, _, hxlog⟩
        rcases Finset.mem_filter.mp hy with ⟨hyF, _, hylog⟩
        have hxB : x ∈ B := (mem_finFilter.mp hxF).2
        have hyB : y ∈ B := (mem_finFilter.mp hyF).2
        rcases log_two_bounds (hBpos x hxB) with ⟨hx1, hx2⟩
        rcases log_two_bounds (hBpos y hyB) with ⟨hy1, hy2⟩
        rw [hxlog] at hx1 hx2
        rw [hylog] at hy1 hy2
        have hp := hpair x hxB y hyB hne
        rw [sum_same_shell_log hx1 hx2 hy1 hy2] at hp
        omega
      omega
    · have hsub : shell m ⊆ Finset.Ico (2 ^ (m + 1) - b₀) (2 ^ (m + 1)) := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbF, hbgt, hblog⟩
        have hbB : b ∈ B := (mem_finFilter.mp hbF).2
        rcases log_two_bounds (hBpos b hbB) with ⟨hblo, hbhi⟩
        rw [hblog] at hblo hbhi
        refine Finset.mem_Ico.mpr ⟨?_, hbhi⟩
        by_contra hlt
        have hsum_hi : b + b₀ < 2 ^ (m + 1) := by omega
        have hsum_lo : 2 ^ m ≤ b + b₀ := by omega
        have hp := hpair b hbB b₀ hb₀ (by omega)
        rw [log_two_eq_of_mem hsum_lo hsum_hi] at hp
        exact hpar hp
      exact (Finset.card_le_card hsub).trans (by simp only [Nat.card_Ico]; omega)
  have htot : finCount B (Finset.Icc 1 N) ≤
      low.card + ∑ m ∈ Finset.Icc 1 (Nat.log 2 N), (shell m).card :=
    ((Finset.card_le_card hcover).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hsum_le : ∑ m ∈ Finset.Icc 1 (Nat.log 2 N), (shell m).card ≤ Nat.log 2 N * b₀ := by
    refine (Finset.sum_le_sum hshell_card).trans ?_
    simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    exact Nat.mul_le_mul_right b₀ (by omega)
  have hrhs : b₀ + Nat.log 2 N * b₀ = b₀ * (Nat.log 2 N + 1) := by ring
  omega

/-- **Logarithmic Self-Sumset Witness and Symmetric-vs-Asymmetric Separation.**
1. The infinite set `B = {2 ^ (2 * j + 3) - 1 : j ∈ ℕ}` of positive integers has its full symmetric
   sumset `selfSums B = B + B` monochromatic under `dyadicColoring` and satisfies
   `|B ∩ [1, N]| = (Nat.log 2 (N + 1) - 1) / 2` for every `N ≥ 7`.
2. For `H = Nat.sqrt`, `dyadicColoring` forces `|B ∩ [1, N]| < Nat.sqrt N` eventually for every
   infinite `B ⊆ {1, 2, ...}` with `distinctPairSums B` (hence a fortiori `selfSums B`)
   monochromatic, whereas no finite coloring `c : ℕ → Fin r` (`r ≥ 2`) achieves the corresponding
   eventual bound on asymmetric monochromatic sumsets `B_0 + ... + B_{k-1}` (`k ≥ 2`). -/
theorem dyadicColoring_selfSums_sharp :
    (let B : Set ℕ := Set.range (fun j : ℕ => 2 ^ (2 * j + 3) - 1);
      IsPosIntSet B ∧
        B.Infinite ∧
        (∀ s ∈ selfSums B, dyadicColoring s = true) ∧
        ∀ N : ℕ, 7 ≤ N → prefixCount B N = (Nat.log 2 (N + 1) - 1) / 2) ∧
    ((∀ B : Set ℕ, IsPosIntSet B → B.Infinite →
        (∃ col : Bool, ∀ s ∈ distinctPairSums B, dyadicColoring s = col) →
        ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → prefixCount B N < Nat.sqrt N) ∧
      ∀ r k : ℕ, 2 ≤ r → 2 ≤ k → ¬ HasEventualColoringBound r k Nat.sqrt) := by
  let f : ℕ → ℕ := fun j => 2 ^ (2 * j + 3) - 1
  have hf_ge8 : ∀ j : ℕ, 8 ≤ 2 ^ (2 * j + 3) := fun j => by
    have : 2 ^ 3 ≤ 2 ^ (2 * j + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    norm_num at this
    exact this
  have hf_strict : StrictMono f := by
    intro j₁ j₂ hj
    dsimp only [f]
    have hlt : 2 ^ (2 * j₁ + 3) < 2 ^ (2 * j₂ + 3) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    have := hf_ge8 j₁
    omega
  have hpart1 :
      let B : Set ℕ := Set.range f
      IsPosIntSet B ∧ B.Infinite ∧
        (∀ s ∈ selfSums B, dyadicColoring s = true) ∧
        ∀ N : ℕ, 7 ≤ N → prefixCount B N = (Nat.log 2 (N + 1) - 1) / 2 := by
    refine ⟨?_, Set.infinite_range_of_injective hf_strict.injective, ?_, ?_⟩
    · rintro _ ⟨j, rfl⟩
      dsimp only [f]; have := hf_ge8 j; omega
    · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      dsimp only [f]
      let m : ℕ := max i j
      have hi : 8 ≤ 2 ^ (2 * i + 3) := hf_ge8 i
      have hj : 8 ≤ 2 ^ (2 * j + 3) := hf_ge8 j
      have him : 2 ^ (2 * i + 3) ≤ 2 ^ (2 * m + 3) :=
        Nat.pow_le_pow_right (by omega) (by have : i ≤ m := le_max_left i j; omega)
      have hjm : 2 ^ (2 * j + 3) ≤ 2 ^ (2 * m + 3) :=
        Nat.pow_le_pow_right (by omega) (by have : j ≤ m := le_max_right i j; omega)
      have hlo : 2 ^ (2 * m + 3) ≤ (2 ^ (2 * i + 3) - 1) + (2 ^ (2 * j + 3) - 1) := by
        rcases max_cases i j with ⟨hm, _⟩ | ⟨hm, _⟩
        · have heq : m = i := hm; rw [heq]; omega
        · have heq : m = j := hm; rw [heq]; omega
      have hhi : (2 ^ (2 * i + 3) - 1) + (2 ^ (2 * j + 3) - 1) < 2 ^ (2 * m + 4) := by
        have hstep : 2 ^ (2 * m + 4) = 2 * 2 ^ (2 * m + 3) := pow_succ' 2 (2 * m + 3)
        omega
      rw [dyadicColoring_eq_iff, log_two_eq_of_mem hlo hhi, Bool.toNat_true]
      omega
    · intro N hN
      let K : ℕ := (Nat.log 2 (N + 1) - 1) / 2
      have hlog3 : 3 ≤ Nat.log 2 (N + 1) :=
        Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 3 ≤ N + 1)
      let S : Finset ℕ := (Finset.range K).image f
      have hSeq : (S : Set ℕ) = Set.range f ∩ Set.Icc 1 N := by
        ext x
        simp only [S, Finset.mem_coe, Finset.mem_image, Finset.mem_range, Set.mem_inter_iff,
          Set.mem_range, Set.mem_Icc]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hg := hf_ge8 j
          refine ⟨⟨j, rfl⟩, by dsimp only [f]; omega, ?_⟩
          have h2j : 2 * j + 3 ≤ Nat.log 2 (N + 1) := by dsimp only [K] at hj; omega
          have hpow : 2 ^ (2 * j + 3) ≤ N + 1 :=
            (Nat.pow_le_pow_right (by omega) h2j).trans (log_two_bounds (by omega)).1
          dsimp only [f]; omega
        · rintro ⟨⟨j, rfl⟩, _, hxN⟩
          refine ⟨j, ?_, rfl⟩
          have hg := hf_ge8 j
          have hpow : 2 ^ (2 * j + 3) ≤ N + 1 := by dsimp only [f] at hxN; omega
          have h2j : 2 * j + 3 ≤ Nat.log 2 (N + 1) := by
            have h1 : Nat.log 2 (2 ^ (2 * j + 3)) ≤ Nat.log 2 (N + 1) := Nat.log_mono_right hpow
            rwa [Nat.log_pow (by omega : 1 < 2)] at h1
          dsimp only [K]; omega
      unfold prefixCount
      rw [← hSeq, Set.ncard_coe_finset, Finset.card_image_of_injective _ hf_strict.injective,
        Finset.card_range]
  have hlog_sub : ∀ k : ℕ, 8 * (k + 1) < 2 ^ (k + 7) := by
    intro k
    induction k with
    | zero => norm_num
    | succ u ih =>
      have hstep : 2 ^ (u + 1 + 7) = 2 * 2 ^ (u + 7) := pow_succ' 2 (u + 7)
      have hge : 128 ≤ 2 ^ (u + 7) := by
        have : 2 ^ 7 ≤ 2 ^ (u + 7) := Nat.pow_le_pow_right (by omega) (by omega)
        norm_num at this; exact this
      omega
  have hpart2 : ∀ B : Set ℕ, IsPosIntSet B → B.Infinite →
      (∃ col : Bool, ∀ s ∈ distinctPairSums B, dyadicColoring s = col) →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → prefixCount B N < Nat.sqrt N := by
    intro B hBpos hBinf hmono
    rcases hBinf.nonempty with ⟨b₀, hb₀⟩
    have hb₀1 : 1 ≤ b₀ := hBpos b₀ hb₀
    let m₀ : ℕ := 4 * (b₀ + 14)
    let N₀ : ℕ := 2 ^ m₀
    have hN₀1 : 1 ≤ N₀ := Nat.one_le_pow m₀ 2 (by omega)
    refine ⟨N₀, hN₀1, fun N hN => ?_⟩
    have hbound := dyadicColoring_distinctPairSums_bound hBpos hmono hb₀ N (hN₀1.trans hN)
    let L : ℕ := Nat.log 2 N
    have hm₀L : m₀ ≤ L := by
      have h1 : Nat.log 2 N₀ ≤ Nat.log 2 N := Nat.log_mono_right hN
      rwa [Nat.log_pow (by omega : 1 < 2)] at h1
    let h : ℕ := L / 2
    have hh_ge : 2 * (b₀ + 14) ≤ h := by dsimp only [h, m₀] at hm₀L ⊢; omega
    have hsq_ge : 2 ^ h ≤ Nat.sqrt N := by
      refine Nat.le_sqrt.mpr ?_
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by omega) (by dsimp only [h]; omega)).trans
        (log_two_bounds (hN₀1.trans hN)).1
    have hlt_pow : b₀ * (L + 1) < 2 ^ h := by
      have hA : b₀ ≤ 2 ^ (h / 2) :=
        (nat_le_pow_self (by omega : 2 ≤ 2) b₀).trans
          (Nat.pow_le_pow_right (by omega) (by omega : b₀ ≤ h / 2))
      have hB : L + 1 < 2 ^ (h - h / 2) := by
        have hw : 15 ≤ h - h / 2 := by omega
        have hsub := hlog_sub (h - h / 2 - 7)
        have heq : h - h / 2 - 7 + 7 = h - h / 2 := by omega
        rw [heq] at hsub
        have hLle : L + 1 ≤ 8 * (h - h / 2 - 7 + 1) := by dsimp only [h] at hw ⊢; omega
        exact lt_of_le_of_lt hLle hsub
      have hsplit : 2 ^ h = 2 ^ (h / 2) * 2 ^ (h - h / 2) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self h 2)]
      rw [hsplit]
      exact Nat.mul_lt_mul_of_le_of_lt hA hB (Nat.pow_pos (by omega))
    exact lt_of_le_of_lt hbound (lt_of_lt_of_le hlt_pow hsq_ge)
  exact ⟨hpart1, hpart2, (three_phase_separation.1).2.1⟩

end Arxiv260607310

end
