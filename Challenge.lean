module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

namespace Arxiv260607310

def IsPosIntSet (A : Set ℕ) : Prop :=
  ∀ n ∈ A, 1 ≤ n

def IsGrowthFunction (H : ℕ → ℕ) : Prop :=
  (∀ N : ℕ, 1 ≤ N → 1 ≤ H N) ∧
    (∀ M N : ℕ, 1 ≤ M → M ≤ N → H M ≤ H N) ∧
    Filter.Tendsto H Filter.atTop Filter.atTop

noncomputable def prefixCount (A : Set ℕ) (N : ℕ) : ℕ :=
  Set.ncard (A ∩ Set.Icc 1 N)

noncomputable def lowerGrowthRatio (H : ℕ → ℕ) : ENNReal :=
  Filter.liminf (fun N : ℕ => (H N : ENNReal) / (N : ENNReal)) Filter.atTop

noncomputable def upperNaturalDensity (A : Set ℕ) : ℝ :=
  Filter.limsup (fun N : ℕ => (prefixCount A N : ℝ) / (N : ℝ)) Filter.atTop

noncomputable def lowerNaturalDensity (A : Set ℕ) : ℝ :=
  Filter.liminf (fun N : ℕ => (prefixCount A N : ℝ) / (N : ℝ)) Filter.atTop

def HasNaturalDensity (A : Set ℕ) (δ : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ => (prefixCount A N : ℝ) / (N : ℝ)) Filter.atTop (nhds δ)

def IsSyndeticPos (A : Set ℕ) : Prop :=
  IsPosIntSet A ∧ ∃ G : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ g : ℕ, g ≤ G ∧ n + g ∈ A

def IsMonochromaticKFold (r k : ℕ) (c : ℕ → Fin r) (B : Fin k → Set ℕ) : Prop :=
  ∃ col : Fin r, ∀ f : Fin k → ℕ, (∀ j : Fin k, f j ∈ B j) → c (∑ j : Fin k, f j) = col

def HasEventualColoringBound (r k : ℕ) (H : ℕ → ℕ) : Prop :=
  ∃ c : ℕ → Fin r,
    ∀ B : Fin k → Set ℕ,
      (∀ j : Fin k, IsPosIntSet (B j)) →
      (∀ j : Fin k, (B j).Infinite) →
      IsMonochromaticKFold r k c B →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ j : Fin k, prefixCount (B j) N < H N

def HasEventualDensityOneBound (k : ℕ) (H : ℕ → ℕ) : Prop :=
  ∃ A : Set ℕ,
    IsPosIntSet A ∧
      lowerNaturalDensity A = 1 ∧
      ∀ B : Fin k → Set ℕ,
        (∀ j : Fin k, IsPosIntSet (B j)) →
        (∀ j : Fin k, (B j).Infinite) →
        (∀ f : Fin k → ℕ, (∀ j : Fin k, f j ∈ B j) → (∑ j : Fin k, f j) ∈ A) →
        ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ j : Fin k, prefixCount (B j) N < H N

def blockLen (r L : ℕ) : ℕ :=
  L * r ^ L

def stageReps (r L : ℕ) : ℕ :=
  r ^ (L ^ 2)

def stageLen (r L : ℕ) : ℕ :=
  stageReps r L * blockLen r L

def stageStart (r L : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico 1 L, stageLen r i

def stageOf (r n : ℕ) : ℕ :=
  Nat.rec (fun cur => cur)
    (fun _ rec cur => if n < stageStart r (cur + 1) then cur else rec (cur + 1)) (n + 1) 1

def normalWord (r n : ℕ) : ℕ :=
  let L := stageOf r n
  let off := (n - stageStart r L) % blockLen r L
  ((off / L) / r ^ (off % L)) % r

def factorialStep (N : ℕ) : ℕ :=
  Nat.rec (fun cur => Nat.factorial (cur + 1))
    (fun _ rec cur =>
      if N < Nat.factorial (cur + 2) then Nat.factorial (cur + 1) else rec (cur + 1)) N 0

def dyadicColoring (n : ℕ) : Bool :=
  Nat.testBit (Nat.log 2 n) 0

def finiteSums (B : Set ℕ) : Set ℕ :=
  {s : ℕ | ∃ F : Finset ℕ, F.Nonempty ∧ (↑F : Set ℕ) ⊆ B ∧ F.sum id = s}

def distinctPairSums (B : Set ℕ) : Set ℕ :=
  {s : ℕ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ b₁ + b₂ = s}

def selfSums (B : Set ℕ) : Set ℕ :=
  {s : ℕ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ + b₂ = s}

theorem lowerGrowthRatio_pos_iff (H : ℕ → ℕ) :
    0 < lowerGrowthRatio H ↔
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → c * (N : ℝ) ≤ (H N : ℝ) := by sorry

theorem lowerGrowthRatio_ge_one_iff (H : ℕ → ℕ) :
    1 ≤ lowerGrowthRatio H ↔
      ∀ c : ℝ, c < 1 → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → c * (N : ℝ) ≤ (H N : ℝ) := by sorry

theorem subseq_idempotent_partial_sumsets {r k : ℕ} (_hr : 1 ≤ r) (_hk : 1 ≤ k) {H : ℕ → ℕ}
    (hH : lowerGrowthRatio H = 0) (c : ℕ → Fin r) :
    ∃ col : Fin r, ∃ B : Fin k → Set ℕ,
      (∀ j : Fin k, IsPosIntSet (B j)) ∧
      Pairwise (fun j₁ j₂ : Fin k => Disjoint (B j₁) (B j₂)) ∧
      (∀ j : Fin k, (B j).Infinite) ∧
      (∀ (I : Finset (Fin k)), I.Nonempty → ∀ f : Fin k → ℕ,
        (∀ j ∈ I, f j ∈ B j) → c (∑ j ∈ I, f j) = col) ∧
      (∀ j : Fin k, {N : ℕ | 1 ≤ N ∧ H N < prefixCount (B j) N}.Infinite) := by sorry

theorem syndetic_kfold_growth_unbounded {k : ℕ} (hk : 1 ≤ k) {H : ℕ → ℕ}
    (hH : lowerGrowthRatio H = 0) {A : Set ℕ} (hA : IsSyndeticPos A) :
    ∃ B : Fin k → Set ℕ,
      (∀ j : Fin k, IsPosIntSet (B j)) ∧
      (∀ j : Fin k, (B j).Infinite) ∧
      (∀ f : Fin k → ℕ, (∀ j : Fin k, f j ∈ B j) → (∑ j : Fin k, f j) ∈ A) ∧
      (∀ j : Fin k, {N : ℕ | 1 ≤ N ∧ H N < prefixCount (B j) N}.Infinite) := by sorry

theorem normalWord_lt {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : normalWord r n < r := by sorry

theorem normalWord_cylinder_discrepancy {r m D L N : ℕ} (hr : 2 ≤ r)
    {shifts pat : Fin m → ℕ} (hinj : Function.Injective shifts)
    (hpat : ∀ u : Fin m, pat u < r) (hD : ∀ u : Fin m, shifts u ≤ D)
    (hL : max (D + 2) 4 ≤ L) (hNlo : stageStart r L ≤ N) (hNhi : N < stageStart r (L + 1)) :
    |(((Finset.range N).filter
          (fun n => ∀ u : Fin m, normalWord r (n + shifts u) = pat u)).card : ℝ) / (N : ℝ) -
        ((r : ℝ) ^ m)⁻¹| ≤ ((D : ℝ) + 2) / ((L - 1 : ℕ) : ℝ) := by sorry

theorem normalWord_cylinder_density {r m : ℕ} (hr : 2 ≤ r) {shifts pat : Fin m → ℕ}
    (hinj : Function.Injective shifts) (hpat : ∀ u : Fin m, pat u < r) :
    HasNaturalDensity
      {n : ℕ | 1 ≤ n ∧ ∀ u : Fin m, normalWord r (n + shifts u) = pat u}
      (((r : ℝ) ^ m)⁻¹) := by sorry

theorem normalWord_color_density {r a : ℕ} (hr : 2 ≤ r) (ha : a < r) :
    HasNaturalDensity {n : ℕ | 1 ≤ n ∧ normalWord r n = a} ((r : ℝ)⁻¹) ∧
      lowerNaturalDensity {n : ℕ | 1 ≤ n ∧ normalWord r n = a} = (r : ℝ)⁻¹ := by sorry

theorem normalWord_monochromatic_kfold_zero_density {r k a : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (ha : a < r) {B : Fin k → Set ℕ} (hBpos : ∀ j : Fin k, IsPosIntSet (B j))
    (hBinf : ∀ j : Fin k, (B j).Infinite)
    (hmono : ∀ f : Fin k → ℕ, (∀ j : Fin k, f j ∈ B j) → normalWord r (∑ j : Fin k, f j) = a) :
    ∀ j : Fin k, upperNaturalDensity (B j) = 0 ∧ HasNaturalDensity (B j) 0 := by sorry

theorem eventual_coloring_bound_iff {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (H : ℕ → ℕ) :
    HasEventualColoringBound r k H ↔ 0 < lowerGrowthRatio H := by sorry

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
      0 < lowerGrowthRatio H := by sorry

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
              max (Set.ncard (B ∩ Set.Icc 1 N)) (Set.ncard (C ∩ Set.Icc 1 N)) < H N) := by sorry

theorem factorialStep_no_coloring_bound :
    IsGrowthFunction factorialStep ∧
      Filter.limsup (fun N : ℕ => (factorialStep N : ℝ) / (N : ℝ)) Filter.atTop = 1 ∧
      lowerGrowthRatio factorialStep = 0 ∧
      ∀ r k : ℕ, 2 ≤ r → 2 ≤ k → ¬ HasEventualColoringBound r k factorialStep := by sorry

theorem density_one_partial_sumsets_upper_density_one {k : ℕ} (_hk : 1 ≤ k) {A : Set ℕ}
    (hApos : IsPosIntSet A) (hAdens : lowerNaturalDensity A = 1) :
    ∃ B : Fin k → Set ℕ,
      (∀ j : Fin k, B j ⊆ A) ∧
      Pairwise (fun j₁ j₂ : Fin k => Disjoint (B j₁) (B j₂)) ∧
      (∀ j : Fin k, (B j).Infinite) ∧
      (∀ (I : Finset (Fin k)), I.Nonempty → ∀ f : Fin k → ℕ,
        (∀ j ∈ I, f j ∈ B j) → (∑ j ∈ I, f j) ∈ A) ∧
      (∀ j : Fin k, upperNaturalDensity (B j) = 1) := by sorry

theorem eventual_density_one_bound_iff {k : ℕ} (hk : 2 ≤ k) (H : ℕ → ℕ) :
    HasEventualDensityOneBound k H ↔ 1 ≤ lowerGrowthRatio H := by sorry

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
      1 ≤ lowerGrowthRatio H := by sorry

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
                max (Set.ncard (B ∩ Set.Icc 1 N)) (Set.ncard (C ∩ Set.Icc 1 N)) < H N) := by sorry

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
      (∀ k : ℕ, 2 ≤ k → HasEventualDensityOneBound k (fun N => max 1 (N - Nat.sqrt N)))) := by sorry

theorem dyadicColoring_finiteSums_bound {B : Set ℕ} (hBpos : IsPosIntSet B)
    (hmono : ∃ col : Bool, ∀ s ∈ finiteSums B, dyadicColoring s = col) :
    ∀ N : ℕ, 1 ≤ N → prefixCount B N ≤ Nat.log 2 N / 2 + 1 := by sorry

theorem dyadicColoring_finiteSums_sharp :
    let B : Set ℕ := Set.range (fun j : ℕ => 4 ^ j)
    IsPosIntSet B ∧
      B.Infinite ∧
      (∀ s ∈ finiteSums B, dyadicColoring s = false) ∧
      ∀ N : ℕ, 1 ≤ N → prefixCount B N = Nat.log 2 N / 2 + 1 := by sorry

theorem dyadicColoring_distinctPairSums_bound {B : Set ℕ} (hBpos : IsPosIntSet B)
    (hmono : ∃ col : Bool, ∀ s ∈ distinctPairSums B, dyadicColoring s = col)
    {b₀ : ℕ} (hb₀ : b₀ ∈ B) :
    ∀ N : ℕ, 1 ≤ N → prefixCount B N ≤ b₀ * (Nat.log 2 N + 1) := by sorry

theorem dyadicColoring_selfSums_sharp :
    (let B : Set ℕ := Set.range (fun j : ℕ => 2 ^ (2 * j + 3) - 1);
      IsPosIntSet B ∧
        B.Infinite ∧
        (∀ s ∈ selfSums B, dyadicColoring s = true) ∧
        ∀ N : ℕ, 7 ≤ N → prefixCount B N = (Nat.log 2 (N + 1) - 1) / 2) ∧
    ((∀ B : Set ℕ, IsPosIntSet B → B.Infinite →
        (∃ col : Bool, ∀ s ∈ distinctPairSums B, dyadicColoring s = col) →
        ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → prefixCount B N < Nat.sqrt N) ∧
      ∀ r k : ℕ, 2 ≤ r → 2 ≤ k → ¬ HasEventualColoringBound r k Nat.sqrt) := by sorry

end Arxiv260607310

end
