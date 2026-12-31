/-
Le Chen. The regular event of the slab move: statement only. In a box of L sites and at
most one sticky unit of time, long runs of stays have nearly equal counts, their total spread
is of order L², and there are of order L sticky launches. The bound of the layer cost is
proved.
-/
module

public import TetrominoDeposition.Mix.ShapeMove

@[expose] public section
noncomputable section

open Finset

namespace TetrominoDeposition.Mix

open Graphical Cell

variable {ι : Type*} [Fintype ι]

/-- Spread of a run over its mean count, and zero when the mean is below the threshold r. -/
def longSpread (r : ℝ) (n : ι → ℕ) : ℝ :=
  if r ≤ runMean n then runSpread n (runMean n)/runMean n else 0

/-- The counts of a run with a mean of at least r differ from the mean by at most a quarter. -/
def EvenRun (r : ℝ) (n : ι → ℕ) : Prop :=
  r ≤ runMean n → ∀ i, |(n i:ℝ) - runMean n| ≤ runMean n/4

/-- Runs with a mean of at least r are even, their total spread is at most Λ L², and there are at
most Λ L sticky launches. -/
def RegularShape (Λ r : ℝ) (σ : Shape ι) : Prop :=
  (EvenRun r σ.1 ∧ ∀ p ∈ σ.2, EvenRun r p.2) ∧
  longSpread r σ.1 + (σ.2.map fun p => longSpread r p.2).sum ≤ Λ*(Fintype.card ι:ℝ)^2 ∧
  (σ.2.length:ℝ) ≤ Λ*Fintype.card ι

/-- **The regular event**, for every fraction. The constant Λ does not depend on the tail, and
q enters only through the threshold Λ q for a long run. -/
def RegularWindow : Prop :=
  ∃ Λ C : ℝ, 1 ≤ Λ ∧ 0 < C ∧ ∀ (L : ℕ) [NeZero L] (α : unitInterval) (h : Time) (q : ℝ),
    (α:ℝ)*h ≤ 1 → 1 ≤ q →
    ∑' σ : Shape (ZMod L), {σ | ¬ RegularShape Λ (Λ*q) σ}.indicator (shapeMass α h) σ ≤
      C*((L:ℝ)^2*Real.exp (-q) + Real.exp (-(L:ℝ)))

/-- The layers taken from a run: none from a short one, at most 2 a ν from a long one. -/
def FewLayers (a r : ℝ) (n : ι → ℕ) (k : ℕ) : Prop :=
  k = 0 ∨ (r ≤ runMean n ∧ (k:ℝ) ≤ 2*a*runMean n)

variable {a r Λ : ℝ} {n : ι → ℕ} {k : ℕ}

lemma FewLayers.fit (hr : 0 < r) (ha : a ≤ 1/8) (hk : FewLayers a r n k) (hn : EvenRun r n) :
    Fit n k := by
  rcases hk with h|⟨h,h'⟩
  · exact Or.inl h
  · have h₀ : 0 < runMean n := hr.trans_le h
    exact Or.inr ⟨h₀,fun i => by linarith [(abs_le.1 (hn h i)).1],by nlinarith⟩

lemma FewLayers.cost (hr : 0 < r) (ha : 0 ≤ a) (hk : FewLayers a r n k) :
    runCost n k ≤ 8*a*longSpread r n := by
  have hs : 0 ≤ runSpread n (runMean n) := by unfold runSpread; positivity
  unfold runCost longSpread
  rcases hk with rfl|⟨h,h'⟩
  · have h₁ : (0:ℝ) ≤ if r ≤ runMean n then runSpread n (runMean n)/runMean n else 0 := by
      split_ifs with h
      · exact div_nonneg hs (hr.le.trans h)
      · exact le_rfl
    simpa using mul_nonneg (by positivity : 0 ≤ 8*a) h₁
  · have h₀ : 0 < runMean n := hr.trans_le h
    rw [ite_eq_left h,div_le_iff₀ (by positivity)]
    have e : 8*a*(runSpread n (runMean n)/runMean n)*runMean n^2 =
        4*(2*a*runMean n)*runSpread n (runMean n) := by field_simp; ring
    rw [e]
    gcongr

/-- On the regular event the layer cost of the whole window is at most 8 a Λ L². -/
theorem regular_cost (hr : 0 < r) (ha : 0 ≤ a) (D : Cuts ι)
    (hs : RegularShape Λ r (n,oldRuns D)) (hk : FewLayers a r n k)
    (hD : ∀ p ∈ D, FewLayers a r p.2.1 p.2.2) :
    costs n k D ≤ 8*a*Λ*(Fintype.card ι:ℝ)^2 := by
  have h₁ : (D.map fun p => runCost p.2.1 p.2.2).sum ≤
      8*a*((oldRuns D).map fun p => longSpread r p.2).sum := by
    clear hs
    induction D with
    | nil => simp [oldRuns]
    | cons p D ih =>
      have h₂ := ih fun q hq => hD q (List.mem_cons_of_mem _ hq)
      have h₃ := (hD p List.mem_cons_self).cost hr ha
      simp only [oldRuns,List.map_cons,List.sum_cons] at h₂ ⊢
      linarith
  have h₂ := hk.cost hr ha
  have h₃ := mul_le_mul_of_nonneg_left hs.2.1 (by positivity : 0 ≤ 8*a)
  unfold costs
  dsimp only at h₃
  linarith

theorem regular_fits (hr : 0 < r) (ha : a ≤ 1/8) (D : Cuts ι)
    (hs : RegularShape Λ r (n,oldRuns D)) (hk : FewLayers a r n k)
    (hD : ∀ p ∈ D, FewLayers a r p.2.1 p.2.2) : Fits n k D :=
  ⟨hk.fit hr ha hs.1.1,fun p hp => (hD p hp).fit hr ha
    (hs.1.2 (p.1,p.2.1) (List.mem_map.2 ⟨p,hp,rfl⟩))⟩

end TetrominoDeposition.Mix
