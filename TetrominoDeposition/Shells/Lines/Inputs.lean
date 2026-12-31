/-
Le Chen. The cost estimates for finitely many slabs and centres in one strip, as one
measurable event of the clocks of the strip. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.CostsTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ)
open Diameter (Region)
open Variables (Scales Shape)
open Interior (CostComparison)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → AxisZ}

theorem local_mono {Q R : Region} {E : AxisZ → Prop} (h : Q.Local E) (h₁ : R.lo ≤ Q.lo)
    (h₂ : Q.hi ≤ R.hi) (h₃ : Q.sites ⊆ R.sites) : R.Local E :=
  fun X Y hx hy he => h X Y hx hy fun t ht z hz =>
    he t ⟨h₁.trans ht.1,ht.2.trans h₂⟩ z (h₃ hz)

/-- One event for finitely many slabs [b i, b i+T i] in the strip and centres y i. -/
theorem slab_inputs {S : Scales} {v : ℝ → ℝ} {F : Shape} {ε C : ℝ} {k : ℕ}
    (h : ∀ T : ℝ, 1 ≤ T → ∀ a y u : ℝ, 1 ≤ u →
      ∃ A : Set AxisZ, MeasurableSet A ∧
        (Region.mk a (a+T) univ).Local (fun X => X ∈ A) ∧
        P.real {ω | f ω ∉ A} ≤ C*Real.exp (-u) ∧
        ∀ X, RegularAxis X → (∀ z, ¬ Launch X a z ∧ ¬ Launch X (a+T) z) → X ∈ A →
          CostComparison S (v 0) F ε C k a T y u X)
    {ι : Type*} [Fintype ι] (b T y : ι → ℝ) {lo hi u : ℝ} (hT : ∀ i, 1 ≤ T i) (hu : 1 ≤ u)
    (hlo : ∀ i, lo ≤ b i) (hhi : ∀ i, b i+T i ≤ hi) :
    ∃ A : Set AxisZ, MeasurableSet A ∧ (Region.mk lo hi univ).Local (fun X => X ∈ A) ∧
      P.real {ω | f ω ∉ A} ≤ Fintype.card ι*(C*Real.exp (-u)) ∧
      ∀ X, RegularAxis X → (∀ i, ∀ z, ¬ Launch X (b i) z ∧ ¬ Launch X (b i+T i) z) → X ∈ A →
        ∀ i, CostComparison S (v 0) F ε C k (b i) (T i) (y i) u X := by
  choose A hA hl hp hc using fun i => h (T i) (hT i) (b i) (y i) u hu
  refine ⟨⋂ i, A i,MeasurableSet.iInter hA,?_,?_,fun X hx hq hX i =>
    hc i X hx (hq i) (mem_iInter.mp hX i)⟩
  · intro X Y hx hy he
    simp only [mem_iInter,eq_iff_iff]
    exact forall_congr' fun i => Iff.of_eq
      (local_mono (R := Region.mk lo hi univ) (hl i) (hlo i) (hhi i) subset_rfl X Y hx hy he)
  · have hs : {ω | f ω ∉ ⋂ i, A i} = ⋃ i, {ω | f ω ∉ A i} := by
      ext ω; simp
    rw [hs]
    calc P.real (⋃ i, {ω | f ω ∉ A i}) ≤ ∑ i, P.real {ω | f ω ∉ A i} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : ι, C*Real.exp (-u) := Finset.sum_le_sum fun i _ => hp i
      _ = _ := by simp

/-- The parameter of the estimates for n events and a total failure of at most η. It grows
as the logarithm of n. -/
theorem parameter {C η : ℝ} (hC : 0 < C) (hη : 0 < η) (n : ℕ) {u : ℝ}
    (hu : Real.log (n*C/η) ≤ u) : n*(C*Real.exp (-u)) ≤ η := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using hη.le
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h := (Real.log_le_iff_le_exp (by positivity)).mp hu
  rw [Real.exp_neg]
  rw [div_le_iff₀ hη] at h
  have he := Real.exp_pos u
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ he]
  linarith

end TetrominoDeposition.Shells.Lines
