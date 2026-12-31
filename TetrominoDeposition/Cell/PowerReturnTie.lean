/-
Le Chen. The tie. For finitely many weights p_z the largest p_z e^(θz) over the
scores below μ and over the others are continuous in θ. If the others win at some t, then
either they win at θ = 0 or two scores on the two sides of μ are tied for the maximum at some
θ in [0, t]. Real analysis only; it replaces the tilted law of the book, Chapter 15.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section
noncomputable section

open Set
open scoped NNReal

namespace TetrominoDeposition.Cell

namespace Return

/-- The score z has the largest tilted weight at θ among the scores 0, …, M. -/
def Tops (M : ℕ) (p : ℕ → ℝ) (θ : ℝ) (z : ℕ) : Prop :=
  z ≤ M ∧ 0 < p z ∧ ∀ u ≤ M, p u * Real.exp (θ * u) ≤ p z * Real.exp (θ * z)

/-- A positive finite maximum is attained. -/
lemma sup_attained {T : Finset ℕ} {f : ℕ → ℝ≥0} (h : 0 < T.sup f) :
    ∃ z ∈ T, T.sup f = f z := by
  refine Finset.exists_mem_eq_sup T (Finset.ne_empty_iff_nonempty.1 fun he => ?_) f
  rw [he, Finset.sup_empty] at h
  exact lt_irrefl _ h

/-- The two maxima: at some θ either θ = 0 and a score at or above μ is a top, or
there are tops on both sides of μ. -/
theorem tie_exists {M : ℕ} {p : ℕ → ℝ} (hp : ∀ z, 0 ≤ p z) (hp1 : ∀ z, p z ≤ 1) {μ t : ℝ}
    (ht : 0 ≤ t) (hz : ∃ z ≤ M, Real.exp (t * μ) < p z * Real.exp (t * z)) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ t ∧ ∃ hi : ℕ, μ ≤ hi ∧ Tops M p θ hi ∧
      (θ = 0 ∨ ∃ lo : ℕ, (lo:ℝ) < μ ∧ Tops M p θ lo) := by
  classical
  obtain ⟨z₀,hz₀,hz₀'⟩ := hz
  have hpz : 0 < p z₀ := by
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (Real.exp_pos (t * z₀)).le
    linarith [Real.exp_pos (t * μ)]
  let f : ℕ → ℝ → ℝ≥0 := fun z θ => ⟨p z * Real.exp (θ * z),mul_nonneg (hp z) (Real.exp_pos _).le⟩
  have hf : ∀ z, Continuous (f z) := fun z => by
    have c : Continuous fun θ : ℝ => p z * Real.exp (θ * z) := by fun_prop
    have e : f z = fun θ => Real.toNNReal (p z * Real.exp (θ * z)) := by
      funext θ
      exact (Real.toNNReal_of_nonneg (mul_nonneg (hp z) (Real.exp_pos _).le)).symm
    rw [e]
    exact continuous_real_toNNReal.comp c
  let H := (Finset.range (M+1)).filter fun z : ℕ => μ ≤ z
  let K := (Finset.range (M+1)).filter fun z : ℕ => (z:ℝ) < μ
  have memH : ∀ z : ℕ, z ∈ H ↔ z ≤ M ∧ μ ≤ z := fun z => by simp [H]
  have memK : ∀ z : ℕ, z ∈ K ↔ z ≤ M ∧ (z:ℝ) < μ := fun z => by simp [K]
  let high : ℝ → ℝ≥0 := fun θ => H.sup fun z => f z θ
  let low : ℝ → ℝ≥0 := fun θ => K.sup fun z => f z θ
  have chigh : Continuous high := Continuous.finset_sup_apply fun z _ => hf z
  have clow : Continuous low := Continuous.finset_sup_apply fun z _ => hf z
  -- every weight is below one of the maxima
  have under : ∀ θ, ∀ u ≤ M, f u θ ≤ max (low θ) (high θ) := fun θ u hu => by
    rcases lt_or_ge (u:ℝ) μ with h | h
    · exact le_max_of_le_left (Finset.le_sup (f := fun z => f z θ) ((memK u).2 ⟨hu,h⟩))
    · exact le_max_of_le_right (Finset.le_sup (f := fun z => f z θ) ((memH u).2 ⟨hu,h⟩))
  have fpos : ∀ θ, 0 < f z₀ θ := fun θ => mul_pos hpz (Real.exp_pos _)
  -- an attained value that dominates both maxima is a top
  have top : ∀ θ, ∀ z ≤ M, max (low θ) (high θ) ≤ f z θ → Tops M p θ z := fun θ z hzM hm => by
    refine ⟨hzM,?_,fun u hu => ?_⟩
    · have h0 : 0 < p z * Real.exp (θ * z) := (fpos θ).trans_le ((under θ z₀ hz₀).trans hm)
      exact pos_of_mul_pos_left h0 (Real.exp_pos _).le
    · exact (under θ u hu).trans hm
  by_cases h0 : low 0 ≤ high 0
  · have hpos : 0 < high 0 := (fpos 0).trans_le ((under 0 z₀ hz₀).trans (max_le h0 le_rfl))
    obtain ⟨hi,hiH,he⟩ := sup_attained hpos
    obtain ⟨h1,h2⟩ := (memH hi).1 hiH
    exact ⟨0,le_rfl,ht,hi,h2,top 0 hi h1 ((max_le h0 le_rfl).trans he.le),Or.inl rfl⟩
  · have h1 : low t ≤ high t := by
      have small : ∀ z : ℕ, (z:ℝ) < μ → f z t < f z₀ t := fun z hzμ => by
        change p z * Real.exp (t * z) < p z₀ * Real.exp (t * z₀)
        refine lt_of_le_of_lt ?_ hz₀'
        calc p z * Real.exp (t * z) ≤ 1 * Real.exp (t * μ) :=
              mul_le_mul (hp1 z) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hzμ.le ht))
                (Real.exp_pos _).le zero_le_one
          _ = Real.exp (t * μ) := one_mul _
      have hz₀H : z₀ ∈ H := (memH z₀).2 ⟨hz₀,not_lt.1 fun h => lt_irrefl _ (small z₀ h)⟩
      refine Finset.sup_le fun z hzK => ((small z ((memK z).1 hzK).2).le).trans ?_
      exact Finset.le_sup (f := fun z => f z t) hz₀H
    obtain ⟨θ,⟨hθ0,hθt⟩,he⟩ := isPreconnected_Icc.intermediate_value₂ (left_mem_Icc.2 ht)
      (right_mem_Icc.2 ht) chigh.continuousOn clow.continuousOn (not_le.1 h0).le h1
    have hpos : 0 < high θ :=
      (fpos θ).trans_le ((under θ z₀ hz₀).trans (max_le he.symm.le le_rfl))
    obtain ⟨hi,hiH,ehi⟩ := sup_attained hpos
    obtain ⟨lo,loK,elo⟩ := sup_attained (show 0 < low θ from he ▸ hpos)
    obtain ⟨a₁,a₂⟩ := (memH hi).1 hiH
    obtain ⟨b₁,b₂⟩ := (memK lo).1 loK
    exact ⟨θ,hθ0,hθt,hi,a₂,top θ hi a₁ ((max_le he.symm.le le_rfl).trans ehi.le),
      Or.inr ⟨lo,b₂,top θ lo b₁ ((max_le le_rfl he.le).trans elo.le)⟩⟩

end Return

end TetrominoDeposition.Cell
