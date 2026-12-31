/-
Le Chen. T:sh-order, I4a, following SQ1 Q4e. Pinned coordinates have mean zero.
Integrated excess. Book, Chapter 20. Adapted from Sh/Scales/PairMean.lean for the upright bar
(move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PathField

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Compare

open Graphical
open Cell (initialWindow)

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B w C c z σ D h a b : ℝ}
open Speed Ages

variable {g : ℝ → ℝ} {L A f : Time → ℝ} {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma coord_delta (V : Model.{u} g L ν) (x y : ℤ) :
    (∫ p, p (x+y) ∂ν) = (∫ p, p x ∂ν) + ∫ p, p y ∂ν := by
  have hi := V.attains.2.2.2.1
  have h := (V.attains.2.2.1 y).integral_comp (hi x).aestronglyMeasurable
  change (∫ p, repin (shift y p) x ∂ν) = _ at h
  simp only [repin,shift,zero_add] at h
  rw [integral_sub (hi _) (hi _)] at h
  linarith only [h]

lemma coord_mean (V : Model.{u} g L ν) (x : ℤ) : ∫ p, p x ∂ν = 0 := by
  have h₀ : (∫ p, p 0 ∂ν) = 0 := (integral_congr_ae V.attains.2.1).trans (by simp)
  have he (n : ℕ) : (∫ p, p n ∂ν) = n * ∫ p, p 1 ∂ν := by
    induction n with
    | zero => simpa using h₀
    | succ n ih => rw [Nat.cast_succ,coord_delta V,ih,Nat.cast_succ]; ring
  have h₁ : |∫ p, p 1 ∂ν| ≤ 0 := by
    refine ge_of_tendsto V.attains.2.2.2.2.1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have h := abs_integral_le_integral_abs (μ := ν) (f := fun p => p n / (n:ℝ))
    rw [integral_div,he,mul_div_cancel_left₀ _ hn'.ne'] at h
    simpa only [sub_zero] using h
  replace h₁ := abs_nonpos_iff.mp h₁
  cases x with
  | ofNat n => simpa [h₁] using he n
  | negSucc n =>
    have h := coord_delta V (Int.negSucc n) (↑(n+1:ℕ))
    rw [show Int.negSucc n + ↑(n+1:ℕ) = 0 by omega,h₀,he,h₁,mul_zero,add_zero] at h
    exact h.symm

def flatAt (N : Ω → Counts) (t : Time) (i : ℤ) (ω : Ω) := Upright.field N t 0 i ω
def Y (N : Ω → Counts) (t : Time) (i : ℤ) (p : Profile ℝ × Ω) :=
  run (3/4) (N p.2) full 0 p.1 t i
def U (N : Ω → Counts) (t : Time) (i : ℤ) (p : Profile ℝ × Ω) :=
  Y N t i p - flatAt N t i p.2

lemma flat_id (I : AnchorLayer.{u}) (H : Clocks P N) (t : Time) (i : ℤ) :
    IdentDistrib (flatAt N t i) (flatAt N t 0) P P := by
  have h := ((fields I H).2.1 i).comp (flat_m t 0)
  simp only [comp_def,flat,shift,zero_add] at h
  exact h

lemma data (I : Inputs.{u}) (V : Model.{u} g L ν) (H : Clocks P N) (t : Time) (i : ℤ) :
    Integrable (flatAt N t i) P ∧ (∫ ω, flatAt N t i ω ∂P) = Upright.Growth.mean P N t 0 ∧
    Integrable (Y N t i) (ν.prod P) ∧ (∫ z, Y N t i z ∂ν.prod P) = t * g 0 ∧
    Integrable (U N t i) (ν.prod P) ∧
    (∫ z, U N t i z ∂ν.prod P) = t * g 0 - Upright.Growth.mean P N t 0 := by
  have := V.attains.1
  obtain ⟨_,ht⟩ := speed_laws I
  have hf : Integrable (flatAt N t i) P := (ht Ω P N H).2.1 t 0 i
  have he : (∫ ω, flatAt N t i ω ∂P) = Upright.Growth.mean P N t 0 := (flat_id I.1 H t i).integral_eq
  have hh := (V.attains.2.2.2.1 i).comp_fst P
  obtain ⟨hi,hv⟩ := V.gain Ω P N H t i
  have hy : Integrable (Y N t i) (ν.prod P) := by
    convert hi.add hh using 1
    ext z
    simp [Y]
  have hY : (∫ z, Y N t i z ∂ν.prod P) = t * g 0 := by
    change (∫ z, Y N t i z - z.1 i ∂ν.prod P) = _ at hv
    rw [integral_sub hy hh,integral_fun_fst (fun p : Profile ℝ => p i),coord_mean V,smul_zero,sub_zero] at hv
    exact hv
  refine ⟨hf,he,hy,hY,hy.sub (hf.comp_snd ν),?_⟩
  unfold U
  rw [integral_sub hy (hf.comp_snd ν),integral_fun_snd,hY,he]
  simp

lemma mean_low (I : Inputs.{u}) (V : Model.{u} g L ν) (H : Clocks P N) (t : Time) :
    Upright.Growth.mean P N t 0 ≤ (t:ℝ) * g 0 := by
  obtain ⟨g',ht⟩ := speed_laws I
  obtain ⟨he,_,hm,_⟩ := ht Ω P N H
  rw [(V.laws _ P N H).1] at he
  subst g'
  exact hm t 0

end TetrominoDeposition.Sh.UprightScales.Compare
