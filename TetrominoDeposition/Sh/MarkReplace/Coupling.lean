/-
Le Chen. P:sh-chord A3, Chapter 20. Refresh both records with the same middle piece. Their
common outside clips suffice, without any independence between the two original records.
Adapted from Cell/AnyCoupling and LiftCoupling.
-/
module

public import TetrominoDeposition.Sh.MarkReplace.Sections

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkReplace

open Graphical Cell
open Cell.Chord (WithinCost within_back clipRecord recordScore)

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : Cell.Chord.TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y o κ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

lemma arbitrary_coupling (hc : Inputs μ ρ frames labels) (ht : t+s+l = T)
    (h : WithinCost (ρ.prod ρ) (Y+Y) (refreshBound t s T w c))
    {U V : Ω → Film} (hU : MeasurePreserving U P ρ) (hV : MeasurePreserving V P ρ)
    (he : ∀ᵐ ω ∂P, outsideSame t s l (U ω) (V ω)) :
    WithinCost P (8*Y) (fun ω => |filmScore T w (U ω)-filmScore T w (V ω)| ≤ 2*c) := by
  have hm := film_score_ae hc T w
  have hu := hU.prod (MeasurePreserving.id ρ)
  have hv := hV.prod (MeasurePreserving.id ρ)
  have hh := refresh_two_sided hc h
  have h₂ := (hh.pull hu).both (hh.pull hv)
  have hp : MeasurePreserving Prod.fst (P.prod ρ) P := measurePreserving_fst
  apply within_back _ hp
  · refine (h₂.relax (by linarith : 4*Y+4*Y ≤ 8*Y)).mp ?_
    have hr := (refresh_mp hc t s).quasiMeasurePreserving.ae (film_ready hc)
    filter_upwards [hp.quasiMeasurePreserving.ae he,hu.quasiMeasurePreserving.ae hr,
      hv.quasiMeasurePreserving.ae hr] with p hw h₁ h₃
    intro ⟨hx,hy⟩
    change |filmScore T w (U p.1)-filmScore T w (refresh t s (U p.1) p.2)| ≤ c at hx
    change |filmScore T w (V p.1)-filmScore T w (refresh t s (V p.1) p.2)| ≤ c at hy
    rw [refresh_equal (z₀:=p.2) ht hw h₁ h₃ w] at hx
    exact (abs_sub_le _ _ _).trans ((add_le_add hx
      ((abs_sub_comm _ _).trans_le hy)).trans_eq (two_mul _).symm)
  · simp only [not_le]
    exact nullMeasurableSet_lt aemeasurable_const
      ((show Measurable (fun x : ℝ => |x|) by fun_prop).comp_aemeasurable
        ((hm.comp_quasiMeasurePreserving hU.quasiMeasurePreserving).sub
        (hm.comp_quasiMeasurePreserving hV.quasiMeasurePreserving)))

lemma outside_same (h : clipRecord 0 t (tape f) = clipRecord 0 t (tape g))
    (h' : clipRecord (t+s) l (tape f) = clipRecord (t+s) l (tape g)) :
    outsideSame t s l f g := by
  have he : excerpt 0 t f = excerpt 0 t g := Subtype.ext h
  rw [excerpt,late_zero,excerpt,late_zero] at he
  exact ⟨he,Subtype.ext h'⟩

lemma lift_coupling (hc : Inputs μ ρ frames labels) (ht : t+s+l = T)
    (h : WithinCost (ρ.prod ρ) (Y+Y) (refreshBound t s T w c))
    {U V : Ω → Catalogue} {J K : Ω → Film}
    (hj : MeasurePreserving J P ρ) (hk : MeasurePreserving K P ρ)
    (hj' : ∀ᵐ ω ∂P, tape (J ω) = U ω) (hk' : ∀ᵐ ω ∂P, tape (K ω) = V ω)
    (he : ∀ᵐ ω ∂P, clipRecord 0 t (U ω) = clipRecord 0 t (V ω) ∧
      clipRecord (t+s) l (U ω) = clipRecord (t+s) l (V ω)) :
    WithinCost P (8*Y) (fun ω => |recordScore T w (U ω)-recordScore T w (V ω)| ≤ 2*c) := by
  have hh : ∀ᵐ ω ∂P, outsideSame t s l (J ω) (K ω) := by
    filter_upwards [hj',hk',he] with ω h₁ h₂ h₃
    rw [← h₁,← h₂] at h₃
    exact outside_same h₃.1 h₃.2
  apply (arbitrary_coupling hc ht h hj hk hh).mp
  filter_upwards [hj',hk'] with ω h₁ h₂
  rw [← h₁,← h₂]
  exact id

end TetrominoDeposition.Sh.Link.MarkReplace
