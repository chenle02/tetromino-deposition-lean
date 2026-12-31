/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RefreshSymmetry

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

lemma arbitrary_coupling (hc : MarkedClocks α ρ frames flags) (ht : t+s+l = T)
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

end Chord

end TetrominoDeposition.Cell
