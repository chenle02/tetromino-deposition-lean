/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.LiftCoupling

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

lemma insert_cost {m : ℤ} (hc : MarkedClocks α ρ frames flags) (ht : t+s+l = T)
    (h₁ : tiltLoss v a d ((m:ℝ)+k) w ≤ h)
    (h₂ : tiltLoss v a d ((m:ℝ)-k) w ≤ h)
    (hl : uniformLinks ρ d v a w h e Y) (hy : 0 ≤ Y) :
    WithinCost (ρ.prod (ρ.prod ρ)) (Y+Y) (fun p =>
      insertSuccess p.1 p.2.1 p.2.2 t s d T k m v w h e) := by
  have ha := expand_mp hc t s d m
  have hb := slide_mp hc t s k
  have hp : MeasurePreserving Prod.fst (ρ.prod (ρ.prod ρ)) ρ := measurePreserving_fst
  have hu := (film_score_ae hc (T+(d+d)) w).comp_quasiMeasurePreserving ha.quasiMeasurePreserving
  have hv := (film_score_ae hc T w).comp_quasiMeasurePreserving
    (hb.comp hp).quasiMeasurePreserving
  have hr := film_ready hc
  have hs := Measure.ae_ae_of_ae_prod (ha.quasiMeasurePreserving.ae hr)
  have hg : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have hj : MeasurePreserving Prod.snd (ρ.prod ρ) ρ := measurePreserving_snd
  rw [← zero_add (Y+Y)]
  refine cost_sections ?_ (within_ae le_rfl (hb.quasiMeasurePreserving.ae hr))
    (add_nonneg hy hy) ?_
  · simp only [insertSuccess,not_le]
    exact nullMeasurableSet_lt hu ((hv.add aemeasurable_const).sub aemeasurable_const)
  filter_upwards [hs] with f hf
  intro hf'
  obtain ⟨x,y,z,u,hx,hy',he⟩ := insert_test ht hf' h₁ h₂ e
  apply (((hl x y hx).pull hg).both ((hl z u hy').pull hj)).mp
  filter_upwards [hf,hg.quasiMeasurePreserving.ae hr,hj.quasiMeasurePreserving.ae hr]
    with p hh hp' hp''
  exact fun h => he p.1 p.2 hp' hp'' hh h.1 h.2

end Chord

end TetrominoDeposition.Cell
