/-
Le Chen. Persistence of the fitted slope at deterministic ages up to a fixed multiple of the
record time. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapSlopeTimeBound
public import TetrominoDeposition.Ages.GapSlopeTimePoint
public import TetrominoDeposition.Ages.GapSlopeTimeTest
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram.GapRow

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)}
  {cap : ℝ}

lemma slope_time (Y : X.GapRow ν cap) (G : X.GapSetup ν cap) {A ε : ℝ}
    (hA : 1 ≤ A) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) (A*Y.time n),
      (ν.prod X.law).real
        {z | ε < |Y.S n (repin (X.evolve t z.1 z.2)) - Y.S n z.1|} ≤ ε := by
  let _ := G.limit.1
  let u := ε/4
  have hu : 0 < u := by unfold u; positivity
  let M := G.D*(1+G.L*A)/u
  obtain ⟨k,hk,hs⟩ := time_scale he M u
  filter_upwards [Y.point_law hk hu] with n hp
  intro t ht
  obtain ⟨i,hi,hi'⟩ := Y.time_site G hk n
  have hc := G.current_prob (Y.one n) hA ht i hu
  have hc' := G.current_prob (Y.one n) hA ht 0 hu
  have hd := hp i hi _ (G.inv.2 t ht.1).1
  have hd' := hp i hi Prod.fst measurePreserving_fst.hasLaw
  have h₁ := (measureReal_union_le _ _).trans (add_le_add hc hc')
  have h₂ := (measureReal_union_le _ _).trans (add_le_add hd hd')
  refine le_trans ?_ ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq
    (show u+u+(u+u) = ε by unfold u; ring)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have hz : ∀ᵐ z ∂ν.prod X.law, z.1 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae G.limit.2.1
  filter_upwards [hz] with z hz' h
  by_contra hbad
  simp only [mem_union,mem_ofPred_eq,not_or,not_le,not_lt] at hbad
  exact not_lt_of_ge (Y.time_test (G.B_pos (Y.one n)) he hk hs hi' hz'
    hbad.1.1.le hbad.1.2.le hbad.2.1 hbad.2.2) h

end TetrominoDeposition.Ages.Diagram.GapRow
