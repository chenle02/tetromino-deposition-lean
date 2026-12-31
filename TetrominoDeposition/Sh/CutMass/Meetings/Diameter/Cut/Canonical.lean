/- Le Chen. IV.3. Square decisions pay one for every step. Adapted from this repository's
Shells/Diameter. Source modules: BinsCanonical. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Excess
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Gain.Read
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Ramp.Cut

open Shells hiding Scores Contender Maximum Attained
open Cell (AxisZ)
open Shells.Variables (Scales)
open Anchor (pay)
open Refill (cost)
open Shells.Diameter (Layout Region ClockLaw panel slab panel_duration)

universe u

open Graphical (Time Counts Clocks)
open Anchor (path pre axis)

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : ℝ → ℝ} {v C c t₀ z u : ℝ} {t : Time}

/-- A realized square path gives a lower bound on the best word at
its exact endpoints. On this half the other stored film is unused. -/
lemma into_excess {n : Counts} (hn : Graphical.good n) (h : Cell.RecordZ)
    (hB : 0 < B t)
    (hE : Excess (B t) v (B t ^ 2) (-(t:ℝ)) t z u
      (h, Cell.storeField (Cell.fieldOf n full))) :
    inverseExcess n t (siteWindow z (B t ^ 2)) v (B t) u := by
  obtain ⟨p,hp,hz,hu⟩ := hE
  have hd : p.duration = t := Diameter.panel_duration hp
  have hp' : path n (pre t) (pre 0) p := by
    rw [panel,neg_add_cancel] at hp
    rw [path,pre,pre,NNReal.coe_zero,neg_zero]
    refine Diameter.splice_persist hp ?_
    intro r _ hr w
    have hk : ¬ 0 < r := not_lt.mpr (Prod.Lex.monotone_fst _ _ hr)
    simp only [Launch,ite_eq_right hk]
    rfl
  have hv : pay p ∈ valuesAt 1 n full 0 t p.finish p.start :=
    ⟨p.word,(Anchor.moves_iff hn zero_le).mpr ⟨p,hp',rfl,rfl,rfl,rfl⟩⟩
  have hn' : best 1 n full 0 t p.finish p.start ≠ ⊥ := by
    intro hbot
    rw [best_bot.mp hbot] at hv
    exact hv
  obtain ⟨q,hq,_⟩ := optimal hn zero_le hn'
  have hm := ((best_coe hn zero_le).mp hq).2 hv
  refine ⟨0,zero_le,p.start,?_,p.finish,q,hq,?_⟩
  · change |(p.start:ℝ)-z| ≤ B t ^ 2
    rw [abs_of_nonneg (by linarith only [hz.1])]
    linarith only [hz.2]
  have h₁ := mul_lt_mul_of_pos_right hu hB
  have h₂ : (|(p.displacement:ℝ)| / (2 * B t ^ 2) - cost v p / B t) * B t =
      |(p.displacement:ℝ)| / (2 * B t) - cost v p := by field_simp
  rw [h₂,Refill.cost,hd,History.displacement,Int.cast_sub] at h₁
  rw [NNReal.coe_zero,sub_zero]
  linarith only [h₁,hm]

lemma canonical_tail (hn : Clocks P N) (hI : AnchorInverseTails P N v B C c t₀)
    (ht : t₀ ≤ (t:ℝ)) (hB : 0 < B t) (z : ℝ) (hu : 1 ≤ u) :
    (P.prod P).real {w | Excess (B t) v (B t ^ 2) (-(t:ℝ)) t z u
      (Prod.map (Amplify.film N) (Amplify.film N) w)} ≤ C * Real.exp (-(c*u)) := by
  let J := siteWindow z (B t ^ 2)
  have hw : ∀ i ∈ J, ∀ j ∈ J, |(i:ℝ)-j| ≤ 2 * B t ^ 2 := by
    intro i hi j hj
    change |(i:ℝ)-z| ≤ B t ^ 2 at hi
    change |(j:ℝ)-z| ≤ B t ^ 2 at hj
    rw [abs_le] at hi hj ⊢
    constructor <;> linarith
  let E := {ω | inverseExcess (N ω) t J v (B t) u}
  have hs : (P.prod P).real (univ ×ˢ E) = P.real E := by
    rw [measureReal_def,Measure.prod_prod,measure_univ,one_mul,measureReal_def]
  refine le_trans ?_ (hs.le.trans ((hI t ht t le_rfl u hu).1 J hw).2)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)).ae
    (Cell.search_event hn)] with w hw' hE
  exact ⟨mem_univ _,into_excess hw'.1 _ hB hE⟩

end TetrominoDeposition.Sh.Ramp.Cut
