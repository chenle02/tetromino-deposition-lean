/-
Le Chen. Independent forcing events on every panel. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.GainJoin
public import TetrominoDeposition.Shells.Interior.SepWidth
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

open Diameter (Region Gain)

lemma panel_product {μ : Measure AxisZ} (hl : Diameter.ClockLaw μ)
    {k : ℕ} {u s p : ℝ} (hs : 0 < s) (hp : 0 < p) {E : Fin k → Set AxisZ}
    (he : ∀ j, MeasurableSet (E j))
    (hg : ∀ j : Fin k, (Region.mk (u+(j:ℕ)*s) (u+(j:ℕ)*s+s) univ).Local (fun X => X ∈ E j))
    (hm : ∀ j, p ≤ μ.real (E j)) :
    p^k ≤ μ.real (⋂ j, E j) := by
  let g (j : Fin k) := (E j).indicator (fun _ => (1:ℝ))
  have hi : iIndepFun g μ := by
    refine consecutive (u := u) hl hs (fun j => measurable_const.indicator (he j)) ?_
    intro j X Y hx hy h
    have heq := Iff.of_eq (hg j X Y hx hy h)
    by_cases hX : X ∈ E j
    · simp [g,hX,heq.mp hX]
    · simp [g,hX,mt heq.mpr hX]
  have h : μ (⋂ j, E j) = ∏ j, μ (E j) := by
    refine hi.meas_iInter fun j => ⟨{(1:ℝ)},measurableSet_singleton _,?_⟩
    ext X
    by_cases h : X ∈ E j <;> simp [g,h]
  rw [measureReal_def,h,ENNReal.toReal_prod]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,measureReal_def] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => hp.le) (fun j _ => hm j)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Supply Ω)

lemma Supply.compare {A B : Set AxisZ} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ht : ∀ X, RegularAxis X → X ∈ A → X ∈ B) :
    D.μ.real A ≤ D.μ.real B := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [← D.pres.measure_preimage ha.nullMeasurableSet,← D.pres.measure_preimage hb.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [D.reg] with ω hω using ht _ hω.1

def Reaches (v u b W x y : ℝ) (X : AxisZ) := ∃ p, Success v u (u+b) W x y X p

lemma band_gain :
    ∃ A : ℝ, 0 < A ∧ ∀ d : ℝ, 2 ≤ d →
    ∀ᶠ k : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∀ u y : ℝ, ∀ E,
      Reads (Reaches (D.v 0) u (k*s) (d*k*D.S.W s) (k*D.S.B s) y) E →
        Real.exp (-A*k) ≤ D.μ.real E := by
  obtain ⟨R,p,t₁,_,hp,ht,hg⟩ := D.gain 1 1 zero_lt_one zero_lt_one
  let A := |Real.log p| + 1
  have ha : Real.exp (-A) ≤ p := by
    rw [← Real.le_log_iff_exp_le hp]
    unfold A
    linarith only [neg_le_abs (Real.log p)]
  refine ⟨A,by unfold A; positivity,?_⟩
  intro d hd
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (R+1))] with k hk hk'
  filter_upwards [eventually_ge_atTop t₁,
    Interior.sep_width D.physical (show (0:ℝ) < 1 by norm_num)] with s hs hw u y E he
  rw [one_mul] at hw
  have hs₀ := zero_lt_one.trans_le (D.physical.t₀_ge.trans (ht.trans hs))
  choose F hF using fun j : Fin k => hg s hs (u+(j:ℕ)*s) ⌊y⌋
  have hm (j) := (hF j).1.1
  have hh : p^k ≤ D.μ.real (⋂ j, F j) := by
    refine panel_product (u := u) D.clocks hs₀ hp hm ?_ (fun j => (hF j).2.2.2)
    intro j X Y hx hy hl
    exact (hF j).2.1 X Y hx hy (fun t ht z _ => hl t ht z trivial)
  rw [mul_comm (-A),Real.exp_natCast_mul]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le ha k).trans (hh.trans
    (D.compare (MeasurableSet.iInter hm) he.1 ?_))
  intro X hx hX
  apply (he.2 _ hx).mpr
  refine gain_join (D.cut X hx) hw hk
    (hk'.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_two.trans hd))) ?_
  intro j hj
  exact ((hF ⟨j,hj⟩).1.2 X hx).mp (mem_iInter.mp hX _)

end TetrominoDeposition.Shells.Common
