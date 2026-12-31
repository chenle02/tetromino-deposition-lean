/-
Le Chen. L:mix-count-meetings: the joins of E:mix-64 from L:mix-a35. Two
events of one copy of the clocks, one for each bin, over the ages from 0 to 3s, and each fails
with probability at most 1/4. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.FreeScores.Assemble
public import TetrominoDeposition.Mix.JoinsTarget
import TetrominoDeposition.Mix.FreeScores.Spokes
import TetrominoDeposition.Mix.Interior.Setting
import TetrominoDeposition.Mix.Interior.Bridge
import TetrominoDeposition.Mix.Shell.Negative
import TetrominoDeposition.Shells.CuttingPlanarity.Closure
import TetrominoDeposition.Shells.Free.BridgeRead
import TetrominoDeposition.Ages.SlabScore
import TetrominoDeposition.Ring.DyadicBox.Closure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.FreeScores

open Ages (Diagram)
open Cell (AxisZ)
open Shells Shells.Free

universe v

variable {S : Type v} [MeasurableSpace S] {X : Diagram S}

/-- A connection on one copy of the clocks is a path on the film, between the turned times. -/
lemma film_join {ω : S × S} {r f K : ℝ} {x y : ℤ} (hr : 0 ≤ r) (hrf : r < f)
    (hg : Graphical.good (X.N ω.2)) (hY : RegularAxis (film X ω))
    (h0 : ∀ z, ¬ Launch (film X ω) 0 z) (h : Connects X r f x y K ω.2) {a : Layer}
    (ha : a = Shells.before (-(f / X.α)) ∨ a = Shells.after (-(f / X.α))) :
    ∃ p, Endpoints (film X ω) none a (Shells.before (-(r / X.α))) x y p ∧
      p.cost (speed₀ X) ≤ K / X.d := by
  have hα : (0:ℝ) < X.α := X.pos
  have er : ((X.physical r : NNReal) : ℝ) = r / X.α := Real.coe_toNNReal _ (by positivity)
  have ef : ((X.physical f : NNReal) : ℝ) = f / X.α :=
    Real.coe_toNNReal _ (div_nonneg (hr.trans hrf.le) hα.le)
  have hlt : X.physical r < X.physical f := by
    rw [← NNReal.coe_lt_coe,er,ef]
    exact div_lt_div_of_pos_right hrf hα
  obtain ⟨w,h1,h2,h3⟩ := Shell.negative_side (a := a) (c := Shells.before (-(r / X.α))) hY
    (cuttingPlanarity _ hY).1 hg (show (film X ω).2 = _ from rfl) hlt (fun _ => h0)
    (by rwa [ef]) (Or.inl (by rw [er]))
  obtain ⟨q,V,hs,hk⟩ := h w h1 h2
  obtain ⟨p,hp,hq⟩ := (h3 x y q).2 ⟨V,hs⟩
  refine ⟨p,hp,(le_div_iff₀' X.d_pos).2 ?_⟩
  have ht : p.duration = (f - r) / X.α := by
    have e1 : time p.first = -(f / X.α) := by
      rw [hp.1.2.1]
      rcases ha with rfl | rfl <;> rfl
    have e2 : time p.last = -(r / X.α) := by rw [hp.1.2.2]; rfl
    rw [History.duration,e1,e2]
    ring
  have e := Interior.cost_scaled (X := X) (t := f - r) q
  rw [History.cost,ht,hq]
  exact (le_of_eq e).trans hk

/-- The sites of a bin are within 3 A² of its first site. -/
lemma bin_near {A s : ℝ} {z i x : ℤ} (hA : 1 ≤ A) (h : x ∈ bin (flat A) s z i) :
    |(x:ℝ) - (anchor (flat A) s z i : ℤ)| ≤ 3 * A ^ 2 := by
  have h1 : anchor (flat A) s z i ≤ x := h.1
  have h2 : x < anchor (flat A) s z i + ⌈A ^ 2⌉ := by
    have := h.2
    rw [flat_width] at this
    unfold anchor
    rw [flat_width]
    linarith
  have h1' : ((anchor (flat A) s z i : ℤ) : ℝ) ≤ x := by exact_mod_cast h1
  have h2' : (x:ℝ) < (anchor (flat A) s z i : ℤ) + (⌈A ^ 2⌉ : ℤ) := by exact_mod_cast h2
  have h3 := Int.ceil_lt_add_one (A ^ 2)
  rw [abs_of_nonneg (by linarith)]
  nlinarith

/-- **The joins with probability 1/2** (E:mix-64), from L:mix-a35. -/
theorem half_joins (h : UniformJoins.{v}) : HalfJoins.{v} := by
  obtain ⟨k,-,h⟩ := h
  obtain ⟨J,hJ,h⟩ := h 3 (by norm_num)
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  set u := max 1 (Real.log (4*J)) with hu
  have hu1 : 1 ≤ u := le_max_left _ _
  have hC : 1 ≤ J * u ^ k := one_le_mul_of_one_le_of_one_le hJ (one_le_pow₀ hu1)
  have hq : J * Real.exp (-u) ≤ 1/4 := by
    have h1 : 4 * J ≤ Real.exp u := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      exact le_max_right _ _
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith
  refine ⟨J * u ^ k,J * u ^ k,hC,fun S _ X s A hs hA a z i j => ?_⟩
  have := X.prob
  have hs₀ : 0 < s := zero_lt_one.trans_le (hC.trans hs)
  have hA₀ : 0 < A := zero_lt_one.trans_le hA.1
  have hα : (0:ℝ) < X.α := X.pos
  set t := s / (X.α:ℝ) with ht
  have ht₀ : 0 < t := div_pos hs₀ hα
  have hst : t * X.α = s := div_mul_cancel₀ _ hα.ne'
  set K := J * A * u ^ k with hK
  have eK : J * u ^ k / X.d * A = K / X.d := by rw [hK]; ring
  set x₁ := anchor (flat A) t z i with hx₁
  set x₂ := anchor (flat A) t z j with hx₂
  set V : Set ℝ := {l | a + l ∈ cuts a t} with hVdef
  have hV : V ⊆ Icc 0 t := fun l hl => ⟨by linarith [hl.1.1],by linarith [hl.1.2]⟩
  have hVc : V.Countable := (cuts_countable a t).preimage (add_right_injective a)
  obtain ⟨F,hF⟩ := bridge_read (flat A) (speed₀ X) (J * u ^ k / X.d) a t z i j
  refine ⟨F,hF,?_⟩
  have hreg := film_regular X
  -- the event of the bridges is that of the spokes over the band from a - t on
  have e1 : (filmLaw X).real F = (X.law.prod X.law).real {ω | Spokes (speed₀ X) (K / X.d) t V
      x₁ x₂ (bin (flat A) t z i) (bin (flat A) t z j) (a - t) (film X ω)} := by
    rw [filmLaw,map_measureReal_apply (film_preserving X).measurable hF.1]
    refine measureReal_congr ?_
    filter_upwards [hreg] with ω hω
    refine (hF.2 _ hω.1).trans ?_
    unfold Bridges Spokes
    rw [show (flat A).B t = A from rfl,eK]
    refine and_congr ⟨fun H l hl u hu => ?_,fun H l hl u hu => ?_⟩
      ⟨fun H l hl u hu => ?_,fun H l hl u hu => ?_⟩
    · rw [show a - t + t + l = a + l by ring]
      exact H _ hl u hu
    · have := H (l - a) (show a + (l - a) ∈ cuts a t by rwa [add_sub_cancel]) u hu
      rwa [show a - t + t + (l - a) = l by ring] at this
    · rw [show a - t + t + l = a + l by ring]
      exact H _ hl u hu
    · have := H (l - a) (show a + (l - a) ∈ cuts a t by rwa [add_sub_cancel]) u hu
      rwa [show a - t + t + (l - a) = l by ring] at this
  rw [e1,spokes_shift X ht₀.le hV hVc]
  -- two events of one copy
  set G : Set S := joinsNear X 0 s A 3 K x₁ ∩ joinsNear X 0 s A 3 K x₂ with hG
  have hp : 1/2 ≤ X.law.real G := by
    have b1 := (h S X s A u 0 x₁ hu1 hs hA le_rfl).trans hq
    have b2 := (h S X s A u 0 x₂ hu1 hs hA le_rfl).trans hq
    have b3 : X.law.real Gᶜ ≤ 1/4 + 1/4 := by
      rw [hG,compl_inter]
      exact (measureReal_union_le _ _).trans (add_le_add b1 b2)
    have b4 : 1 ≤ X.law.real G + X.law.real Gᶜ := by
      have := measureReal_union_le (μ := X.law) G Gᶜ
      rwa [union_compl_self,probReal_univ] at this
    linarith
  have hsnd : (X.law.prod X.law).real (univ ×ˢ G) = X.law.real G := by
    rw [measureReal_def,Measure.prod_prod,measure_univ,one_mul,measureReal_def]
  refine hp.trans (hsnd.symm.le.trans ?_)
  obtain ⟨D⟩ := Interior.film_data X
  have h0 := D.quiet 0
  rw [D.law,D.read] at h0
  have hg : ∀ᵐ ω ∂X.law.prod X.law, Graphical.good (X.N ω.2) :=
    (Measure.quasiMeasurePreserving_snd (μ := X.law)).ae
      ((Cell.search_event X.clocks.1).mono fun _ h => h.1)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hreg,h0,hg] with ω hω h0 hg hm
  obtain ⟨-,m1,m2⟩ := hm
  have h3 : (0:ℝ) ≤ 3 * A ^ 2 := by positivity
  have self (x : ℤ) : |(x:ℝ) - x| ≤ 3 * A ^ 2 := by rwa [sub_self,abs_zero]
  refine ⟨fun l hl x hx => ?_,fun l hl x hx => ?_⟩
  · obtain ⟨l0,l1⟩ := hV hl
    have g0 : 0 ≤ l * X.α := mul_nonneg l0 hα.le
    have g1 : l * X.α ≤ s := hst ▸ mul_le_mul_of_nonneg_right l1 hα.le
    have := film_join (a := Shells.before (-(3*t))) (r := 2*s - l*X.α) (f := 3*s) (by linarith)
      (by linarith) hg hω.1 h0
      (m1 (2*s - l*X.α) (3*s) x₁ x (by linarith) (by linarith) (by linarith) (by linarith)
        (self _) (bin_near hA.1 hx)) (.inl (by rw [ht]; congr 2; ring))
    rwa [show -((2*s - l*X.α) / X.α) = -(3*t) + t + l by rw [ht]; field_simp; ring] at this
  · obtain ⟨l0,l1⟩ := hV hl
    have g0 : 0 ≤ l * X.α := mul_nonneg l0 hα.le
    have g1 : l * X.α ≤ s := hst ▸ mul_le_mul_of_nonneg_right l1 hα.le
    have := film_join (a := Shells.after (-(3*t) + t + l)) (r := 0) (f := 2*s - l*X.α) le_rfl
      (by linarith) hg hω.1 h0
      (m2 0 (2*s - l*X.α) x x₂ le_rfl (by linarith) (by linarith) (by linarith)
        (bin_near hA.1 hx) (self _))
      (.inr (by congr 1; rw [ht]; field_simp; ring))
    rwa [zero_div,neg_zero,← neg_add_cancel (3*t)] at this

/-- **E:mix-64 with common constants**: the first half of L:mix-count-meetings. -/
theorem free_scores_supply : FreeScoresSupply.{v} := fun hs hr hd hj =>
  free_of_joins hs hr hd (half_joins hj)

end TetrominoDeposition.Mix.FreeScores
