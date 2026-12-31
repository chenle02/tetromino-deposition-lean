/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ Expect.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.Cumulative
public import TetrominoDeposition.Sh.UprightContacts.Core.Redraw

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts}

def moment (P : Measure Ω) (N : Ω → Counts) (t : Time) (A B : Sources) (j : ℕ) (h : ℝ) :
    ℝ≥0∞ := ∫⁻ ω, contactTime (N ω) t A B h ^ j ∂P

lemma moment_zero (t : Time) (A B : Sources) (h : ℝ) :
    moment P N t A B 0 h = 1 := by simp [moment]

lemma moment_mono (P : Measure Ω) (N : Ω → Counts) (t : Time)
    (A B : Sources) (j : ℕ) : Monotone (moment P N t A B j) :=
  fun _ _ hh => lintegral_mono fun _ =>
    pow_le_pow_left₀ bot_le (contactTime_mono _ t A B hh) j

lemma moment_bound (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) {A B : Sources} (hAB : Separated A B) (j : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    moment P N t A B j h ≤ ENNReal.ofReal ((2*h+1) * t) ^ j := by
  refine le_trans (b := ∫⁻ _ : Ω, ENNReal.ofReal ((2*h+1) * t) ^ j ∂P) ?_ (by simp)
  apply lintegral_mono_ae
  filter_upwards [(depth_and_good hc).2] with ω hn
  exact pow_le_pow_left₀ bot_le (contactTime_le hp hs hn hAB.1 hAB.2.1 hh t) j

lemma weight_power (hp : PathMaxima) (hs : ScoreMaxima)
    {n : Counts} (hn : good n) (t : Time) (A B : Sources) (k : ℕ) (h : ℝ) :
    contactTime n t A B h ^ (k+1) = (↑(k+1) : ℝ≥0∞) *
      ∑' a, ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), weight n t A B a h k r.toNNReal := by
  rw [contactTime_power (fun a => section_null hp hs hn t A B a h) k]
  congr 1

/-- Each integrand is the product of the current indicator and the
whole earlier sum to the k-th power, including all the other prices. -/
lemma moment_succ (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) (A B : Sources) (k : ℕ) (h : ℝ) :
    moment P N t A B (k+1) h = (↑(k+1) : ℝ≥0∞) *
      ∑' a, ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), ∫⁻ ω, weight (N ω) t A B a h k r.toNNReal ∂P := by
  let μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  let f := fun (a : ℤ) (ω : Ω) (r : ℝ) => weight (N ω) t A B a h k r.toNNReal
  have hm (a : ℤ) : AEMeasurable (Function.uncurry (f a)) (P.prod μ) :=
    weight_joint_ae hp hs hc t A B a h k
  have hpow : (fun ω => contactTime (N ω) t A B h ^ (k+1)) =ᵐ[P]
      fun ω => (↑(k+1) : ℝ≥0∞) * ∑' a, ∫⁻ r, f a ω r ∂μ :=
    (depth_and_good hc).2.mono fun _ hn => weight_power hp hs hn t A B k h
  rw [moment, lintegral_congr_ae hpow, lintegral_const_mul' _ _ (by simp)]
  congr 1
  have hmeas (a : ℤ) : AEMeasurable (fun ω => ∫⁻ r, f a ω r ∂μ) P :=
    (hm a).lintegral_prod_right'
  rw [lintegral_tsum hmeas]
  exact tsum_congr fun a => lintegral_lintegral_swap (f := f a) (hm a)

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
