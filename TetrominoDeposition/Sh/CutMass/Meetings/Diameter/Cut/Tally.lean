/- Le Chen. IV.3. Square decisions pay one for every step. Adapted from this repository's
Shells/Diameter. Source modules: TallyBase, TallyCounts, Tally. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Ramp.Cut

open Shells hiding Scores Contender Maximum Attained
open Cell (AxisZ)
open Shells.Variables (Scales)
open Anchor (pay)
open Refill (cost)
open Shells.Diameter (Layout Region ClockLaw panel slab tallyCount tallyCount_eq tallyCount_ge tally_cap tally_gain centered)

universe u

section

variable {Ω : Type*} [MeasurableSpace Ω]

variable {ι : Type} (I : Finset ι) (E : ι → Set AxisZ)

lemma Data.tally_expect (D : Data Ω) (he : ∀ i ∈ I, MeasurableSet (E i)) :
    Integrable (fun ω => tallyCount I E (D.read ω)) D.law ∧
    (∫ ω, tallyCount I E (D.read ω) ∂D.law) = ∑ i ∈ I, D.μ.real (E i) := by
  have hi (i) (h : i ∈ I) : Integrable
      (fun ω => (E i).indicator (fun _ => (1:ℝ)) (D.read ω)) D.law :=
    (integrable_const (1:ℝ)).indicator (D.meas (he i h))
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold tallyCount
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i h => ?_
  rw [D.transport (he i h)]
  exact integral_indicator_one (D.meas (he i h))

end

namespace Data

section

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma tally_upper (J : Finset ℤ) (Y : ℤ → Set AxisZ) (B : Set Ω)
    (hY : ∀ j ∈ J, MeasurableSet (Y j))
    (hu : ∀ᵐ ω ∂D.law, ω ∉ B → ∃ L : Finset ℤ,
      L.card ≤ 10 ∧ ∀ j ∈ J, D.read ω ∈ Y j → j ∈ L) :
    (∑ j ∈ J, D.μ.real (Y j)) ≤ 10 + (J.card : ℝ) * D.law.real B := by
  obtain ⟨hi,he⟩ := D.tally_expect J Y hY
  have hall (ω) : tallyCount J Y (D.read ω) ≤ (J.card : ℝ) := by
    rw [tallyCount_eq]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have h : ∀ᵐ ω ∂D.law, ω ∉ B → tallyCount J Y (D.read ω) ≤ 10 := by
    filter_upwards [hu] with ω hω hb
    obtain ⟨L,hn,hL⟩ := hω hb
    have hs : (J.filter fun j => D.read ω ∈ Y j) ⊆ L :=
      fun j hj => hL j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
    rw [tallyCount_eq]
    exact_mod_cast (Finset.card_le_card hs).trans hn
  have hb := tally_cap univ B (by norm_num : (0:ℝ) ≤ 10) (Nat.cast_nonneg _) hi hall h
  rwa [setIntegral_univ,probReal_univ,mul_one,he] at hb

lemma tally_lower (I : Finset (ℕ × ℤ)) (J : Finset ℤ)
    (Y : ℤ → Set AxisZ) (V : ℤ → ℕ × ℤ → Set AxisZ) (A B : Set Ω) {m : ℕ}
    (hY : ∀ j ∈ J, MeasurableSet (Y j))
    (hV : ∀ j ∈ J, ∀ i ∈ I, MeasurableSet (V j i))
    (hl : ∀ᵐ ω ∂D.law, ω ∉ B → ω ∈ A → ∃ j ∈ J, D.read ω ∉ Y j ∧
      ∃ L : Finset (ℕ × ℤ), L ⊆ I ∧ m ≤ 2*L.card ∧ ∀ i ∈ L, D.read ω ∈ V j i) :
    (m:ℝ)/2 * (D.law.real A - D.law.real B) ≤
      ∑ j ∈ J, ∑ i ∈ I, D.μ.real (V j i \ Y j) := by
  let W j i := V j i \ Y j
  let f j ω := tallyCount I (W j) (D.read ω)
  let g ω := ∑ j ∈ J, f j ω
  have hf (j) (hj : j ∈ J) := D.tally_expect I (W j)
    (fun i hi => (hV j hj i hi).diff (hY j hj))
  have hi (j) (hj : j ∈ J) : Integrable (f j) D.law := (hf j hj).1
  have hp (ω j) (_ : j ∈ J) : 0 ≤ f j ω := by
    unfold f
    rw [tallyCount_eq]
    exact Nat.cast_nonneg _
  have hmono : D.law.real (A \ B) ≤ D.law.real {ω | (m:ℝ)/2 ≤ g ω} := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hl] with ω hω h
    obtain ⟨j,hj,hy,L,hL,hn,hw⟩ := hω h.2 h.1
    refine le_trans ?_ (Finset.single_le_sum (hp ω) hj)
    refine le_trans ?_ (tallyCount_ge I (W j) (D.read ω) hL (fun i hi => ⟨hw i hi,hy⟩))
    rw [div_le_iff₀ two_pos,mul_comm]
    exact_mod_cast hn
  have hn : 0 ≤ᵐ[D.law] g := Eventually.of_forall fun ω => Finset.sum_nonneg (hp ω)
  refine (mul_le_mul_of_nonneg_left
    ((le_measureReal_sdiff (measure_ne_top D.law _)).trans hmono)
    (div_nonneg (Nat.cast_nonneg m) zero_le_two)).trans ?_
  refine (mul_meas_ge_le_integral_of_nonneg hn (integrable_finsetSum _ hi) _).trans_eq ?_
  unfold g
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun j hj => (hf j hj).2

end

section

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma tally (I : Finset (ℕ × ℤ)) (J : Finset ℤ) (Y : ℤ → Set AxisZ)
    (V E : ℤ → ℕ × ℤ → Set AxisZ) (A B : Set Ω) {m : ℕ} {p t δ : ℝ}
    (hm : 0 < m) (hp : 0 < p) (ht : 0 < t)
    (hY : ∀ j ∈ J, MeasurableSet (Y j))
    (hV : ∀ j ∈ J, ∀ i ∈ I, MeasurableSet (V j i))
    (hE : ∀ j ∈ J, ∀ i ∈ I, MeasurableSet (E j i))
    (hramp : ∀ j ∈ J, ∀ i ∈ I, p * D.μ.real (V j i \ Y j) ≤
      D.μ.real (E j i ∩ Y j) - D.μ.real (E j i) * D.μ.real (Y j))
    (htail : ∀ j ∈ J, D.μ.real {X | t ≤ ∑ i ∈ I, centered D.μ (E j i) X} ≤ δ)
    (hupper : ∀ᵐ ω ∂D.law, ω ∉ B → ∃ L : Finset ℤ, L.card ≤ 10 ∧
      ∀ j ∈ J, D.read ω ∈ Y j → j ∈ L)
    (hlower : ∀ᵐ ω ∂D.law, ω ∉ B → ω ∈ A → ∃ j ∈ J, D.read ω ∉ Y j ∧
      ∃ L : Finset (ℕ × ℤ), L ⊆ I ∧ m ≤ 2*L.card ∧ ∀ i ∈ L, D.read ω ∈ V j i) :
    D.law.real A ≤ D.law.real B +
      (t * (10 + (J.card:ℝ) * D.law.real B) + (J.card:ℝ) * (I.card:ℝ) * δ) / (p*m/2) := by
  have hu := D.tally_upper J Y B hY hupper
  have hl := D.tally_lower I J Y V A B hY hV hlower
  have hg (j) (hj : j ∈ J) :=
    tally_gain I (Y j) (V j) (E j) ht (hE j hj) (hramp j hj) (htail j hj)
  have hm' : 0 < p*m/2 := div_pos (mul_pos hp (Nat.cast_pos.mpr hm)) two_pos
  rw [← sub_le_iff_le_add',le_div_iff₀' hm']
  calc
    _ = p * ((m:ℝ)/2 * (D.law.real A - D.law.real B)) := by ring
    _ ≤ p * (∑ j ∈ J, ∑ i ∈ I, D.μ.real (V j i \ Y j)) := mul_le_mul_of_nonneg_left hl hp.le
    _ ≤ ∑ j ∈ J, (t * D.μ.real (Y j) + I.card * δ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hg
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hu ht.le) le_rfl

end

end Data

end TetrominoDeposition.Sh.Ramp.Cut
