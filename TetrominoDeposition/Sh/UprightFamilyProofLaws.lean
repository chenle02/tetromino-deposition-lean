/-
Le Chen. BAR3 normalized family. The regular sample, price and meeting laws. P:sh-bar-price at
Chapter 20 and P:sh-bar-exchange.
-/
module

public import TetrominoDeposition.Sh.UprightFamilyTarget
public import TetrominoDeposition.Bar.MeetingIdentityClosure
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.FamilyProof

open Graphical Bar

universe u

lemma allowed (l : Ordered.Offers) (n W a : ℝ) :
    (uprightOffers l).allowed n W a ↔ l.allowed n W a := Iff.rfl

variable {Ω : Type u} [MeasurableSpace Ω]

lemma regular (s : Exchange.Sample Ω) (h : s.Regular) :
    Exchange.Sample.Regular { s with
      price := fun o ω => s.price o ω / 16
      capped := fun L o ω => s.capped (4 * L) o ω / 16 } := by
  refine ⟨h.price.div_const _,fun L => (h.capped (4*L)).div_const _,
    h.meeting,h.meets,h.counted,h.reach,h.steps,h.meeting_nonneg,?_,?_,?_,h.sizes⟩
  · intro L o ω hL
    exact div_nonneg (h.capped_nonneg _ o ω (mul_pos (by norm_num : (0:ℝ) < 4) hL))
      (by norm_num : (0:ℝ) ≤ 16)
  · intro L o ω hL
    exact div_le_div_of_nonneg_right (h.capped_le _ o ω (mul_pos (by norm_num : (0:ℝ) < 4) hL))
      (by norm_num : (0:ℝ) ≤ 16)
  · intro L o ω hL
    have hc := h.capped_cap _ o ω (mul_pos (by norm_num : (0:ℝ) < 4) hL)
    change s.capped (4*L) o ω / 16 ≤ 4 * L^2
    linarith

lemma offered (A : Finset ℤ) (hA : A.Nonempty) (f S : ℤ → ℝ) :
    Gaussian.offered A hA (fun i => 4*f i) S =
      4 * Gaussian.offered A hA f (fun i => S i / 4) := by
  let e := OrderIso.mulLeft₀ (4:ℝ) (by norm_num)
  change _ = e (A.sup' hA fun i => S i / 4 + f i)
  rw [map_finset_sup']
  apply Finset.sup'_congr hA rfl
  intro i _
  change S i + 4 * f i = 4 * (S i / 4 + f i)
  ring

lemma square (P : Measure Ω) (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ)
    (S : Ω → ℤ → ℝ) (j : ℤ) :
    (∫ ω, (Gaussian.offered A hA (fun i => 4*f i) (S ω) - S ω j)^2 ∂P) / 16 =
    ∫ ω, (Gaussian.offered A hA f (fun i => S ω i / 4) - S ω j / 4)^2 ∂P := by
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with ω
  rw [offered]
  ring

/-- The ordered list has the same sites and the singleton still has
offer zero. Thus the port can be used with exactly the same j. -/
lemma prices (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts)
    (B : ℝ → ℝ) (ζ a : ℝ) (G : Set Ω)
    (hN : Clocks P N) (hG : Exchange.GoodSet P N (fun _ _ => true) ζ G) :
    AllowedPrice P N (uprightFamily N B ζ a G) := by
  let W : ℕ → ℝ := fun n => (B n)^2
  let F := barFamily N W ζ a G
  filter_upwards [barPriceIdentity Ω P N W ζ a G hN hG] with n h
  intro A hA f j h₁ h₂ h₃ h₄ ha
  let l := Gaussian.FlatSide.experiment A hA (fun i => 4 * f i) j
  let S := fun ω i =>
    Cell.scoreFromZero N (fun _ => edgeMarks) .output 0 i (F.N n).toNNReal ω
  have he := h A hA (fun i => 4 * f i) j h₁ h₂ h₃ h₄
    ((allowed (Gaussian.FlatSide.experiment A hA f j) n (W n) a).mpr ha)
  let T := fun i => ∫ ω, (Gaussian.offered A hA (fun x => 4*f x) (S ω) - S ω i)^2 ∂P
  change (∫ o, ∫ ω, (F.sample n l).price o ω ∂P ∂F.ν n) = (1/2:ℝ) * (T (j+1) - T j) at he
  change (∫ o, ∫ ω, (F.sample n l).price o ω / 16 ∂P ∂F.ν n) = (1/2:ℝ) *
    ((∫ ω, (Gaussian.offered A hA f (fun i => S ω i / 4) - S ω (j+1) / 4)^2 ∂P) -
      ∫ ω, (Gaussian.offered A hA f (fun i => S ω i / 4) - S ω j / 4)^2 ∂P)
  simp_rw [integral_div]
  rw [he,← square P A hA f S,← square P A hA f S]
  change (1/2:ℝ) * (T (j+1) - T j) / 16 = 1/2 * (T (j+1) / 16 - T j / 16)
  ring

theorem laws : FamilyLaws.{u} := by
  intro Ω _ P _ N B ζ a G hN hG
  let W : ℕ → ℝ := fun n => (B n)^2
  have hr := barRegular (cutScoresMeas scoresMeas) (familyPrice scoresMeas)
    familyMeas Ω P N W ζ a G hN hG
  refine ⟨fun n l => regular _ (hr n (uprightOffers l)),prices P N B ζ a G hN hG,?_⟩
  filter_upwards [barMeetingIdentity Ω P N W ζ a G hN hG] with n h
  exact fun l ha => h (uprightOffers l) ((allowed l n (W n) a).mpr ha)

end TetrominoDeposition.Sh.Upright.FamilyProof
