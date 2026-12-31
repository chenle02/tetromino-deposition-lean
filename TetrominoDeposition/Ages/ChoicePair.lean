/-
Le Chen. From a pair of record choices to a mean separation. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RecordPair
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {u r c b M D w k K : ℝ} {x y : ℤ}

/-- Either choice is within M widths of a central winner and has small loss. -/
private lemma choice_bounds (hc : 0 < c) (hM : 1 ≤ M) (hD : 0 < D) (hw : 0 < w)
    (h : (x = y ∧ X.HasScore 0 r u x 0 ω (X.score 0 r u 0 ω)) ∨
      X.StartPair c M u r D w x y ω) :
    (0 ≤ (y : ℝ)-x ∧ (y : ℝ)-x ≤ M*w) ∧
    ∀ i : ℤ, i = x ∨ i = y →
      (∃ z, X.HasScore 0 r u z 0 ω (X.score 0 r u 0 ω) ∧ |(i : ℝ)-z| ≤ M*w) ∧
      ∃ q, X.HasScore 0 r u i 0 ω q ∧ X.score 0 r u 0 ω - M*D ≤ q := by
  have hM' := zero_le_one.trans hM
  have hself (i : ℤ) : |(i : ℝ)-i| ≤ M*w := by
    rw [sub_self,abs_zero]
    exact mul_nonneg hM' hw.le
  rcases h with ⟨he,hx⟩|⟨lo,hi,hx,hy,hwin⟩
  · subst y
    refine ⟨by rw [sub_self]; exact ⟨le_rfl,mul_nonneg hM' hw.le⟩,?_⟩
    intro i hi
    have he : i = x := hi.elim id id
    subst i
    exact ⟨⟨x,hx,hself x⟩,_,hx,sub_le_self _ (mul_nonneg hM' hD.le)⟩
  · have h₀ := (mul_pos hc hw).le.trans lo
    have hyx : |(y : ℝ)-x| ≤ M*w := (abs_of_nonneg h₀).le.trans hi
    have hxy : |(x : ℝ)-y| ≤ M*w := (abs_sub_comm (x : ℝ) y).le.trans hyx
    refine ⟨⟨h₀,hi⟩,?_⟩
    intro i hi'
    rcases hi' with hi'|hi' <;> subst i
    · exact ⟨hwin.elim (fun h => ⟨x,h,hself x⟩) (fun h => ⟨y,h,hxy⟩),hx⟩
    · exact ⟨hwin.elim (fun h => ⟨x,h,hyx⟩) (fun h => ⟨y,h,hself y⟩),hy⟩

/-- The pair event gives a lower bound on the mean gap. The same record
selectors also meet the two input conditions of the single-start estimate. -/
lemma choice_pair (hk : X.KernelInput) (hr : 0 ≤ r)
    (hc : 0 < c) (hb₀ : 0 < b) (hM : 1 ≤ M) (hD : 0 < D) (hw : 0 < w)
    (hb : b ≤ X.law.real (X.pairEvent c M u r D w))
    (hk₀ : 0 < k) (hK : M ≤ K) (hkc : k ≤ b*c)
    (hgood : ∀ Z : Ω → ℤ, AEMeasurable Z X.law →
      (∀ᵐ ω ∂X.law,
        (∃ x, X.HasScore 0 r u x 0 ω (X.score 0 r u 0 ω) ∧ |(Z ω : ℝ)-x| ≤ M*w) ∧
        (∃ q, X.HasScore 0 r u (Z ω) 0 ω q ∧ X.score 0 r u 0 ω - M*D ≤ q)) →
      X.GoodStart k K u r D w Z) :
    X.TwoStarts k K u r D w := by
  obtain ⟨L,R,hL,hR,hs,hm⟩ := record_pair_mass hk hr hb
  let U := L ∘ X.record r
  let V := R ∘ X.record r
  let g := fun ω => (V ω : ℝ) - U ω
  have hs' := hs.mono fun _ hω => choice_bounds hc hM hD hw hω
  have hrec := record_aemeasurable hk hr
  have hU := hgood U (hL.comp_aemeasurable hrec)
    (hs'.mono fun ω hω => hω.2 (U ω) (.inl rfl))
  have hV := hgood V (hR.comp_aemeasurable hrec)
    (hs'.mono fun ω hω => hω.2 (V ω) (.inr rfl))
  have hi : Integrable g X.law := hV.1.sub hU.1
  have hn : 0 ≤ᵐ[X.law] g := hs'.mono fun _ hω => hω.1.1
  have hu : g ≤ᵐ[X.law] fun _ => M*w := hs'.mono fun _ hω => hω.1.2
  refine ⟨L,R,hL,hR,?_,?_,?_,hU,hV⟩
  · exact hs'.mono fun _ hω => (Int.cast_le (R := ℝ)).mp (sub_nonneg.mp hω.1.1)
  · have hb' : b ≤ X.law.real {ω | c*w ≤ g ω} :=
      hm.trans (measureReal_mono fun _ hω => hω.1)
    calc
      k*w ≤ b*c*w := mul_le_mul hkc le_rfl hw.le (hk₀.le.trans hkc)
      _ = c*w*b := by ring
      _ ≤ c*w * X.law.real {ω | c*w ≤ g ω} :=
        mul_le_mul le_rfl hb' hb₀.le (mul_pos hc hw).le
      _ ≤ ∫ ω, g ω ∂X.law := mul_meas_ge_le_integral_of_nonneg hn hi _
  · calc
      (∫ ω, g ω ∂X.law) ≤ ∫ _ : Ω, M*w ∂X.law :=
        integral_mono_ae hi (integrable_const _) hu
      _ = M*w := by rw [integral_const,probReal_univ,one_smul]
      _ ≤ K*w := mul_le_mul_of_nonneg_right hK hw.le

end TetrominoDeposition.Ages.Diagram
