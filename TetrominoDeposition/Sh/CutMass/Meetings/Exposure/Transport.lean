/- Le Chen. V.1. A translated test and the original cut sites. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Exposure.Quiet
public import TetrominoDeposition.Sh.CutMass.Meetings.Exposure.Slide

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Exposure

open Graphical (Time Counts Clocks)
open Shells Shells.Diameter Shells.Selected
open Cell (AxisZ Tag RecordZ stored)
open Anchor (Sources fromList pay)
open SlabCost (cost)
universe u

open PanelShift
open Anchor (pre post extreme path axis)
variable {m : ℕ} {n : Counts} {X : AxisZ} {p q : History}
  {T : Time} {v a r W H : ℝ} {A : Sources} {right : Bool} {b : Fin m → ℤ}

def cuts (T : Time) (a r : ℝ) (i : Fin m) := slide T (Meetings.front a r i)

lemma cuts_fit (hr : 0 < r) : Fits (a+T) (m*r) (cuts (m := m) T a r) := by
  intro i
  have he : cuts T a r i = before (a + T + i.val*r) := by
    unfold cuts Meetings.front
    rw [slide_before,add_right_comm]
  rw [he]
  have h₀ : 0 ≤ (i.val:ℝ)*r := mul_nonneg (Nat.cast_nonneg _) hr.le
  have h₁ : (i.val:ℝ)*r ≤ m*r := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) hr.le
  exact ⟨.inl rfl,before_mono (le_add_of_nonneg_right h₀),
    (before_mono (add_le_add_right h₁ _)).trans (splice_before_lt_after _).le⟩

lemma shifted_cost (p : History) (r v : ℝ) : cost v (carry r p) = cost v p := by
  rw [cost,cost,carry_duration]
  simp only [pay,carry,List.length_map]

lemma shifted_apart (r : ℝ) (hd : p.Apart q none) :
    (carry r p).Apart (carry r q) none := by
  rintro c ⟨hc,hc',he⟩
  rw [back_site,back_site] at he
  exact hd _ ⟨back_on hc,back_on hc',he⟩

lemma raise_test (h : Align T n X) (ha : -(T:ℝ) ≤ a) (hu : a+m*r ≤ 0)
    (hq : ∀ z, ¬ Launch (axis n) (a+m*r) z)
    (hp : Meetings.Test v a r W H b n p) :
    passes v (a+T) (m*r) W H (cuts T a r) b X (carry T (ending p (after (a+m*r)))) := by
  have h₁ := shift_path (a := before a) (b := after (a+m*r)) h.back ha hu (pad hq hp.1)
  rw [slide_before,slide_after,add_right_comm a _ (T:ℝ)] at h₁
  refine ⟨h₁,?_,fun i => ?_⟩
  · rw [shifted_cost,ending_cost hp.1.2.2 (show time (after (a+m*r)) = time (before (a+m*r)) from rfl)]
    exact hp.2.1
  · unfold cuts
    rw [carry_site]
    exact hp.2.2 i

lemma lower_test (h : Align T n X) (ha : -(T:ℝ) ≤ a) (hu : a+m*r ≤ 0)
    (hr : 0 < r) (hq : ∀ z, ¬ Launch (axis n) (a+m*r) z)
    (hp : passes v (a+T) (m*r) W H (cuts T a r) b X p) :
    ∃ w, Meetings.Test v a r W H b n w := by
  have h₁ := shift_path h (show 0 ≤ time (before (a+T)) by change 0 ≤ a+(T:ℝ); linarith)
    (show time (after (a+T+m*r)) ≤ T by change a+T+m*r ≤ (T:ℝ); linarith) hp.1
  rw [slide_before,slide_after,add_neg_cancel_right,
    show a+T+m*r+ -(T:ℝ) = a+m*r by ring] at h₁
  have h₂ := change_end h₁ (c := before (a+m*r)) (.inl rfl)
    (before_mono (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hr.le)))
    (fun u z hz => (quiet_le hq u z hz).symm)
  refine ⟨_,h₂,?_,fun i => ?_⟩
  · rw [ending_cost h₁.2.2 (show time (before (a+m*r)) = time (after (a+m*r)) from rfl),
      shifted_cost]
    exact hp.2.1
  · change |((carry (-(T:ℝ)) p).site (Meetings.front a r i) : ℝ) - b i| ≤ W
    rw [back_site,neg_neg]
    exact hp.2.2 i

lemma raise_avoid (h : Align T n X) (ha : -(T:ℝ) ≤ a) (hu : a+m*r ≤ 0)
    (hq : ∀ z, ¬ Launch (axis n) (a+m*r) z)
    (hh : Avoid v a r W H m T A right n) :
    ∃ b : Fin m → ℤ, missed v T (a+T) (m*r) W H A right (cuts T a r) b X := by
  obtain ⟨q,p,hw,hp,hd⟩ := hh
  have he : q.first ≤ before a := hw.1.1.2.1.trans_le (before_mono ha)
  refine ⟨_,_,h.select hw,?_,_,raise_test h ha hu hq hp,
    shifted_apart _ (pad_apart hq hp.1 hw.1.1.1 he hd)⟩
  exact fun i => carry_site T q (Meetings.front a r i)

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Exposure
