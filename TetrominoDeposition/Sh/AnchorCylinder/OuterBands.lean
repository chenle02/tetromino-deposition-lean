/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Middle

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

open AnchorPanel

namespace Bands

variable {L R : Weights} {n : Counts} {p q : History}
  {a b c d v h g : ℝ} {I J : Set ℤ}

open LocalPrice Shells.CuttingPlanarity
variable {m f : Counts} {T : ℝ}

lemma place {s t : Layer} (hl : time s < time t) : s ≤ t :=
  Prod.Lex.le_iff.mpr (.inl hl)

lemma end_le (h : a ≤ 0) : after a ≤ post 0 := by
  simp only [post,NNReal.coe_zero,neg_zero]
  rcases h.eq_or_lt with rfl|ha
  · exact le_rfl
  exact Prod.Lex.le_iff.mpr (.inl ha)

lemma outer_frame (ht : 0 < T) (ha : a+T ≤ 0)
    (hl : Covers m (a+T/8) (a+T/8+T/8) v h I L)
    (hr : Covers m (a+3*T/4) (a+3*T/4+T/8) v h I R) :
    Frame L R (before a) (after (a+T)) (before (a+T/2)) (a+T/3) (T/3) := by
  refine ⟨end_le ha,.inl rfl,⟨place ?_,place ?_⟩,?_,?_⟩
  · change a+T/3 < a+T/2
    linarith
  · change a+T/2 < a+T/3+T/3
    linarith
  · intro i
    obtain ⟨hx,h₁,h₂⟩ := face_between hl i.isLt (by linarith)
    refine ⟨hx,place ?_,place ?_⟩
    · change a < _
      linarith
    · change _ < a+T/3
      linarith
  · intro i
    obtain ⟨hx,h₁,h₂⟩ := face_between hr i.isLt (by linarith)
    refine ⟨hx,place ?_,place ?_⟩
    · change a+T/3+T/3 < _
      linarith
    · change _ < a+T
      linarith

def cross (p : History) (a b : ℝ) := p.restrict (before a) (after b)

/-- Both endpoints of the closed band are included. Its weights can
be read entirely from the exterior record. -/
lemma cross_collect (hs : Splice n m f c d) (hl : Covers m a b v h I L)
    (ha : a < b) (hb : b ≤ 0) (he : b < c ∨ d < a)
    (hp : p.Valid (axis n) none) (hs₁ : p.first ≤ before a) (hs₂ : after b ≤ p.last)
    (hi : p.Confined none I) (hc : cost v (cross p a b) ≤ h) :
    1 ≤ ∑ i : Fin L.1, if visits L p i then weight L i else 0 := by
  have hab : before a ≤ after b := place ha
  have hx : path n (before a) (after b) (cross p a b) :=
    restrict_across hp (.inl rfl) (.inr (.inl rfl)) ⟨hs₁,hab,hs₂⟩
  have hy : path m (before a) (after b) (cross p a b) := by
    apply move_path hs.1 hs.2.1 hx (end_le hb)
    intro u h₁ h₂ i
    have hv : a ≤ -(u:ℝ) := Prod.Lex.monotone_fst _ _ h₁
    have hw : -(u:ℝ) ≤ b := Prod.Lex.monotone_fst _ _ h₂
    have hne : -(u:ℝ) ∉ Icc c d := by
      rintro ⟨hu,hv'⟩
      rcases he with he|he <;> linarith
    rw [hs.2.2.2,ite_eq_right hne]
  have hi' : (cross p a b).Confined none I := by
    rintro x ⟨hx',hxx⟩
    change x ∈ Icc (before a) (after b) at hxx
    rw [cross,site_piece hp.2.2.2.1 hxx]
    exact hi x ⟨hx',hs₁.trans hxx.1,hxx.2.trans hs₂⟩
  refine (collect hl hy hi' hc).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  obtain ⟨_,h₁,h₂⟩ := face_between hl i.isLt ha.le
  have hw : face L i ∈ Icc (before a) (after b) := by
    constructor
    · rcases h₁.eq_or_lt with h'|h'
      · exact Prod.Lex.le_iff.mpr (.inr ⟨h',Fin.zero_le _⟩)
      exact place h'
    · rcases h₂.eq_or_lt with h'|h'
      · exact Prod.Lex.le_iff.mpr (.inr ⟨h',Fin.le_last _⟩)
      exact place h'
  by_cases hi : p.site (face L i) = site L i <;> simp [visits,cross,site_piece hp.2.2.2.1 hw,hi]

/-- The cost and confinement conditions required from the ordinary
interval estimate, separated from the estimate for the middle clocks. -/
def Ready (n : Counts) (a T v d h : ℝ) (I : Set ℤ) (p : History) :=
  Own n (before a) (after (a+T)) h p ∧ p.Confined none I ∧
  cost v (cross p (a+T/8) (a+T/8+T/8)) ≤ d ∧
  cost v (cross p (a+3*T/4) (a+3*T/4+T/8)) ≤ d

lemma eligible (ht : 0 < T) (ha : a+T ≤ 0)
    (hs : Splice n m f (a+T/3) (a+T/3+T/3))
    (hl : Covers m (a+T/8) (a+T/8+T/8) v d I L)
    (hr : Covers m (a+3*T/4) (a+3*T/4+T/8) v d I R)
    (hp : Ready n a T v d h I p) (hh : h ≤ g) :
    Eligible n (before a) (after (a+T)) (a+T/3) (T/3) g I L R p := by
  obtain ⟨⟨hw,ho⟩,hi,h₁,h₂⟩ := hp
  refine ⟨⟨hw,fun q hq hx hy => (ho q hq hx hy).trans (by gcongr)⟩,
    hi _ ⟨.inl rfl,place ?_,place ?_⟩,hi _ ⟨.inr (.inl rfl),place ?_,place ?_⟩,
    collect_both (cross_collect hs hl (by linarith) (by linarith) (.inl (by linarith))
      hw.1 (place ?_) (place ?_) hi h₁)
      (cross_collect hs hr (by linarith) (by linarith) (.inr (by linarith))
      hw.1 (place ?_) (place ?_) hi h₂)⟩
  all_goals simp only [hw.2.1,hw.2.2,time,Shells.before,after,ofLex_toLex]; linarith

end Bands
end TetrominoDeposition.Sh.AnchorCylinder
