module

public import TetrominoDeposition.Cell.DirectionLocation
public import TetrominoDeposition.Cell.DirectionOffset
public import TetrominoDeposition.Cell.DirectionPair
public import TetrominoDeposition.Cell.DirectionTests
public import TetrominoDeposition.Cell.DirectionReflection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

variable {Ω : Type*} {N : Ω → Counts} {M : Ω → Bits} {B : ℝ → ℝ}
  {v h C c A η : ℝ} {p : Budget C c A η} {t : Time} {ω : Ω} {y z k : ℤ}

def miss (N : Ω → Counts) (M : Ω → Bits) (v : ℝ) (B : ℝ → ℝ) (t : Time)
    (p : Budget C c A η) (h : ℝ) (y : ℤ) :=
  bad N M v B t y p.D ∪
    {ω | p.H * B t < diff (N ω) (marks (M ω)) t h y}

def widthAt (N : Ω → Counts) (M : Ω → Bits) (t : Time) (a : ℝ) (ω : Ω) :=
  start N M t a true ω - start N M t a false ω

lemma wide_side (hn : good (N ω)) (hd : exactDepth (N ω)) (hb : 0 < B t)
    (ho : Offset p (B t) h y) (h₀ : ω ∉ bad N M v B t 0 p.D)
    (hg : ω ∉ miss N M v B t p h y)
    (hz : k ∈ weightsAt (N ω) (marks (M ω)) 0 t z 0)
    (hk : (k:ℝ) = height (N ω) (marks (M ω)) t 0 0)
    (hw : 4*p.D*B t/4 < height (N ω) (marks (M ω)) t h 0 -
      height (N ω) (marks (M ω)) t 0 0 - h*z) :
    p.D / p.J * B t ^ 2 ≤ widthAt N M t (p.loss * B t) ω := by
  obtain ⟨i,q,hi,hq⟩ := flat_winner hn (marks (M ω)) t y
  have hz' := locate h₀ hb hz hk
  push_cast at hz'
  have hi' := locate (show ω ∉ bad N M v B t y p.D from fun hh => hg (.inl hh)) hb hi hq
  obtain ⟨h₁,h₂⟩ := ho.control hb hi' hz'
  have hdif : diff (N ω) (marks (M ω)) t h y ≤ p.loss*B t :=
    le_trans (le_of_not_gt (fun hh => hg (.inr hh)))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le)
  obtain ⟨j,w,hj,hl,hg'⟩ :=
    other_path hn (ho.pos hb) hz hk hi hq hw h₁ h₂ hdif
  have ha := (mul_pos p.lp hb).le
  have hs := selected hn hd (marks (M ω)) t ha
  exact ho.width hb (hg'.trans (separation (hs false) (hs true) hj hl hz
    (hk.ge.trans (le_add_of_nonneg_right ha))))

def trouble (N : Ω → Counts) (M : Ω → Bits) (v : ℝ) (B : ℝ → ℝ) (t : Time)
    (p : Budget C c A η) :=
  bad N M v B t 0 p.D ∪ (miss N M v B t p (p.J/B t) (site p (B t)) ∪
    miss N M v B t p (-(p.J/B t)) (-(site p (B t))))

lemma wide (hn : good (N ω)) (hd : exactDepth (N ω)) (hb : 1 ≤ B t)
    (hh : ω ∈ high N M t v (p.J/B t) (4*p.D*B t))
    (hg : ω ∉ trouble N M v B t p) :
    p.D / p.J * B t ^ 2 ≤ widthAt N M t (p.loss * B t) ω := by
  have h₀ : ω ∉ bad N M v B t 0 p.D := fun he => hg (.inl he)
  have hf := (abs_le.mp (outside h₀).1).2
  obtain ⟨z,k,hz,hk⟩ := flat_winner hn (marks (M ω)) t 0
  let f := fun h => height (N ω) (marks (M ω)) t h 0
  have ht : 2*f 0 + (4*p.D*B t)/2 < f (p.J/B t) + f (-(p.J/B t)) := by
    have hh' : 4*p.D*B t < f (p.J/B t) + f (-(p.J/B t)) - 2*(t:ℝ)*v := by
      simpa only [high,mem_ofPred_eq,f,ht_origin,scoreFromZero,comp_apply] using hh
    unfold f at *
    linarith
  rcases signed_gain (h := p.J/B t) (z := z) ht with he|he
  · exact wide_side hn hd (zero_lt_one.trans_le hb) (plus p hb) h₀ (fun h => hg (.inr (.inl h))) hz hk he
  · exact wide_side hn hd (zero_lt_one.trans_le hb) (minus p hb) h₀ (fun h => hg (.inr (.inr h))) hz hk
      (by rw [neg_mul,sub_neg_eq_add]; exact he)

end TetrominoDeposition.Cell.Direction
