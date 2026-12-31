/-
Le Chen. The intervals of integer corrections add. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Adjust

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {X : AxisZ} {o : ZeroOption} {a b c : Layer} {M J v q s g D u w : ℝ}

lemma Adjust.join (hc : Cutting X) (hab : a ≤ b) (hbc : b ≤ c)
    (l : Adjust X o M J v q s g D a b u) (r : Adjust X o M J v q s g D b c w) :
    Adjust X o M J v q s g D a c (u+w) := by
  obtain ⟨i,l,hl,hi,hlq,hbl⟩ := l
  obtain ⟨k,r,hr,hk,hrq,hbr⟩ := r
  have he : time c - time a = (time b - time a) + (time c - time b) := by ring
  unfold Adjust
  rw [he]
  refine ⟨i+k,l+r,add_nonneg hl hr,?_,?_,?_⟩
  · rw [Int.cast_add,mul_add,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add hi hk)
  · rw [Int.cast_add]
    linarith
  intro t ht hJ x hx
  obtain ⟨m,n,hm,hn,eq,he'⟩ := split_shift hl hr ht
  have h := shift_window (sub_nonneg.mpr (time_mono hab)) (sub_nonneg.mpr (time_mono hbc))
    ((abs_nonneg _).trans hk) hi he' hx
  have l' := hbl m hm (by linarith [abs_nonneg (n:ℝ)]) x h.1
  have r' := hbr n hn (by linarith [abs_nonneg (m:ℝ)]) (x+(i+m)) h.2
  have hbridge := l'.join r' hc
  rw [show i+m+(k+n) = i+k+t by omega] at hbridge
  apply hbridge.weaken
  rw [← he']
  exact le_of_eq (by ring)

lemma Adjust.exact (h : Adjust X o M J v q s g D a b u)
    (hd : 0 ≤ D) (hq : 2*u ≤ q * (time b - time a)) (hu : u ≤ J)
    (x y : ℤ) (hs : s * (time b - time a) = (y:ℝ)-x)
    (hx : |(x:ℝ)| + |s| * (time b - time a) + 2*u ≤ M) :
    ∃ p, Endpoints X o a b x y p ∧ p.cost v ≤ g * (time b - time a) + 2*D*u := by
  obtain ⟨i,r,_,hi,hr,hb⟩ := h
  have hc : |((y-x-i:ℤ):ℝ)| ≤ u := by
    push_cast
    rw [abs_sub_comm,← hs]
    exact hi
  have hcr : |y-x-i| ≤ r := by
    exact_mod_cast hc.trans (show u ≤ (r:ℝ) by linarith)
  obtain ⟨p,hp,hc'⟩ := hb _ hcr (hc.trans hu) x (by linarith)
  rw [show x + (i + (y-x-i)) = y by omega] at hp
  exact ⟨p,hp,hc'.trans (by linarith [mul_le_mul_of_nonneg_left hc hd])⟩

lemma Adjust.enlarge (h : Adjust X o M J v q s g D a b u)
    (hd : 0 ≤ D) (huw : u ≤ w) : Adjust X o M J v q s g D a b w := by
  obtain ⟨i,r,hr,hi,hq,hb⟩ := h
  refine ⟨i,r,hr,hi.trans huw,hq.trans (by linarith),?_⟩
  intro j hj hj' x hx
  exact (hb j hj hj' x (by linarith)).weaken (by linarith [mul_le_mul_of_nonneg_left huw hd])

end TetrominoDeposition.Shells.Variables
