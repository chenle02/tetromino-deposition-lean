/-
Le Chen. Recover every real cut from the next grid time with bounded slack. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysPaths.Grid

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace TetrominoDeposition.Speed.RaysPaths
open Graphical Cell Ages AffineTails

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {u ν θ h D A M : ℝ} {s t : Time} {ω : Ω}

/-- The base of the prefix bound, before adding the displacement penalty. -/
def allowance (u ν h g A M : ℝ) :=
  loss u ν h g A M + 2*A + h/8 * (1+|ν|) + (|g|+|ν| * h)

lemma moved_box {y : ℤ} {a : Time} (hd : 1 ≤ D) (hsa : s ≤ a)
    (has : (a:ℝ) ≤ s+1) (t : Time) (ν : ℝ) :
    ∃ i : ℤ, (i:ℝ)*D + ν*((t:ℝ)-a) ≤ y ∧ (y:ℝ) ≤ i*D + ν*((t:ℝ)-a) + D ∧
      |(i:ℝ)| * D ≤ |(y:ℝ) - ν*((t:ℝ)-s)| + (1+|ν|)*D := by
  obtain ⟨i,hl,hr⟩ := exists_width_box_index (zero_lt_one.trans_le hd)
    (ν*((t:ℝ)-a)) (y:ℝ)
  refine ⟨i,by linarith,by linarith,?_⟩
  have ha : |ν*((a:ℝ)-s)| ≤ |ν| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ) ≤ a from hsa))]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  have hv := le_mul_of_one_le_right (abs_nonneg ν) hd
  have h' := abs_le.mp ha
  have h1 := le_abs_self ((y:ℝ)-ν*((t:ℝ)-s))
  have h2 := neg_le_abs ((y:ℝ)-ν*((t:ℝ)-s))
  have e : |(i:ℝ)| * D = |(i:ℝ)*D| := by rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hd)]
  rw [e,abs_le]
  constructor <;> linarith [h'.1,h'.2]

lemma prefix_le {x y q : ℤ} (hn : good (X.N ω)) (hd : 1 ≤ D) (hh : 0 < h)
    (hθ : |θ| ≤ h/4) (hst : s ≤ t) (hw : q ∈ weightsAt (X.N ω) (marks (X.B ω)) 0 s x y)
    (hoff : ω ∉ allHigh X u ν θ h D A M t) :
    let g := velocity X.law X.N (marks ∘ X.B) u
    (q:ℝ) + (u+θ)*((x:ℝ)-y) - s*(g+ν*θ) ≤
      allowance u ν h g A M * D + h/8 * |(y:ℝ) - ν*((t:ℝ)-s)| := by
  intro g
  obtain ⟨p,hsp,hp⟩ := grid_covers hst
  let a := p.val.toNNReal
  have ha : (a:ℝ) ≤ s+1 := by
    unfold a
    rw [Real.coe_toNNReal _ (grid_mem p).1]
    exact hp
  obtain ⟨i,hi,hii,hb⟩ := moved_box (y := y) hd hsp ha t ν
  have hle := (best_weight hn (zero_le : (0:Time) ≤ s) hw).trans
    (passage_mono_right hn zero_le hsp)
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt
    ((WithBot.bot_lt_coe q).trans_le hle))
  have hq : (q:ℝ) ≤ k := by rw [← hk, WithBot.coe_le_coe] at hle; exact_mod_cast hle
  have h0 : ω ∉ high X u ν θ D (i*D) (loss u ν h g A M + 2*(A+h/16*|(i:ℝ)|)) a t :=
    fun he => hoff (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨p,he⟩⟩)
  have hv := innerW_le_of_not_mem_innerBad h0 hi hii hk.symm
  simp only [innerW,NNReal.coe_zero,sub_zero,zero_div,zero_mul,add_zero] at hv
  have hmag : |g+ν*θ| ≤ |g| + |ν| * h := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hsa : (s:ℝ) ≤ a := hsp
  have hgap : ((a:ℝ)-s)*(g+ν*θ) ≤ D * (|g| + |ν| * h) :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hmag) (sub_nonneg.mpr hsa)).trans
       (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hbd := mul_le_mul_of_nonneg_left hb (show 0 ≤ h/8 by positivity)
  unfold allowance
  linarith only [hv,hq,hbd,hgap]

lemma suffix {x q : ℤ} (hn : good (X.N ω)) (hd : 1 ≤ D)
    (hθ : |θ| ≤ h/4) (hst : s ≤ t)
    (hw : q ∈ weightsAt (X.N ω) (marks (X.B ω)) s t x 0)
    (hoff : ω ∉ firstEvent X.N X.B u ν h (velocity X.law X.N (marks ∘ X.B) u) D 0 A t) :
    let g := velocity X.law X.N (marks ∘ X.B) u
    (q:ℝ) + (u+θ)*(x:ℝ) - ((t:ℝ)-s)*(g+ν*θ) ≤
      A * D - h/4 * |(x:ℝ) - ν*((t:ℝ)-s)| := by
  intro g
  have hle := best_weight hn hst hw
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt
    ((WithBot.bot_lt_coe q).trans_le hle))
  have hq : (q:ℝ) ≤ k := by rw [← hk, WithBot.coe_le_coe] at hle; exact_mod_cast hle
  have hl : (k:ℝ) + u*((x:ℝ)-((0:ℤ):ℝ)) - ((t:ℝ)-s)*g +
      h/2 * |(x:ℝ)-((0:ℤ):ℝ)-ν*((t:ℝ)-s)| ≤ A*D := by
    by_contra! he
    exact hoff ⟨s,x,0,k,hst,by simp,by push_cast; linarith,hk.symm,he⟩
  simp only [Int.cast_zero,sub_zero] at hl
  have he := mul_le_mul_of_nonneg_right hθ (abs_nonneg ((x:ℝ)-ν*((t:ℝ)-s)))
  rw [← abs_mul] at he
  linarith only [hq,hl,(le_abs_self _).trans he]

end TetrominoDeposition.Speed.RaysPaths
