/-
Le Chen. The same decreasing field test covers a required visit and a free end. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLow.Realize
public import TetrominoDeposition.Ring.ConditionalLow.Pieces

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Shortfall

open Graphical Confined Box Lift

/-- Every route from the inner band visiting distance d has reward at most h.
The case d = 0 has no visit restriction. -/
def low (s t : Time) (W d h : ℝ) : Set Cell.ClockField :=
  {X | ¬ ∃ (x q : ℤ) (cs : List ℤ), |(x:ℝ)| ≤ W ∧ h < (q:ℝ) ∧
    (∃ l ∈ seen x (visits x cs), d ≤ |(l:ℝ)|) ∧ request X s cs t x q}

lemma low_meas (s t : Time) (W d h : ℝ) : MeasurableSet (low s t W d h) := by
  unfold low
  exact (test_exists fun x => test_exists fun q => test_exists fun cs =>
    (test_const _).inter ((test_const _).inter ((test_const _).inter
      (request_meas s cs t x q)))).compl

lemma low_insert (s t : Time) (W d h : ℝ) (p : Cell.Tag) (u : Time) (X : Cell.ClockField)
    (hi : Cell.insertAt p u X ∈ low s t W d h) : X ∈ low s t W d h := by
  rintro ⟨x,q,cs,hx,hq,hv,hr⟩
  exact hi ⟨x,q,cs,hx,hq,hv,request_insert p u hr⟩

variable {n : Counts} {m : Cell.Bits} {s t : Time}

lemma low_iff (hn : regular n) (hst : s ≤ t) (W d h : ℝ) :
    Cell.fieldOf n m ∈ low s t W d h ↔
      ¬ ∃ (x y q : ℤ) (V : Set ℤ), |(x:ℝ)| ≤ W ∧ traceLine n m s (Ioc s t) x y q V ∧
        h < (q:ℝ) ∧ ∃ l ∈ V, d ≤ |(l:ℝ)| := by
  apply not_congr
  constructor
  · rintro ⟨x,q,cs,hx,hq,hv,hr⟩
    obtain ⟨y,r,hle,path⟩ := realize hn hst hr
    exact ⟨x,y,r,_,hx,path,hq.trans_le (Int.cast_le.mpr hle),hv⟩
  · rintro ⟨x,y,q,V,hx,⟨cs,path,rfl⟩,hq,hv⟩
    obtain ⟨a,ha,hr⟩ := request_of_route hn path Ioc_subset_Ioi_self
    exact ⟨x,q,cs,hx,hq,hv,hr t (ha.elim (fun e => e.le.trans hst) (fun hu => hu.2))⟩

lemma low_blocked (hn : regular n) (hst : s ≤ t) (W h : ℝ) :
    Cell.fieldOf n m ∈ low s t W 0 h ↔ blocked s t W h n m := by
  rw [low_iff hn hst]
  constructor
  · intro hl x y q V hx hp
    exact le_of_not_gt fun hq => hl ⟨x,y,q,V,hx,hp,hq,x,hp.mem,abs_nonneg _⟩
  · rintro hl ⟨x,y,q,V,hx,hp,hq,_⟩
    exact hq.not_ge (hl x y q V hx hp)

lemma low_near (hn : regular n) (v b D d : ℝ) :
    Cell.fieldOf n m ∈ low 0 s (D*b^2) (d*b^2) (v*(s:ℝ)-(1/8)*d*b) ↔
      ¬ Escape.far 0 s v b 0 D d n m := by
  rw [low_iff hn (show (0 : Time) ≤ s from bot_le)]
  simp only [Escape.far,sub_zero,NNReal.coe_zero]

end TetrominoDeposition.Ring.Shortfall
