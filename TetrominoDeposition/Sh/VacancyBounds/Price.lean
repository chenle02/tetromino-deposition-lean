/- Le Chen. X3. At most one restoration pays. Price and deficit bounds for a positive gain. -/
module

public import TetrominoDeposition.Sh.VacancyBounds.Compare

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical NNReal

namespace TetrominoDeposition.Sh.Vacancy.Bounds

open Graphical Shells Anchor CuttingPlanarity

variable {D : Rows} {z i j : ℤ} {a d b u w : ℝ}

lemma positive_branch (h : Regular D) (hr : Ranges D z) (hb : boundary D b z)
    (hu : D.A z = ↑u) (hw : D.B (z+1) + ↑b = ↑w) (hg : 0 < gain D z b) :
    ∃ (i j : ℤ) (q : ℝ), |i-z| ≤ 2 ∧ q ≤ u+1 ∧ q ≤ w+1 ∧
      gain D z b = q + height D i - first D b j := by
  obtain ⟨hl,hr'⟩ := comparisons h hr hb hu hw
  let L := missingLeft z u w
  let R := missingRight z u w
  let x := L.score + height D L.site - first D b z
  let y := R.score + height D R.site - first D b (z+1)
  have e : gain D z b = max x 0 + max y 0 := by
    rw [gain,ite_eq_left hb,hu,WithBot.unbotD_coe]
    have he : (D.B (z+1)).unbotD 0 + b = w := by
      rw [← WithBot.coe_eq_coe (α := ℝ),WithBot.coe_add,← (boundary_values hb).2,hw]
    simp only [he]
    rfl
  have l1 : L.score ≤ u+1 := min_le_left _ _
  have l2 : L.score ≤ w := min_le_right _ _
  have r1 : R.score ≤ u := min_le_left _ _
  have r2 : R.score ≤ w+1 := min_le_right _ _
  have hxy : x + y ≤ 0 := by
    unfold x y
    change (u+1) + height D R.site ≤ first D b z at hl
    change (w+1) + height D L.site ≤ first D b (z+1) at hr'
    linarith
  rcases le_or_gt x 0 with hx|hx
  · rw [max_eq_right hx,zero_add] at e
    have hy : 0 < y := by by_contra! hy; rw [e,max_eq_right hy] at hg; exact lt_irrefl _ hg
    refine ⟨R.site,z+1,R.score,?_,by linarith,r2,by rw [e,max_eq_left hy.le]⟩
    simp only [R,missingRight]; split <;> rw [abs_le] <;> omega
  · refine ⟨L.site,z,L.score,?_,l1,by linarith,?_⟩
    · simp only [L,missingLeft]; split <;> rw [abs_le] <;> omega
    · rw [e,max_eq_left hx.le,max_eq_right (show y ≤ 0 by linarith),add_zero]

lemma opt_bound {F : Scores} (hr : Ranges D z) (h : Opt F D.H a) (he : F i = ↑u) :
    u + height D i ≤ a := by
  have hl := h.leAt i
  rwa [he,hr.2.1,← WithBot.coe_add,WithBot.coe_le_coe] at hl

lemma price_bounds (h : Regular D) (hr : Ranges D z)
    (ha : Opt D.A D.H a) (hd : Opt D.B D.H d) : PriceBounds D z a d := by
  refine ⟨fun b j _ => floor_bound h hr ha hd b j,?_⟩
  intro b hg
  have hb : boundary D b z := by
    by_contra e
    simp [gain,e] at hg
  obtain ⟨hu,hw⟩ := boundary_values hb
  let u := (D.A z).unbotD 0
  let w := (D.B (z+1)).unbotD 0
  change D.A z = ↑u at hu
  change D.B (z+1) = ↑w at hw
  have he : D.B (z+1) + ↑b = ↑(w+b) := by rw [hw,WithBot.coe_add]
  obtain ⟨i,j,q,hi,hq,hq',eq⟩ := positive_branch h hr hb hu he hg
  have hu' : ↑u ≤ combined (update D j) b z :=
    (hu.ge.trans (le_max_left _ _)).trans (preserve D b j z)
  have hw' : ↑(w+b) ≤ combined (update D j) b (z+1) :=
    (he.ge.trans (le_max_right _ _)).trans (preserve D b j (z+1))
  obtain ⟨k,hk,hk'⟩ := kept h hr hu'
  obtain ⟨l,hl,hl'⟩ := kept h hr hw'
  have ck := close hr hi (j := k) (by rw [abs_le]; omega)
  have cl := close hr hi (j := l) (by rw [abs_le]; omega)
  have hh : gain D z b ≤ 1 + 2 * localVariation D z := by linarith only [eq,hq,ck,hk']
  have huv : |u - (w+b)| ≤ 1 + 2 * localVariation D z := by
    rw [abs_le]
    constructor <;> linarith only [hg,eq,hq,hq',ck,cl,hk',hl']
  have f := floor_bound h hr ha hd b j
  have ma := le_max_left a (d+b)
  have md := le_max_right a (d+b)
  have ca := close hr hi (j := z) (by simp)
  have cd := close hr hi (j := z+1) (by rw [abs_le]; omega)
  have ea := opt_bound hr ha hu
  have ed := opt_bound hr hd hw
  refine ⟨hb,hh,huv,⟨u,w,hu,hw,⟨by linarith,?_⟩,⟨by linarith,?_⟩⟩,?_⟩
  · linarith only [hg,eq,hq,ca,ma,f]
  · linarith only [hg,eq,hq',cd,md,f]
  · rw [abs_le]
    constructor <;> linarith only [hg,eq,hq,hq',ca,cd,ma,md,f,ea,ed]

end TetrominoDeposition.Sh.Vacancy.Bounds
