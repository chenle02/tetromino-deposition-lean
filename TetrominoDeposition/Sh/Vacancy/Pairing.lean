/- Le Chen. X1a. Empty sites and the two increments. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Vacancy.Support
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

variable {D : Rows} {b : ℝ} {i j z : ℤ} {F H : Scores}

lemma strictA (hb : b ∉ exceptions D) (hi : label D b i = some true) :
    D.B i + ↑b < D.A i :=
  (true_iff.mp hi).1.lt_of_ne fun e => hb (.inl ⟨i,(true_iff.mp hi).2,e.symm⟩)

lemma bound_labels (hz : boundary D b z) :
    label D b z = some true ∧ label D b (z+1) = some false :=
  ⟨true_iff.mpr ⟨hz.1.le,ne_bot_of_gt (bot_le.trans_lt hz.1)⟩,false_iff.mpr hz.2⟩

lemma outside (ho : Sorted D b) (hb : b ∉ exceptions D) (hj : j ∈ live (combined D b))
    (hr : ¬boundary D b j) (hl : ¬boundary D b (j-1)) :
    launch (dest D b j) (hat D b) = hat (update D j) b := by
  unfold hat dest
  rw [combined_update,label_update hb]
  rcases labelled hj with h|h
  · rw [ite_eq_left h]
    exact Pair.shift_launch_left (vacant D b) h
      (fun e => by have := ho _ _ h e; omega)
      (fun e => hr ⟨strictA hb h,false_iff.mp e⟩)
  · rw [ite_eq_right (by simp [h])]
    exact Pair.shift_launch_right h
      (fun e => hl ⟨strictA hb e,by rw [sub_add_cancel]; exact false_iff.mp h⟩)
      (fun e => by have := ho _ _ e h; omega)

private lemma empty (h : label D b i ≠ some false) (k : label D b (i+1) ≠ some true) :
    hat D b i = ⊥ := by
  exact (congrArg₂ max (Pair.right_eq_bot (vacant D b) h)
    (Pair.left_eq_bot (F := combined D b) k)).trans (max_self _)

lemma holes (hb : b ∉ exceptions D) (ho : Sorted D b) (hz : boundary D b z)
    {u w : ℝ} (hu : combined D b z = ↑u) (hw : combined D b (z+1) = ↑w) :
    hat (update D z) b (missingLeft z u w).site = ⊥ ∧
    hat (update D (z+1)) b (missingRight z u w).site = ⊥ := by
  obtain ⟨ha,hd⟩ := bound_labels hz
  have hL : label D b (z-1) ≠ some false := fun e => by have := ho _ _ ha e; omega
  have hR : label D b (z+1+1) ≠ some true := fun e => by have := ho _ _ e hd; omega
  have l : label (update D z) b (z+1) = if u + 1 > w then some true else some false := by
    rw [label_update hb,Pair.launchLab,ite_eq_left (.inr rfl),hu,hw,← WithBot.coe_add]
    simp only [WithBot.coe_lt_coe,ha,hd,gt_iff_lt]
  have r : label (update D (z+1)) b z = if w + 1 > u then some false else some true := by
    rw [label_update hb,Pair.launchLab,ite_eq_left (.inl (add_sub_cancel_right z 1).symm),
      hu,hw,← WithBot.coe_add]
    simp only [WithBot.coe_lt_coe,ha,hd,gt_iff_lt]
  constructor
  · by_cases h : u + 1 > w
    · rw [missingLeft,ite_eq_left h]
      apply empty
      · rw [l,ite_eq_left h]; simp
      · rw [label_update hb,Pair.launchLab,ite_eq_right (by dsimp; omega)]
        exact hR
    · rw [missingLeft,ite_eq_right h]
      apply empty
      · rw [label_update hb,Pair.launchLab,ite_eq_right (by dsimp; omega),ha]; simp
      · rw [l,ite_eq_right h]; simp
  · by_cases h : w + 1 > u
    · rw [missingRight,ite_eq_left h]
      apply empty
      · rw [label_update hb,Pair.launchLab,ite_eq_right (by dsimp; omega)]
        exact hL
      · dsimp only; rw [sub_add_cancel,r,ite_eq_left h]; simp
    · rw [missingRight,ite_eq_right h]
      apply empty
      · rw [r,ite_eq_right h]; simp
      · rw [label_update hb,Pair.launchLab,ite_eq_right (by dsimp; omega),hd]; simp

lemma difference (h : BoundedRows D) (b : ℝ) (i j : ℤ) (m : Missing)
    (e : launch i (hat D b) = restore (hat (update D j) b) m) :
    last D b i - first D b j = excess D b j m := by
  have he := (swap h b i).symm.trans (last_eq h b i)
  rw [e] at he
  have hh := Pair.value_single (c := m.site) (q := ↑m.score)
    (Exchange.PriceIdentity.gSup_range_finite D.H ((h.up j).shift b)).bddAbove
  have h₁ : value (hat (update D j) b) D.H = ↑(first D b j) := (h.up j).base_eq b
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp (h.cont m.site)
  have he' := hh.symm.trans he
  rw [h₁,← hv,← WithBot.coe_add,← WithBot.coe_max,WithBot.coe_inj] at he'
  rw [excess,← hv,← he']
  change max _ _ - _ = max (m.score + v - _) _
  rw [← max_sub_sub_right,sub_self,max_comm]

lemma paired (h : BoundedRows D) (ho : Sorted D b) (hb : b ∉ exceptions D) : Paired D b := by
  refine ⟨fun _ => outside ho hb,?_⟩
  intro z hz u w hu hw L R
  obtain ⟨ha,hd⟩ := bound_labels hz
  have eu : combined D b z = ↑u := (max_eq_left hz.1.le).trans hu
  have ew : combined D b (z+1) = ↑w := (max_eq_right hz.2.le).trans hw
  have el : launch (z-1) (hat D b) = restore (hat (update D z) b) L := by
    unfold hat
    rw [combined_update,label_update hb]
    exact Pair.boundary_left (vacant D b) ha hd (fun e => by have := ho _ _ ha e; omega) eu ew
  have er : launch (z+1) (hat D b) = restore (hat (update D (z+1)) b) R := by
    unfold hat
    rw [combined_update,label_update hb]
    exact Pair.boundary_right ha hd (fun e => by have := ho _ _ e hd; omega) eu ew
  obtain ⟨hl,hr⟩ := holes hb ho hz eu ew
  exact ⟨hl,hr,el,er,difference h _ _ _ _ el,difference h _ _ _ _ er⟩

end TetrominoDeposition.Sh.Vacancy
