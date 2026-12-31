/- Le Chen. T:sh-order (U2). -/
module

public import TetrominoDeposition.Sh.Scale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Cell

variable {n : Counts} {b : Bits} {s r t : Time} {w : Set Time}
  {x y z q : ℤ} {cs : List ℤ} {ρ u v : ℝ}

namespace Upright

abbrev bar : Mark := (1,true)
abbrev M : Marks := fun _ => bar

lemma data : footprint bar = {0} ∧ readers bar = {-1,0,1} ∧
    ∀ c ∈ readers bar, weight bar 0 c = if c = 0 then 4 else 3 := by decide

lemma cover_bar {a : ℤ} {t : Time} : cover n M a t ↔ ring n a t := by
  constructor
  · rintro ⟨i,g,⟨h,rfl⟩,ha⟩
    change a-i ∈ footprint bar at ha
    rw [data.1, Finset.mem_singleton, sub_eq_zero] at ha
    exact ha.symm ▸ h
  · intro h
    exact ⟨a,bar,⟨h,rfl⟩,by simp [data.1]⟩

lemma same_read : readers (cell true) = readers bar := by
  rw [(cell_data true).2.1,data.2.1]
  rfl

lemma cons_pay (c : ℤ) (hc : c ∈ readers bar) (q : ℤ) (cs : List ℤ)
    (eq : (q:ℝ)/4 = reward (3/4) cs) :
    ((weight bar 0 c + q : ℤ) : ℝ)/4 = reward (3/4) (c :: cs) := by
  rw [Int.cast_add,add_div,eq,data.2.2 c hc]
  by_cases he : c = 0 <;> simp [reward,he] <;> ring

lemma forward (h : Route n M s y w cs x q) :
    moves (3/4) n full s y w cs x ((q:ℝ)/4) := by
  induction h with
  | stop no =>
    exact ⟨⟨0,.stop fun v hv h => no v hv (cover_bar.mpr (cover_iff.mp h))⟩,by simp [reward]⟩
  | @step y w a i g c cs x q hu fire hit last read _ ih =>
    have hg : g = bar := fire.2.symm
    subst g
    rw [data.1,Finset.mem_singleton] at hit
    obtain ⟨⟨k,hk⟩,eq⟩ := ih
    refine ⟨⟨_,.step hu (a:=i) (g:=cell true) ⟨fire.1,rfl⟩ ?_ ?_ ?_ hk⟩,?_⟩
    · rw [hit,(cell_data true).1]; simp
    · exact fun v hv h => last v hv (cover_bar.mpr (cover_iff.mp h))
    · rwa [same_read]
    · rw [hit]; exact cons_pay _ read _ _ eq

lemma backward (h : Route n (marks full) s y w cs x q) :
    ∃ k : ℤ, Route n M s y w cs x k ∧ (k:ℝ)/4 = reward (3/4) cs := by
  induction h with
  | stop no =>
    exact ⟨0,.stop fun v hv h => no v hv (cover_iff.mpr (cover_bar.mp h)),by simp [reward]⟩
  | @step y w a i g c cs x q hu fire hit last read _ ih =>
    have hg : g = cell true := fire.2.symm
    subst g
    rw [(cell_data true).1,Finset.mem_singleton] at hit
    rw [same_read] at read
    obtain ⟨k,hk,eq⟩ := ih
    refine ⟨_,.step hu (a:=i) (g:=bar) ⟨fire.1,rfl⟩ ?_ ?_ read hk,?_⟩
    · rw [hit,data.1]; simp
    · exact fun v hv h => last v hv (cover_iff.mpr (cover_bar.mp h))
    · rw [hit]; exact cons_pay _ read _ _ eq

lemma scale : Rescale (3/4) full M 4 := by
  intro n s y w cs x v
  constructor
  · rintro ⟨⟨q,h⟩,rfl⟩
    obtain ⟨k,hk,eq⟩ := backward h
    exact ⟨k,hk,eq.symm⟩
  · rintro ⟨q,hq,rfl⟩
    exact forward hq

lemma profile (hn : good n) (s : Time) (h : Profile ℝ) (t : Time) (i : ℤ) :
    flow realStep n M s (fun j => 4 * h j) t i = 4 * run (3/4) n full s h t i := by
  have A := profile_max (b := M) (s := s) (t := t) (y := i) hn (fun j => 4 * h j)
  have B := run_max (ρ := 3/4) (b := full) (s := s) (t := t) (y := i) hn h
  apply le_antisymm
  · obtain ⟨⟨cs,x,q⟩,hp,he⟩ := A.1
    have H := B.2 (show h x + (q:ℝ)/4 ∈ _ from ⟨x,_,cs,forward hp,rfl⟩)
    rw [← he]
    change 4 * h x + (q:ℝ) ≤ _
    linarith
  · obtain ⟨x,v,cs,hv,he⟩ := B.1
    obtain ⟨q,hq,rfl⟩ := (scale _ _ _ _ _ _ _).1 hv
    have H : 4 * h x + (q:ℝ) ≤ _ := A.2 ⟨(cs,x,q),hq,rfl⟩
    rw [he]
    linarith

end Upright

open Upright in
theorem barConversion : BarConversion := by
  constructor
  · intro n s y w cs x q
    refine ⟨forward,fun h => ?_⟩
    obtain ⟨k,hk,eq⟩ := (scale _ _ _ _ _ _ _).1 h
    have he : (q:ℝ) = k := by linarith
    rwa [Int.cast_injective he]
  intro n hn
  refine ⟨fun s h t _ i => profile hn s h t i,fun _ _ hst _ _ =>
    scale.kernel (by norm_num) hn hst,?_,?_⟩
  · intro t u i
    simp only [xi,mul_assoc]
    rw [profile hn 0 (fun j => u*j),mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  · intro he z w side u
    rw [score, scale.offer_set (by norm_num) hn]
    have hm := score_is_max (b:=M) (side:=side) (z:=z) (w:=w) (u:=4*u) hn he
    apply IsGreatest.csSup_eq
    refine ⟨mem_image_of_mem _ hm.1,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    exact div_le_div_of_nonneg_right (hm.2 ha) (by norm_num)

end TetrominoDeposition.Sh
