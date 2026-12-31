/-
Le Chen. I5, Chapter 20. Port of SQ1 Q6f, Chapter 20. Read the original launch keys from
a path, even when its endpoints include both layers. The key map follows Sh.Anchor.Keys.
-/
module

public import TetrominoDeposition.Sh.UprightRate.DisjointBasic
public import TetrominoDeposition.Cell.PowerReturnExclude

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Gain

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

open Cell
open Shells CuttingPlanarity BarTest
open Anchor (pre post axis Span span_pre used step_info)
open Function
open scoped Classical

namespace BK

open Cell.Competition Cell.DisjCert

variable {n : Counts} {a b : Layer} {p : History} {s t : Time} {d : Decision}

def index (n : Counts) (d : Decision) : Key :=
  ((d.tag.getD (0,true)).1, leftLim (n (d.tag.getD (0,true)).1) (-time d.post).toNNReal)

lemma index_eq (hn : regular n) (hab : Span a b) (hp : path n a b p) :
    used n p = (p.steps.map (index n)).toFinset := by
  unfold used
  congr 1
  rw [← List.filterMap_eq_map]
  apply List.filterMap_congr rfl
  intro e he
  obtain ⟨_,_,_,_,_,hz⟩ := step_info hn hab hp he
  simp [index,hz]

lemma window_key (hn : regular n) (hab : Span a b) (hp : path n a b p)
    (hl : -(t:ℝ) ≤ time a) (hr : time b ≤ -(s:ℝ)) (hq : ∀ z, ¬ring n z s)
    (hd : d ∈ p.steps) :
    ObsIn n s t (index n d) ∧ d.post = post (stamp n t (index n d)) := by
  obtain ⟨u,h₁,h₂,hu,he,hz⟩ := step_info hn hab hp hd
  have u₁ : time a ≤ -(u:ℝ) := Prod.Lex.monotone_fst _ _ h₁
  have u₂ : -(u:ℝ) ≤ time b := Prod.Lex.monotone_fst _ _ h₂
  have hs : s < u := lt_of_le_of_ne (NNReal.coe_le_coe.mp (by linarith)) (by
    rintro rfl
    exact hq _ hu)
  have ht : u ≤ t := NNReal.coe_le_coe.mp (by linarith)
  have eq : index n d = (p.site (pre u),leftLim (n (p.site (pre u))) u) := by
    simp [index,he,hz,post,time,after]
  rw [eq]
  obtain ⟨hx,hy⟩ := arrival_of_ring hn hu ht
  exact ⟨⟨(hn _).2.1.le_leftLim hs,hx⟩,he.trans (congrArg post hy.symm)⟩

lemma post_earlier {s t : Time} (h : post t < post s) : pre t < pre s := by
  have hm : -(t:ℝ) ≤ -(s:ℝ) := Prod.Lex.monotone_fst _ _ h.le
  have hne : -(t:ℝ) ≠ -(s:ℝ) := by
    intro e
    exact h.ne (congrArg after e)
  exact Prod.Lex.toLex_lt_toLex.mpr (.inl (lt_of_le_of_ne hm hne))

lemma lead {l r : List Decision} (hn : regular n) (hab : Span a b)
    (hp : path n a b p) (he : p.steps = l ++ d :: r) :
    (index n d).1 = p.start + CuttingPlanarity.delta l ∧ |d.move| ≤ 1 := by
  have hd : d ∈ p.steps := by simp [he]
  obtain ⟨t,_,_,_,ht,hz⟩ := step_info hn hab hp hd
  have ho := hp.1.2.2.2.1
  rw [he] at ho
  obtain ⟨_,ho',hc⟩ := List.pairwise_append.mp ho
  have h₁ : past l (pre t) = l := by
    refine List.filter_eq_self.mpr fun e he' => decide_eq_true ?_
    have hlt : e.post < d.post := hc e he' d List.mem_cons_self
    obtain ⟨u,_,_,_,hu,_⟩ := step_info hn hab hp (show e ∈ p.steps by simp [he,he'])
    rw [ht,hu] at hlt
    rw [hu]
    have hne := post_earlier hlt
    exact Prod.Lex.toLex_le_toLex.mpr (.inl (show -(u:ℝ) < -(t:ℝ) by
      apply lt_of_le_of_ne (Prod.Lex.monotone_fst _ _ hlt.le)
      exact fun e => hne.ne (congrArg Shells.before e)))
  have h₂ : past (d::r) (pre t) = [] := by
    refine List.filter_eq_nil_iff.mpr fun e he' => ?_
    have hle : d.post ≤ e.post := by
      rcases List.mem_cons.mp he' with rfl | hm
      · exact le_rfl
      · exact ((List.pairwise_cons.mp ho').1 _ hm).le
    have hlt : pre t < e.post := lt_of_lt_of_le (ht.symm ▸ pre_lt_post _) hle
    simp [hlt.not_ge]
  constructor
  · change (d.tag.getD (0,true)).1 = _
    rw [hz]
    change p.site (pre t) = _
    rw [site_delta hp.1.2.2.2.1,he,show past (l ++ d::r) (pre t) = l by
      unfold CuttingPlanarity.past at *
      rw [List.filter_append,h₁,h₂,List.append_nil]]
  · have h := (hp.1.2.2.2.2.1 d hd).1
    simp [Decision.Allowed,hz,(cell_data true).2.1] at h
    rw [abs_le]
    omega

/-- A stay pays one and a move 3/4. -/
lemma read_move (j : ℤ) (h : Profile ℝ) {d : Decision} {i : ℤ}
    (ht : d.tag = some (i,true)) (hc : |d.move| ≤ 1) :
    h (j+d.move) + (Bar.actionReward d : ℝ) / 4 ≤ paidRow (j,true) h j := by
  have e : (Bar.actionReward d : ℝ) / 4 = if d.move = 0 then 1 else 3/4 := by
    have hr : d.move ∈ readers (Cell.cell true) := by
      rw [(cell_data true).2.1]
      simp only [ite_true,Finset.mem_insert,Finset.mem_singleton]
      rw [abs_le] at hc
      omega
    simp only [Bar.actionReward,ht]
    rw [PathProof.table true _ hr]
    split <;> norm_num
  rw [e]
  simp only [paidRow,ite_true,step_cell,add_zero]
  rw [abs_le] at hc
  rcases (show d.move = -1 ∨ d.move = 0 ∨ d.move = 1 by omega) with h' | h' | h' <;> rw [h']
  · exact (show _ ≤ h (j-1) + 3/4 by simp [sub_eq_add_neg]).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · simp
  · exact (show _ ≤ h (j+1) + 3/4 by simp).trans
      ((le_max_right _ _).trans (le_max_right _ _))

lemma pay_tail (hn : regular n) (hab : Span a b) (hp : path n a b p)
    {l r : List Decision} (he : p.steps = l ++ r) :
    ((r.map Bar.actionReward).sum : ℝ) / 4 ≤
      (Competition.letters full (r.map (index n))).foldr paidRow
        (initialLine 0) (p.start + CuttingPlanarity.delta l) := by
  induction r generalizing l with
  | nil => simp [Competition.letters,initialLine]
  | cons d r ih =>
    obtain ⟨hx,hm⟩ := lead hn hab hp he
    obtain ⟨_,_,_,_,_,ht⟩ := step_info hn hab hp (show d ∈ p.steps by simp [he])
    have h := ih (l := l ++ [d]) (by simp [he])
    rw [delta_append,show CuttingPlanarity.delta [d] = d.move by simp [CuttingPlanarity.delta],
      ← add_assoc,← hx] at h
    rw [← hx,List.map_cons,List.sum_cons,Int.cast_add,add_div,add_comm]
    exact (add_le_add_left h _).trans (read_move _ _ ht hm)

lemma certify (hn : regular n) (hab : Span a b) (hp : path n a b p)
    (hl : -(t:ℝ) ≤ time a) (hr : time b ≤ -(s:ℝ)) (hq : ∀ z, ¬ring n z s) {u : ℝ}
    (hu : u ≤ pay p) :
    PaidCert n full p.start s t u (used n p) := by
  rw [index_eq hn hab hp]
  refine ⟨?_,_,fun _ => List.mem_toFinset.symm,?_,?_⟩
  · intro k hk
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    exact (window_key hn hab hp hl hr hq he).1
  · rw [List.pairwise_map]
    refine hp.1.2.2.2.1.imp_of_mem ?_
    intro d e hd he hlt
    rw [(window_key hn hab hp hl hr hq hd).2,(window_key hn hab hp hl hr hq he).2] at hlt
    have hle := Prod.Lex.monotone_fst _ _ hlt.le
    apply NNReal.coe_lt_coe.mp
    exact neg_lt_neg_iff.mp (lt_of_le_of_ne hle fun h => hlt.ne (congrArg after h))
  · have h := pay_tail hn hab hp (l := []) (r := p.steps) rfl
    simp only [CuttingPlanarity.delta,List.map_nil,List.sum_nil,add_zero] at h
    exact hu.trans h

open Cell.Return

/-- The original decisions certify the enlarged interval. This also
covers a pre-to-post path of duration zero at a non-grid launch. -/
lemma round_cert {L w : ℕ} {s₀ : Time} {i : ℤ} {v g : ℝ} (hn : good n)
    (hq : ∀ (j : ℕ) (y : ℤ), ¬ring n y (s₀+j)) (hv : 0 ≤ v)
    (hp : fast n v s₀ (L : Time) i w g p) :
    ∃ r ∈ places i w L, PaidCert n full r.1 (s₀ + (r.2.1 : Time)) (s₀ + (r.2.2 : Time))
      (v * ((r.2.2 - r.2.1 : ℕ) : ℝ) + (g - 2*v)) (used n p) := by
  obtain ⟨a,b,hab,hp',hi,hpay⟩ := hp
  let σ := (-time b).toNNReal
  let τ := (-time a).toNNReal
  have h₁ : time b ≤ -(s₀ : ℝ) := Prod.Lex.monotone_fst _ _ hab.2.2
  have h₂ : -((s₀ + (L : Time) : Time) : ℝ) ≤ time a := Prod.Lex.monotone_fst _ _ hab.2.1
  have h₃ : time a ≤ time b := Prod.Lex.monotone_fst _ _ hab.1.2.2.1
  have hs : (σ : ℝ) = -time b := Real.coe_toNNReal _ (by linarith [s₀.coe_nonneg])
  have ht : (τ : ℝ) = -time a := Real.coe_toNNReal _ (by linarith [s₀.coe_nonneg])
  have hst : s₀ ≤ σ := NNReal.coe_le_coe.mp (by linarith)
  have htt : τ ≤ s₀ + (L : Time) := NNReal.coe_le_coe.mp (by linarith)
  have hστ : σ ≤ τ := NNReal.coe_le_coe.mp (by linarith)
  refine ⟨(p.start,gridLo s₀ σ,gridHi s₀ τ),mem_places hi (gridLo_le_gridHi hst hστ)
    (gridHi_le htt),certify hn.1 hab.1 hp' ?_ ?_ (hq _) ?_⟩
  · exact (neg_le_neg (NNReal.coe_le_coe.mpr (le_gridHi τ))).trans (by linarith)
  · exact le_trans (by linarith) (neg_le_neg (NNReal.coe_le_coe.mpr (gridLo_le hst)))
  · apply grid_reward hv hst hστ
    rw [ht,hs]
    simpa only [neg_sub_neg] using hpay

end BK

end TetrominoDeposition.Sh.Upright.Gain
