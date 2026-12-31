/-
Le Chen. T:sh-order, I13e–g. D3. Outward rounding at arbitrary layers leaves the list of
decisions unchanged. Book, Chapter 20. Adapts Sh.AnchorCrossings.ReaderEdges.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.ReaderCodes

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing.Reader

open Shells Shells.Diameter
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds)

open Interior (owed owed_finite)

lemma earlier_time {c d : Layer} (h : time c < time d) : c ≤ d :=
  Prod.Lex.le_iff.mpr (.inl h)

lemma ordered_time {c d : Layer} (h : c ≤ d) : time c ≤ time d :=
  Prod.Lex.monotone_fst _ _ h

lemma gap_left {s : Set ℝ} {t z : ℝ} (hs : s.Finite) (ht : t ∉ s) (hz : z < t) :
    ∃ x : ℚ, z < x ∧ (x:ℝ) < t ∧ ∀ u ∈ s, (x:ℝ) ≤ u → t < u := by
  have hf := (hs.inter_of_left (Iio t)).insert z
  obtain ⟨y,hy,hm⟩ := hf.toFinset.exists_max_image id
    ⟨z,hf.mem_toFinset.mpr (mem_insert _ _)⟩
  have hzy : z ≤ y := hm z (hf.mem_toFinset.mpr (mem_insert _ _))
  have hyt : y < t := by
    rcases hf.mem_toFinset.mp hy with h|h
    · exact h.symm ▸ hz
    · exact h.2
  obtain ⟨x,hx,hxt⟩ := exists_rat_btwn hyt
  refine ⟨x,hzy.trans_lt hx,hxt,fun u hu hxu => ?_⟩
  by_contra! hut
  have hlt : u < t := hut.lt_of_ne (by rintro rfl; exact ht hu)
  have huy : u ≤ y := hm u (hf.mem_toFinset.mpr (.inr ⟨hu,hlt⟩))
  exact hx.not_ge (hxu.trans huy)

private lemma gap_right {s : Set ℝ} {t z : ℝ} (hs : s.Finite) (ht : t ∉ s) (hz : t < z) :
    ∃ x : ℚ, t < x ∧ (x:ℝ) < z ∧ ∀ u ∈ s, u ≤ (x:ℝ) → u < t := by
  have hf := (hs.inter_of_left (Ioi t)).insert z
  obtain ⟨y,hy,hm⟩ := hf.toFinset.exists_min_image id
    ⟨z,hf.mem_toFinset.mpr (mem_insert _ _)⟩
  have hyz : y ≤ z := hm z (hf.mem_toFinset.mpr (mem_insert _ _))
  have hty : t < y := by
    rcases hf.mem_toFinset.mp hy with h|h
    · exact h.symm ▸ hz
    · exact h.2
  obtain ⟨x,htx,hx⟩ := exists_rat_btwn hty
  refine ⟨x,htx,hx.trans_le hyz,fun u hu hux => ?_⟩
  by_contra! htu
  have hlt : t < u := htu.lt_of_ne (by rintro rfl; exact ht hu)
  have hyu : y ≤ u := hm u (hf.mem_toFinset.mpr (.inr ⟨hu,hlt⟩))
  exact hx.not_ge (hyu.trans hux)

variable {q : Strip} {Y : AxisZ} {p : History} {ε : ℝ}

private lemma choose_left (hY : RegularAxis Y) (hε : 0 < ε)
    (hp : p.Valid Y none) (hi : q.inStrip p) :
    ∃ i, before q.a ≤ cut q i Y ∧ cut q i Y ≤ p.first ∧
      time p.first - ε ≤ time (cut q i Y) ∧
      ∀ t ∈ owed Y q.a (q.a+q.d*q.r) p, cut q i Y ≤ before t → p.first ≤ before t := by
  by_cases h : time p.first ∈ times q Y
  · obtain ⟨i,he⟩ := cut_of_time q hp.1 h
    refine ⟨i,?_⟩
    rw [he]
    exact ⟨hi.1,le_rfl,sub_le_self _ hε.le,fun _ _ ht => ht⟩
  have ha : q.a < time p.first :=
    (ordered_time hi.1).lt_of_ne fun he => h ⟨.inl false,he⟩
  have hn : time p.first ∉ owed Y q.a (q.a+q.d*q.r) p := by
    rintro ⟨_,e,he⟩
    exact h (launch_time q hY he)
  obtain ⟨x,hx,hx',hs⟩ :=
    gap_left (owed_finite hY p) hn (max_lt ha (sub_lt_self _ hε))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hx
  exact ⟨(false,.inr (.inl x)),earlier_time h₁,earlier_time hx',h₂.le,
    fun t ht hxt => earlier_time (hs t ht (ordered_time hxt))⟩

private lemma choose_right (hY : RegularAxis Y) (hε : 0 < ε)
    (hp : p.Valid Y none) (hi : q.inStrip p) :
    ∃ j, p.last ≤ cut q j Y ∧ cut q j Y ≤ after (q.a+q.d*q.r) ∧
      time (cut q j Y) ≤ time p.last + ε ∧
      ∀ t ∈ owed Y q.a (q.a+q.d*q.r) p, after t ≤ cut q j Y → after t ≤ p.last := by
  by_cases h : time p.last ∈ times q Y
  · obtain ⟨j,he⟩ := cut_of_time q hp.2.1 h
    refine ⟨j,?_⟩
    rw [he]
    exact ⟨le_rfl,hi.2,le_add_of_nonneg_right hε.le,fun _ _ ht => ht⟩
  have hb : time p.last < q.a+q.d*q.r :=
    (ordered_time hi.2).lt_of_ne fun he => h ⟨.inl true,he.symm⟩
  have hn : time p.last ∉ owed Y q.a (q.a+q.d*q.r) p := by
    rintro ⟨_,e,he⟩
    exact h (launch_time q hY he)
  obtain ⟨x,hx,hx',hs⟩ :=
    gap_right (owed_finite hY p) hn (lt_min hb (lt_add_of_pos_right _ hε))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx'
  exact ⟨(false,.inr (.inl x)),earlier_time hx,earlier_time h₁,h₂.le,
    fun t ht htx => earlier_time (hs t ht (ordered_time htx))⟩

/-- The new endpoints are within ε of the old ones. Every launch owed
between them was already owed on the original path. -/
lemma outward (hY : RegularAxis Y) (hε : 0 < ε)
    (hp : p.Valid Y none) (hi : q.inStrip p) :
    ∃ (i j : Mark) (r : History), r.Across Y none (cut q i Y) (cut q j Y) ∧
      q.inStrip r ∧ r.first ≤ p.first ∧ p.last ≤ r.last ∧
      time p.first - ε ≤ time r.first ∧ time r.last ≤ time p.last + ε ∧
      r.start = p.start ∧ r.steps = p.steps := by
  obtain ⟨i,hi₁,hi₂,hi₃,hl⟩ := choose_left hY hε hp hi
  obtain ⟨j,hj₁,hj₂,hj₃,hr⟩ := choose_right hY hε hp hi
  let r : History := ⟨cut q i Y,cut q j Y,p.start,p.steps⟩
  refine ⟨i,j,r,⟨?_,rfl,rfl⟩,⟨hi₁,hj₂⟩,hi₂,hj₁,hi₃,hj₃,rfl,rfl⟩
  refine ⟨cut_layer q i Y,cut_layer q j Y,hi₂.trans (hp.2.2.1.trans hj₁),hp.2.2.2.1,?_,?_⟩
  · intro d hd
    obtain ⟨had,hb,a,ha,hs⟩ := hp.2.2.2.2.1 d hd
    exact ⟨had,hb.trans hj₁,a,hi₂.trans ha,hs⟩
  · intro a b z ha hb hs
    obtain ⟨t,e,ht,rfl,rfl,rfl⟩ := splice_required.mp hs
    have ho : t ∈ owed Y q.a (q.a+q.d*q.r) p :=
      ⟨⟨ordered_time (hi₁.trans ha),ordered_time (hb.trans hj₂)⟩,e,ht⟩
    exact hp.2.2.2.2.2 _ _ _ (hl t ho ha) (hr t ho hb) hs

end TetrominoDeposition.Sh.Upright.Crossing.Reader
