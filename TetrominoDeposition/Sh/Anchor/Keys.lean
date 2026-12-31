/- Le Chen. The launch index is injective along a history, including stays. -/
module

public import TetrominoDeposition.Sh.Anchor.Base

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Anchor
open Graphical Shells CuttingPlanarity

variable {n m : Counts} {a b c : Layer} {p q : History}

private def key (n : Counts) (d : Decision) : Key :=
  (d.tag.getD (0,true) |>.1, leftLim (n (d.tag.getD (0,true)).1) (-time d.post).toNNReal)

private lemma key_info (hn : regular n) (hab : Span a b) (hp : path n a b p)
    {d : Decision} (hd : d ∈ p.steps) :
    ∃ t, d.post = post t ∧ d.tag = some ((key n d).1,true) ∧
      ring n (key n d).1 t ∧ (key n d).2 = leftLim (n (key n d).1) t := by
  obtain ⟨t,_,_,hr,he,hz⟩ := step_info hn hab hp hd
  have eq : key n d = (p.site (pre t),leftLim (n (p.site (pre t))) t) := by
    simp [key,he,hz,post,time,after]
  exact ⟨t,he,by rw [eq]; exact hz,by rw [eq]; exact hr,by rw [eq]⟩

private lemma key_eq_time (hn : regular n) {i : ℤ} {s t : Time}
    (hs : ring n i s) (ht : ring n i t) (he : leftLim (n i) s = leftLim (n i) t) :
    s = t := by
  rw [← (arrival_of_ring hn hs (le_max_left s t)).2,he,(arrival_of_ring hn ht (le_max_right s t)).2]

private lemma as_map (hn : regular n) (hab : Span a b) (hp : path n a b p) :
    used n p = (p.steps.map (key n)).toFinset := by
  unfold used
  congr 1
  rw [← List.filterMap_eq_map]
  apply List.filterMap_congr rfl
  intro d hd
  obtain ⟨t,_,_,_,_,hz⟩ := step_info hn hab hp hd
  simp [key,hz]

lemma used_card (hn : regular n) (hab : Span a b) (hp : path n a b p) :
    (used n p).card = p.steps.length := by
  have hpw := hp.1.2.2.2.1
  have hd : (p.steps.map (key n)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    refine hpw.imp_of_mem ?_
    intro d e hd he hlt heq
    obtain ⟨s,hs,_,hr,hk⟩ := key_info hn hab hp hd
    obtain ⟨t,ht,_,hr',hk'⟩ := key_info hn hab hp he
    change key n d = key n e at heq
    rw [heq] at hr hk
    exact hlt.ne (hs.trans ((congrArg post (key_eq_time hn hr hr' (hk.symm.trans hk'))).trans ht.symm))
  rw [as_map hn hab hp,List.toFinset_card_of_nodup hd,List.length_map]

lemma used_iff (hn : regular n) (hab : Span a b) (hp : path n a b p) (k : Key) :
    k ∈ used n p ↔ ∃ t : Time, ring n k.1 t ∧ k.2 = leftLim (n k.1) t ∧
      p.Uses (-(t : ℝ)) (k.1,true) := by
  rw [as_map hn hab hp,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨t,he,hz,hr,hk⟩ := key_info hn hab hp hd
    exact ⟨t,hr,hk,d,hd,by rw [he]; rfl,hz⟩
  · rintro ⟨t,_,hk,d,hd,he,hz⟩
    refine ⟨d,hd,?_⟩
    simp [key,hz,he,← hk]

lemma keys_disjoint (hn : regular n) (hab : Span a b) (hp : path n a b p)
    {d : Layer} (hcd : Span c d) (hq : path n c d q) :
    Disjoint (used n p) (used n q) ↔ p.SeparateUses q := by
  rw [Finset.disjoint_left]
  constructor
  · rintro h _ _ ⟨e,he,rfl,hz⟩ f
    obtain ⟨s,hs,hz',hr,hk⟩ := key_info hn hab hp he
    rw [hz'] at hz
    rw [← Option.some.inj hz] at f
    exact h ((as_map hn hab hp).symm ▸ List.mem_toFinset.mpr (List.mem_map_of_mem he) :
      key n e ∈ used n p) ((used_iff hn hcd hq _).mpr ⟨s,hr,hk,by rw [hs] at f; exact f⟩)
  · intro h k h₁ h₂
    obtain ⟨s,hs,he,hp'⟩ := (used_iff hn hab hp _).mp h₁
    obtain ⟨t,ht,hf,hq'⟩ := (used_iff hn hcd hq _).mp h₂
    obtain rfl := key_eq_time hn hs ht (he.symm.trans hf)
    exact h _ _ hp' hq'

theorem ringUse : RingUse := by
  intro n hn a b hab p hp
  exact ⟨used_card hn.1 hab hp,used_iff hn.1 hab hp,
    fun _ _ hcd _ hq => keys_disjoint hn.1 hab hp hcd hq,
    fun _ hm => transfer hn.1 hm.1 hab hp⟩

end TetrominoDeposition.Sh.Anchor
