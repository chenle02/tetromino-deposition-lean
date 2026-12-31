/- Le Chen. T:sh-order (U2). -/
module

public import TetrominoDeposition.Sh.Maxima

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Cell

variable {n : Counts} {b : Bits} {s r t : Time} {w : Set Time}
  {x y z q : ℤ} {cs : List ℤ} {ρ u v : ℝ}

namespace Square

abbrev sq : Mark := (10,false)
abbrev M : Marks := fun _ => sq

lemma data : footprint sq = {0,1} ∧ readers sq = {0,1} ∧
    ∀ j ∈ footprint sq, weight sq j 0 = 2 ∧ weight sq j 1 = 2 := by decide

lemma row {j : ℤ} (hj : j ∈ footprint sq) (V : Profile ℝ) :
    realStep sq j V = max (V 0 + 2) (V 1 + 2) := by
  have hw := data.2.2 j hj
  unfold realStep
  rw [data.2.1]
  simp only [Finset.coe_insert,Finset.coe_singleton,image_insert_eq,image_singleton,
    hw.1,hw.2,Int.cast_ofNat]
  rw [csSup_insert (by simp) (by simp),csSup_singleton]

def env (d : ℝ) (h : Profile ℝ) (i : ℤ) := 2 * max (h (i-1)) (h i) + d

abbrev Anchor (n : Counts) (s : Time) (h : Profile ℝ) :=
  Answer (step 1) n (marks full) s h

lemma covered {a : ℤ} {t : Time} (hr : ring n a t) (hx : x = a ∨ x = a+1) :
    cover n M x t := by
  exact ⟨a,sq,⟨hr,rfl⟩,by rw [data.1]; simp; omega⟩

/-- Windows encountered by the recursion include every time strictly
between their base and any element, regardless of the upper endpoint. -/
def Interval (s : Time) (w : Set Time) :=
  ∀ t ∈ w, s < t ∧ Ioo s t ⊆ w

lemma open_interval (s t : Time) : Interval s (Ioo s t) :=
  fun _ hu => ⟨hu.1,fun _ hv => ⟨hv.1,hv.2.trans hu.2⟩⟩

variable {h : Profile ℝ} {a : ℤ}

/-- At the last square launch, the other anchor of this column has no
ring at that time and no later ring in the window. -/
lemma other (hn : regular n) (hw : Interval s w) (l : Last n M x w t a sq)
    (hy : x = y ∨ x = y+1) (hne : y ≠ a) (ha : Anchor n s h y (Ioo s t) v) :
    Anchor n s h y w v := by
  apply Answer.window ha
  intro r hr
  have hring := cover_iff.mp hr
  refine ⟨fun h => (hw t l.mem).2 h, fun h => ⟨(hw r h).1,?_⟩⟩
  refine lt_of_le_of_ne (l.maximal r h (covered hring hy)) ?_
  rintro rfl
  exact hne (same_launch hn l.fire (show fires n M y _ sq from ⟨hring,rfl⟩)).1

def triple (p q r : ℝ) : Profile ℝ :=
  fun c => if c = -1 then p else if c = 0 then q else r

def update (p q r : ℝ) := max (q+1) (max (p+1) (r+1))

lemma changed (l : Last n M x w t a sq) (hx : x = a ∨ x = a+1)
    {p q r : ℝ} (hp : Anchor n s h (a-1) (Ioo s t) p)
    (hq : Anchor n s h a (Ioo s t) q) (hr : Anchor n s h (a+1) (Ioo s t) r) :
    Anchor n s h a w (update p q r) := by
  have hl : Last n (marks full) a w t a (cell true) :=
    ⟨l.mem,⟨l.fire.1,rfl⟩,by simp [(cell_data true).1],
      fun v hv hc => l.maximal v hv (covered (cover_iff.mp hc) hx)⟩
  have he : update p q r = step 1 (cell true) (a-a) (triple p q r) := by
    norm_num [step_cell,triple,update]
  rw [he]
  refine Answer.node hl _ ?_
  intro c hc
  simp [(cell_data true).2.1] at hc
  rcases hc with rfl|rfl|rfl
  · simpa [triple,sub_eq_add_neg] using hp
  · simpa [triple] using hq
  · simpa [triple] using hr

lemma combine (p q r d : ℝ) :
    max (2 * max p q + d + 2) (2 * max q r + d + 2) = 2 * update p q r + d := by
  unfold update
  simp only [max_def]
  split_ifs <;> linarith

/-- Match each physical answer to two anchor answers. The two recursive
columns share the same middle anchor immediately before the launch. -/
lemma represent (hn : regular n) {d : ℝ}
    (A : Answer realStep n M s (env d h) x w v) (hw : Interval s w) :
    ∃ p q, Anchor n s h (x-1) w p ∧ Anchor n s h x w q ∧ v = 2 * max p q + d := by
  induction A with
  | @leaf x w no =>
    refine ⟨h (x-1), h x, Answer.leaf ?_, Answer.leaf ?_, rfl⟩
    · exact fun t ht hc => no t ht (covered (cover_iff.mp hc) (.inr (by omega)))
    · exact fun t ht hc => no t ht (covered (cover_iff.mp hc) (.inl rfl))
  | @node x w t a g l V _ ih =>
    have hg : g = sq := l.fire.2.symm
    subst g
    have hx : x = a ∨ x = a+1 := by
      have hj := l.hit
      simp [data.1] at hj
      omega
    obtain ⟨p,q,hp,hq,h0⟩ := ih 0 (by simp [data.2.1]) (open_interval s t)
    obtain ⟨q',r,hq',hr,h1⟩ := ih 1 (by simp [data.2.1]) (open_interval s t)
    simp only [add_zero,add_sub_cancel_right] at hp hq hq'
    have he : q = q' := Answer.unique hq (reads_step 1) hn hq'
    subst q'
    have hnew := changed l hx hp hq hr
    rw [row l.hit,h0,h1,combine]
    rcases hx with rfl | rfl
    · refine ⟨p,_,other hn hw l (.inr (by omega)) (by omega) hp,hnew,?_⟩
      rw [max_eq_right (show p ≤ update p q r from
        (show p ≤ p+1 by linarith).trans ((le_max_left _ _).trans (le_max_right _ _)))]
    · rw [add_sub_cancel_right]
      refine ⟨_,r,hnew,other hn hw l (.inl rfl) (by omega) hr,?_⟩
      rw [max_eq_left (show r ≤ update p q r from
        (show r ≤ r+1 by linarith).trans ((le_max_right _ _).trans (le_max_right _ _)))]

lemma envelope (hn : good n) (d : ℝ) (h : Profile ℝ) (s t : Time) (x : ℤ) :
    flow realStep n M s (env d h) t x = env d (run 1 n full s h t) x := by
  obtain ⟨p,q,hp,hq,eq⟩ := represent hn.1 (flow_answer reads_real hn M s (env d h) t x)
    (fun _ hu => ⟨hu.1, fun _ hv => ⟨hv.1,hv.2.le.trans hu.2⟩⟩)
  rw [eq, Answer.unique hp (reads_step 1) hn.1 (flow_answer (reads_step 1) hn _ _ _ _ _),
    Answer.unique hq (reads_step 1) hn.1 (flow_answer (reads_step 1) hn _ _ _ _ _)]
  rfl

end Square

end TetrominoDeposition.Sh
