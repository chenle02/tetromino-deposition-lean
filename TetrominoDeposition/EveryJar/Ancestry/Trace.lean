/-
Le Chen. S:jar-parent. Prune the finite height query at the common
leftmost offset. All enclosing horizons give the very same list of keys.
-/
module

public import TetrominoDeposition.EveryJar.Ancestry.Rule
public import TetrominoDeposition.Graphical.Paths

@[expose] public section
noncomputable section

set_option autoImplicit false
open Set

namespace TetrominoDeposition.EveryJar.Ancestry
open Graphical

variable {n : Counts} {b : Marks} {y x : ℤ} {w : Set Time} {t T : Time}

/-- The same choices with physical times, forgetting the arrival indices.
The length counts every decision, including a stay. -/
inductive Line (n : Counts) (b : Marks) : ℤ → Set Time → ℕ → ℤ → Prop
  | stop {y : ℤ} {w : Set Time} (none : ∀ v ∈ w, ¬cover n b y v) : Line n b y w 0 y
  | step {y : ℤ} {w : Set Time} {u : Time} {a : ℤ} {g : Mark} {k : ℕ} {x : ℤ} (last : Last n b y w u a g)
      (tail : Line n b (a + jarOffset g (shift a (jarValue n b false u))) (Ioo 0 u) k x) :
      Line n b y w (k+1) x

lemma window_bounds (e : Bool) (t : Time) : jarWindow e t ⊆ Ioc 0 t := by
  cases e
  · exact Ioo_subset_Ioc_self
  · exact Subset.rfl

lemma value_answer (hn : good n) (b : Marks) (e : Bool) (t : Time) (y : ℤ) :
    Answer raise n b 0 0 y (jarWindow e t) (jarValue n b e t y) := by
  cases e
  · rcases (show (0 : Time) ≤ t from bot_le).eq_or_lt with h | h
    · subst t
      change Answer raise n b 0 0 y (Ioo 0 0) (Function.leftLim (fun s => flow raise n b 0 0 s y) 0)
      rw [leftLim_eq_of_isBot (show IsBot (0 : Time) from fun _ => bot_le)]
      simpa only [Ioo_self, Ioc_self] using flow_answer reads_raise hn b 0 0 0 y
    · exact left_answer reads_raise hn b 0 h y
  · exact flow_answer reads_raise hn b 0 0 t y

/-- Use the index just before the launch. It depends only on its anchor
and physical time, even when the keys are read with a later horizon. -/
private lemma answer_branch (hn : good n) {q : ℕ} (h : Answer raise n b 0 0 y w q) :
    ∃ (l : List (Key × ℤ)) (x : ℤ), Line n b y w l.length x ∧
      Route n b 0 y w (l.map Prod.snd) x q ∧
      ∀ T : Time, (∀ v ∈ w, v ≤ T) → jarTrace n b T y w l x := by
  induction h with
  | leaf no =>
    exact ⟨[], _, .stop no, .stop no, fun _ _ =>
      ⟨rfl, fun _ hv => no _ hv.2.1 (visible_cover hn.1 hv)⟩⟩
  | @node y w u a g last v child ih =>
    let H := shift a (jarValue n b false u)
    let c := jarOffset g H
    let p : Key := (a, Function.leftLim (n a) u)
    have eq (i : ℤ) (hi : i ∈ readers g) : v i = H i := by
      change v i = jarValue n b false u (i + a)
      rw [add_comm i a]
      exact (child i hi).unique reads_raise hn.1 (value_answer hn b false u _)
    have hc : c ∈ readers g := (parent_rule g H).1
    have hq : (raise g (y-a) v : ℤ) = weight g (y-a) c + (v c : ℤ) := by
      rw [reads_raise _ _ last.hit _ _ eq, eq c hc, add_comm]
      exact (parent_rule g H).2.2.2.2.1 _ last.hit
    obtain ⟨l, x, hl, hr, ht⟩ := ih c hc
    refine ⟨(p,c) :: l, x, .step last hl, ?_, ?_⟩
    · rw [hq]
      exact .step last.mem last.fire last.hit last.maximal hc hr
    · intro T hw
      have hu := hw u last.mem
      have hp := arrival_of_ring hn.1 last.fire.1 hu
      have hg : b p = g := last.fire.2
      have hs : stamp n T p = u := hp.2
      have vis : visible n b T y w p := by
        refine ⟨hp.1, hs.symm ▸ last.mem, ?_⟩
        rw [hg]
        exact last.hit
      have hlast : latest n b T y w p := by
        refine ⟨vis, fun i hi => ?_⟩
        rw [hs]
        exact last.maximal _ hi.2.1 (visible_cover hn.1 hi)
      rw [jarTrace, hg, hs]
      exact ⟨hlast, hc, rfl, ht T (fun _ hv => hv.2.le.trans hu)⟩

lemma trace_unique (hn : regular n) {l m : List (Key × ℤ)} {z : ℤ}
    (h : jarTrace n b T y w l x) (h' : jarTrace n b T y w m z) : (l,x) = (m,z) := by
  induction l generalizing m y w with
  | nil =>
    rw [jarTrace] at h
    rcases m with _ | ⟨⟨p,c⟩,m⟩ <;> rw [jarTrace] at h'
    · rw [h.1, h'.1]
    · exact (h.2 p h'.1.1).elim
  | cons pc l ih =>
    obtain ⟨p,c⟩ := pc
    rw [jarTrace] at h
    rcases m with _ | ⟨⟨r,d⟩,m⟩ <;> rw [jarTrace] at h'
    · exact (h'.2 p h.1.1).elim
    · have he := (h.1.2 r h'.1.1).antisymm (h'.1.2 p h.1.1)
      obtain rfl := stamp_injective hn h'.1.1.1 h.1.1.1 he
      obtain rfl := h'.2.2.1.trans h.2.2.1.symm
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ih h.2.2.2 h'.2.2.2)
      rfl

lemma selected_spec (hn : good n) (b : Marks) (e : Bool) (t : Time) (y : ℤ) :
    let p := jarSelected n b e t y
    Line n b y (jarWindow e t) p.1.length p.2 ∧
    Route n b 0 y (jarWindow e t) (p.1.map Prod.snd) p.2 (jarValue n b e t y) ∧
    ∀ T : Time, t ≤ T → jarTrace n b T y (jarWindow e t) p.1 p.2 := by
  obtain ⟨l,x,hl,hr,ht⟩ := answer_branch hn (value_answer hn b e t y)
  have h := ht t fun _ hv => (window_bounds e t hv).2
  have he : jarSelected n b e t y = (l,x) := by
    unfold jarSelected
    split
    · next hw => exact trace_unique hn.1 hw.choose_spec h
    · next hw => exact (hw ⟨(l,x), h⟩).elim
  rw [he]
  exact ⟨hl, hr, fun T hT => ht T (fun _ hv => (window_bounds e t hv).2.trans hT)⟩

theorem trace_iff_selected (hn : good n) (b : Marks) (e : Bool) {t T : Time}
    (ht : t ≤ T) (y : ℤ) (l : List (Key × ℤ)) (x : ℤ) :
    jarTrace n b T y (jarWindow e t) l x ↔ (l,x) = jarSelected n b e t y := by
  have h := (selected_spec hn b e t y).2.2 T ht
  exact ⟨fun hl => trace_unique hn.1 hl h, fun he => by rw [← he] at h; exact h⟩

end TetrominoDeposition.EveryJar.Ancestry
