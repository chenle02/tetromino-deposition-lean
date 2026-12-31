/-
Translation and finite dependence are pathwise statements. Compare
actual marked points inside a query window, allowing arbitrary earlier
counts and arbitrary unused marks in either input.
-/
module

public import TetrominoDeposition.Graphical.Uniqueness

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Graphical

variable {A : Type} {F : Rule A} {n n' : Counts} {b b' : Marks} {h h' : Profile A}
  {s t u : Time} {a x : ℤ} {g : Mark} {w : Set Time} {y : A}

lemma regular_shift (hn : regular n) (d : ℤ) : regular (shift d n) := by
  intro a
  obtain ⟨h₀, hm, hc, hf, hj⟩ := hn (a+d)
  refine ⟨h₀, hm, hc, hf, fun v hv => ⟨(hj v hv).1, fun i hi => ?_⟩⟩
  exact (hj v hv).2 (i+d) (fun he => hi (add_right_cancel he))

lemma cover_shift (d : ℤ) :
    cover (shift d n) (shiftMarks d b) (x-d) u ↔ cover n b x u := by
  constructor
  · rintro ⟨i, g, hi, hj⟩
    exact ⟨i+d, g, hi, by rwa [show x-(i+d) = x-d-i by omega]⟩
  · rintro ⟨i, g, hi, hj⟩
    refine ⟨i-d, g, ?_, by rwa [show x-d-(i-d) = x-i by omega]⟩
    change fires n b (i-d+d) u g
    rwa [sub_add_cancel]

lemma Last.translate (l : Last n b x w u a g) (d : ℤ) :
    Last (shift d n) (shiftMarks d b) (x-d) w u (a-d) g := by
  refine ⟨l.mem, ?_, ?_, fun v hv hc => l.maximal v hv ((cover_shift d).mp hc)⟩
  · change fires n b (a-d+d) u g
    rw [sub_add_cancel]
    exact l.fire
  · rw [show x-d-(a-d) = x-a by omega]
    exact l.hit

lemma Answer.translate (hy : Answer F n b s h x w y) (d : ℤ) :
    Answer F (shift d n) (shiftMarks d b) s (shift d h) (x-d) w y := by
  induction hy with
  | @leaf x w no =>
    have val : shift d h (x-d) = h x := by simp [shift]
    rw [← val]
    exact .leaf fun v hv hc => no v hv ((cover_shift d).mp hc)
  | @node x w u a g l v child ih =>
    have hc : ∀ c ∈ readers g, Answer F (shift d n) (shiftMarks d b) s (shift d h)
        (a-d+c) (Ioo s u) (v c) := by
      intro c hmem
      rw [show a-d+c = a+c-d by omega]
      exact ih c hmem
    have ans := Answer.node (l.translate d) v hc
    rwa [show x-d-(a-d) = x-a by omega] at ans

lemma translate_flow (hF : Reads F) (hn : good n) (b : Marks) (d : ℤ) (s : Time)
    (h : Profile A) (t : Time) :
    flow F (shift d n) (shiftMarks d b) s (shift d h) t = shift d (flow F n b s h t) := by
  funext x
  have ans := (flow_answer hF hn b s h t (x+d)).translate d
  rw [add_sub_cancel_right] at ans
  exact ans.flow_eq hF (regular_shift hn.1 d)

def agree (n : Counts) (b : Marks) (n' : Counts) (b' : Marks)
    (x : ℤ) (k : ℕ) (w : Set Time) : Prop :=
  ∀ a : ℤ, |a-x| ≤ 4 * (k : ℤ) → ∀ u ∈ w, ∀ g, fires n b a u g ↔ fires n' b' a u g

lemma anchor_near (hj : x-a ∈ footprint g) (k : ℕ) : |a-x| ≤ 4 * ((k+1 : ℕ) : ℤ) := by
  have := Finset.mem_Icc.mp (footprint_range _ _ hj)
  rw [abs_le]
  omega

lemma cover_agree {k : ℕ} (hp : agree n b n' b' x (k+1) w) (hu : u ∈ w) :
    cover n b x u ↔ cover n' b' x u := by
  constructor
  · rintro ⟨a, g, ha, hj⟩
    exact ⟨a, g, (hp a (anchor_near hj k) u hu g).mp ha, hj⟩
  · rintro ⟨a, g, ha, hj⟩
    exact ⟨a, g, (hp a (anchor_near hj k) u hu g).mpr ha, hj⟩

lemma child_near {k : ℕ} {c z : ℤ} (hj : x-a ∈ footprint g) (hc : c ∈ readers g)
    (hz : |z-(a+c)| ≤ 4 * (k : ℤ)) : |z-x| ≤ 4 * ((k+1 : ℕ) : ℤ) := by
  have hd := child_distance hj hc
  rw [abs_le] at hd hz ⊢
  omega

/-- w can be any earlier query window inside (s,t], closed at the top
or strictly before the last inspected point. -/
lemma Answer.copy (hy : Answer F n b s h x w y) (hw : w ⊆ Ioc s t)
    (k : ℕ) (hd : ¬chain n s k x w)
    (hh : ∀ z : ℤ, |z-x| ≤ 4 * (k : ℤ) → h z = h' z)
    (hp : agree n b n' b' x k (Ioc s t)) : Answer F n' b' s h' x w y := by
  induction k generalizing x w y with
  | zero => exact (hd trivial).elim
  | succ k ih =>
    cases hy with
    | leaf no =>
      rw [hh x (by simp; omega)]
      exact .leaf fun u hu hc => no u hu ((cover_agree hp (hw hu)).mpr hc)
    | @node _ _ u a g l v child =>
      have l' : Last n' b' x w u a g :=
        ⟨l.mem, (hp a (anchor_near l.hit k) u (hw l.mem) g).mp l.fire, l.hit,
          fun r hr hc => l.maximal r hr ((cover_agree hp (hw hr)).mpr hc)⟩
      refine .node l' v (fun c hc => ?_)
      refine ih (child c hc) ?_ (l.shorter hd hc) (fun z hz => hh z (child_near l.hit hc hz))
        (fun z hz => hp z (child_near l.hit hc hz))
      exact fun _ hr => ⟨hr.1, hr.2.le.trans (hw l.mem).2⟩

theorem local_flow (hF : Reads F) (hn : good n) (b : Marks) : Locality (flow F) n b := by
  intro s t _ x k hd n' b' h h' hn' hh hp r hr
  have hw : Ioc s r ⊆ Ioc s t := fun _ hu => ⟨hu.1, hu.2.trans hr.2⟩
  have ans := (flow_answer hF hn b s h r x).copy hw k
    (fun hc => hd (chain_mono hc hw)) hh hp
  exact (ans.flow_eq hF hn'.1).symm

theorem flow_evolves [TopologicalSpace A] [T2Space A] (hF : Reads F)
    (hn : good n) (b : Marks) : Evolves F (flow F) n b :=
  ⟨fun s h => ⟨flow_solution hF hn b s h, fun _ hs => flow_unique hF hn hs⟩,
    fun _ _ _ hrs hst h => flow_comp hF hn b h hrs hst,
    translate_flow hF hn b, local_flow hF hn b⟩

end TetrominoDeposition.Graphical
