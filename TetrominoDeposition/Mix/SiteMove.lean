/-
Le Chen. Units B3 and B4 of plan (c): where a path is, after a change of the clocks in a box.
A path of one input is one of the other, or it has a first and a last meeting with the box.
The displacement test bounds a path in both directions. Book, Chapter 19, L:mix-count and
L:mix-pair, the tests on displacement.
-/
module

public import TetrominoDeposition.Mix.SlabGood
public import TetrominoDeposition.Mix.ReplaceBox

@[expose] public section
noncomputable section

open Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good ring)

variable {d W R D : ℝ} {n n' : Counts} {w w' : Noise} {a b r s t u₀ T : Time} {e : Bool}
  {x x₀ y z i : ℤ} {c : List ℤ} {q : ℝ}

/-- The displacement test read backwards: a path that ends within D of i starts within D + 30 R of
i, if the test holds at all sites up to one further. -/
lemma RedrawTest.back {Y : Finset ℤ} (h : RedrawTest R r t Y n w) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hR : 0 ≤ R) (hY : ∀ v : ℤ, |(v:ℝ) - i| ≤ D + 30 * R + 1 → v ∈ Y) (hz : |(z:ℝ) - i| ≤ D)
    {u : Time} (hr : r ≤ s) (hu : u ≤ t) (hb : before e s u) (k : NoiseRoute d n w s e u x c z q) :
    |(x:ℝ) - i| ≤ D + 30 * R := by
  have test : ∀ {e u} {x : ℤ} {c q}, |(x:ℝ) - i| ≤ D + 30 * R + 1 → before e s u → u ≤ t →
      NoiseRoute d n w s e u x c z q → |(x:ℝ) - i| ≤ D + 30 * R := by
    intro e u x c q hx hb hu k
    have h1 := (h.calmer hd hd1 (hY x hx) ⟨hr.trans (before_le hb),hu⟩ ⟨hr,before_le hb⟩ k).1
    calc |(x:ℝ) - i| = |((z:ℝ) - i) - (z - x)| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (add_le_add hz h1)
  induction k with
  | stop _ => linarith
  | @step e u x v j rest y q hv hit last hj tail ih =>
    have hv' := window_bounds hv
    refine test ?_ hb hu (.step hv hit last hj tail)
    have h1 := ih hz (hv'.2.trans hu) hv'.1 test
    have h2 : |(j:ℝ)| ≤ 1 := by rcases hj with rfl | rfl | rfl <;> simp
    calc |(x:ℝ) - i| = |(((x+j : ℤ):ℝ) - i) - j| := by push_cast; ring_nf
      _ ≤ _ := (abs_sub _ _).trans (add_le_add h1 h2)

lemma window_top {v : Time} (hv : v ∈ window e u₀ t) : v ∈ window true u₀ v :=
  ⟨(window_bounds hv).1,le_rfl⟩

section Pair

variable (hw : ∀ i, IsCadlag (w i)) (hw' : ∀ i, IsCadlag (w' i))
  (S : SameOutside a b x₀ W n n' w w')

include hw hw' S

lemma SameOutside.low (hb : before e u₀ t) (ht : t ≤ a) (k : NoiseRoute d n' w' u₀ e t x c y q) :
    NoiseRoute d n w u₀ e t x c y q :=
  k.same hw' hw (fun z v _ hv => (S.1 z v (Or.inr (Or.inl hv))).symm)
    (fun z s t _ hst ht => (S.2 z s t hst (Or.inr (Or.inl ht))).symm) hb ht

lemma SameOutside.high (hb : before e u₀ t) (hu : b ≤ u₀) (k : NoiseRoute d n' w' u₀ e t x c y q) :
    NoiseRoute d n w u₀ e t x c y q :=
  k.same hw' hw (fun z v hv _ => (S.1 z v (Or.inr (Or.inr (hu.trans_lt hv)))).symm)
    (fun z s t hs hst _ => (S.2 z s t hst (Or.inr (Or.inr (hu.trans hs)))).symm) hb le_rfl

/-- The first part of a path at an unchanged site. -/
lemma SameOutside.wait (hx : ¬ |(x:ℝ) - x₀| ≤ W) (hb : before e s t) :
    topValue e (w' x) t - w' x s = topValue e (w x) t - w x s :=
  (top_same (hw x) (hw' x) hb fun v hv _ => S.2 x s v hv (Or.inl (not_le.1 hx))).symm

/-- One step from an unchanged site. -/
lemma SameOutside.hop {v : Time} {j : ℤ} (hx : ¬ |(x:ℝ) - x₀| ≤ W) (hv : v ∈ window e u₀ t)
    (hit : ring n' x v) (last : ∀ u ∈ window e u₀ t, ring n' x u → u ≤ v)
    (hj : j = -1 ∨ j = 0 ∨ j = 1) (k : NoiseRoute d n w u₀ false v (x + j) c y q) :
    NoiseRoute d n w u₀ e t x (j :: c) y
      (topValue e (w' x) t - w' x v + (if j = 0 then d else 0) + q) := by
  have hr : ∀ v, ring n x v ↔ ring n' x v := fun v => S.1 x v (Or.inl (not_le.1 hx))
  refine (NoiseRoute.step hv ((hr v).2 hit) (fun u hu hg => last u hu ((hr u).1 hg)) hj
    k).reward ?_
  rw [S.wait hw hw' hx (window_before hv)]

/-- **The first meeting.** A path of the second input is one of the first, or it comes within one
step of the box on the old clocks, at an age of the box, and goes on from there. -/
lemma SameOutside.first_low (hx : ¬ |(x:ℝ) - x₀| ≤ W) (hb : before e u₀ t) (ht : t ≤ b)
    (k : NoiseRoute d n' w' u₀ e t x c y q) :
    NoiseRoute d n w u₀ e t x c y q ∨ ∃ (s : Time) (z : ℤ) (c' : List ℤ) (q' : ℝ), a ≤ s ∧ s ≤ b ∧
      u₀ ≤ s ∧ before e s t ∧ |(z:ℝ) - x₀| ≤ W + 1 ∧ NoiseRoute d n w s e t x c' z q' ∧
        NoiseRoute d n' w' s e t x c' z q' ∧ ∃ (c₂ : List ℤ) (q₂ : ℝ),
          NoiseRoute d n' w' u₀ true s z c₂ y q₂ ∧ q = q' + q₂ := by
  have hr : ∀ x : ℤ, ¬ |(x:ℝ) - x₀| ≤ W → ∀ v, ring n x v ↔ ring n' x v :=
    fun x hx v => S.1 x v (Or.inl (not_le.1 hx))
  induction k with
  | @stop e t x no =>
    left
    rw [S.wait hw hw' hx hb]
    exact .stop fun v hv hg => no v hv ((hr x hx v).1 hg)
  | @step e t x v j rest y q hv hit last hj tail ih =>
    have hv' := window_bounds hv
    rcases le_or_gt v a with hva | hav
    · exact Or.inl (S.hop hw hw' hx hv hit last hj (S.low hw hw' (e := false) hv'.1 hva tail))
    by_cases hx' : |((x+j : ℤ):ℝ) - x₀| ≤ W
    · right
      have no : ∀ u ∈ window e v t, ¬ ring n' x u := fun u hu hg =>
        (window_bounds hu).1.not_ge (last u (window_lower hv'.1.le hu) hg)
      refine ⟨v,x,[],_,hav.le,hv'.2.trans ht,hv'.1.le,window_before hv,?_,?_,.stop no,j :: rest,_,
        .step (e := true) (window_top hv) hit (fun u hu _ => (window_bounds hu).2) hj tail,
        ?_⟩
      · have h2 : |(j:ℝ)| ≤ 1 := by rcases hj with rfl | rfl | rfl <;> simp
        calc |(x:ℝ) - x₀| = |(((x+j : ℤ):ℝ) - x₀) - j| := by push_cast; ring_nf
          _ ≤ _ := (abs_sub _ _).trans (add_le_add hx' h2)
      · rw [S.wait hw hw' hx (window_before hv)]
        exact .stop fun u hu hg => no u hu ((hr x hx u).1 hg)
      · simp only [topValue, ite_true]
        ring
    · rcases ih hx' hv'.1 (hv'.2.trans ht) with old | ⟨s,z,c',q',h1,h2,h3,h4,h5,h6,h7,c₂,q₂,h8,h9⟩
      · exact Or.inl (S.hop hw hw' hx hv hit last hj old)
      · have hsv : s < v := h4
        exact Or.inr ⟨s,z,j :: c',_,h1,h2,h3,before_lt (hsv.trans_le hv'.2),h5,
          S.hop hw hw' hx (window_raise hv hsv) hit
            (fun u hu => last u (window_lower h3 hu)) hj h6,
          .step (window_raise hv hsv) hit (fun u hu => last u (window_lower h3 hu)) hj h7,
          c₂,q₂,h8,by rw [h9]; ring⟩

/-- The first meeting of a path that starts above the box. -/
theorem SameOutside.first (hu : u₀ ≤ b) (hT : b ≤ T) (hab : a ≤ b)
    (k : NoiseRoute d n' w' u₀ true T x c y q) :
    NoiseRoute d n w u₀ true T x c y q ∨ ∃ (s : Time) (z : ℤ) (c' : List ℤ) (q' : ℝ), a ≤ s ∧
      s ≤ b ∧ u₀ ≤ s ∧ |(z:ℝ) - x₀| ≤ W + 1 ∧ NoiseRoute d n w s true T x c' z q' ∧
        NoiseRoute d n' w' s true T x c' z q' ∧ ∃ (c₂ : List ℤ) (q₂ : ℝ),
          NoiseRoute d n' w' u₀ true s z c₂ y q₂ ∧ q = q' + q₂ := by
  obtain ⟨z,c₁,c₂,q₁,q₂,rfl,rfl,h₁,h₂⟩ := k.cut_at (s := b) hT hu
  have h₁' := S.high hw hw' (e := true) hT le_rfl h₁
  by_cases hz : |(z:ℝ) - x₀| ≤ W
  · exact Or.inr ⟨b,z,c₁,q₁,hab,le_rfl,hu,by linarith,h₁',h₁,c₂,q₂,h₂,rfl⟩
  rcases S.first_low hw hw' hz (e := true) hu le_rfl h₂ with
    old | ⟨s,z',c',q',g1,g2,g3,g4,g5,g6,g7,c₃,q₃,g8,g9⟩
  · exact Or.inl (h₁'.append hT hu old)
  · exact Or.inr ⟨s,z',c₁ ++ c',q₁ + q',g1,g2,g3,g5,h₁'.append hT g4 g6,h₁.append hT g4 g7,
      c₃,q₃,g8,by rw [g9]; ring⟩

/-- **The last meeting.** A path of the second input down to an age below the box is one of the
first, or from some age of the box on it runs on the old clocks and starts within one step of the
box. -/
lemma SameOutside.last_low (hu : u₀ ≤ a) (hb : before e u₀ t) (ht : t ≤ b)
    (k : NoiseRoute d n' w' u₀ e t x c y q) :
    NoiseRoute d n w u₀ e t x c y q ∨ ∃ (s : Time) (f : Bool) (z : ℤ) (c' : List ℤ) (q' : ℝ),
      a ≤ s ∧ s ≤ b ∧ before f u₀ s ∧ |(z:ℝ) - x₀| ≤ W + 1 ∧ NoiseRoute d n w u₀ f s z c' y q' ∧
        NoiseRoute d n' w' u₀ f s z c' y q' := by
  -- a path that stays at a site of the box down to its bottom
  have bottom : ∀ {e t x c y q}, NoiseRoute d n' w' u₀ e t x c y q → a < t → t ≤ b →
      |(x:ℝ) - x₀| ≤ W → (∀ v ∈ window e a t, ¬ ring n' x v) →
      ∃ (s : Time) (f : Bool) (z : ℤ) (c' : List ℤ) (q' : ℝ), a ≤ s ∧ s ≤ b ∧ before f u₀ s ∧
        |(z:ℝ) - x₀| ≤ W + 1 ∧ NoiseRoute d n w u₀ f s z c' y q' ∧
          NoiseRoute d n' w' u₀ f s z c' y q' := by
    intro e t x c y q k hat htb hx no
    obtain ⟨-,k₂⟩ := k.rest_cut (before_lt hat) hu no
    exact ⟨a,true,x,c,_,le_rfl,hat.le.trans htb,hu,by linarith,
      S.low hw hw' (e := true) hu le_rfl k₂,k₂⟩
  induction k with
  | @stop e t x no =>
    rcases le_or_gt t a with hta | hat
    · exact Or.inl (S.low hw hw' hb hta (.stop no))
    by_cases hx : |(x:ℝ) - x₀| ≤ W
    · exact Or.inr (bottom (.stop no) hat ht hx fun v hv => no v (window_lower hu hv))
    · left
      rw [S.wait hw hw' hx hb]
      exact .stop fun v hv hg => no v hv ((S.1 x v (Or.inl (not_le.1 hx))).1 hg)
  | @step e t x v j rest y q hv hit last hj tail ih =>
    have hv' := window_bounds hv
    rcases le_or_gt t a with hta | hat
    · exact Or.inl (S.low hw hw' hb hta (.step hv hit last hj tail))
    rcases ih hv'.1 (hv'.2.trans ht) with old | meet
    · by_cases hx : |(x:ℝ) - x₀| ≤ W
      · right
        rcases le_or_gt v a with hva | hav
        · exact bottom (.step hv hit last hj tail) hat ht hx fun u hu' hg =>
            (window_bounds hu').1.not_ge ((last u (window_lower hu hu') hg).trans hva)
        · refine ⟨v,false,x+j,rest,q,hav.le,hv'.2.trans ht,hv'.1,?_,old,tail⟩
          have h2 : |(j:ℝ)| ≤ 1 := by rcases hj with rfl | rfl | rfl <;> simp
          calc |((x+j : ℤ):ℝ) - x₀| = |((x:ℝ) - x₀) + j| := by push_cast; ring_nf
            _ ≤ _ := (abs_add_le _ _).trans (add_le_add hx h2)
      · exact Or.inl (S.hop hw hw' hx hv hit last hj old)
    · exact Or.inr meet

/-- The last meeting of a path that starts above the box. -/
theorem SameOutside.last (hu : u₀ ≤ a) (hab : a ≤ b) (hT : b ≤ T)
    (k : NoiseRoute d n' w' u₀ true T x c y q) :
    NoiseRoute d n w u₀ true T x c y q ∨ ∃ (s : Time) (f : Bool) (z : ℤ) (c' : List ℤ) (q' : ℝ),
      a ≤ s ∧ s ≤ b ∧ before f u₀ s ∧ |(z:ℝ) - x₀| ≤ W + 1 ∧ NoiseRoute d n w u₀ f s z c' y q' ∧
        NoiseRoute d n' w' u₀ f s z c' y q' := by
  obtain ⟨z,c₁,c₂,q₁,q₂,rfl,rfl,h₁,h₂⟩ := k.cut_at (s := b) hT (hu.trans hab)
  have h₁' := S.high hw hw' (e := true) hT le_rfl h₁
  rcases S.last_low hw hw' hu (e := true) (hu.trans hab) le_rfl h₂ with old | meet
  · exact Or.inl (h₁'.append hT (hu.trans hab) old)
  · exact Or.inr meet

end Pair

end TetrominoDeposition.Mix
