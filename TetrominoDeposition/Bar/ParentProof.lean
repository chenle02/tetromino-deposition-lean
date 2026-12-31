/-
Le Chen. T:sh-order, unit 4. The selected bar path maximizes reward plus profile. Directional
ties choose the extreme earlier site.
-/
module

public import TetrominoDeposition.Bar.ParentProofRank

@[expose] public section
noncomputable section

set_option autoImplicit false

open Function Set

namespace TetrominoDeposition.Bar

open Graphical Cell

namespace Parent

variable {n : Counts} {b : Bits} {s r T : Time} {h : Profile ℝ}
  {y : ℤ} {pref : Bool} {R : Bits} {w : Set Time}

/-- The value is the answer of the backward recursion. Compare the earlier
sites of all paths attaining that answer with the selected earlier site. -/
def optimal (n : Counts) (b : Bits) (C : Parents) (pref : Bool) (R : Bits)
    (r : Time) (H : Profile ℝ) (y : ℤ) (w : Set Time) (v : ℝ) : Prop :=
  offer H (barSelected n C w y) = v ∧
  ∀ q ∈ paths n (barMarks b) r y w, offer H q = v →
    extremeEnds pref R q.2.1 (barSelected n C w y).2.1

/-- For a tied competitor, its child is optimal at its own input. Compare
there first, then use monotonicity of the common parent rule across inputs. -/
lemma optimal_node {C : Parents} {u : Time} {f H : Profile ℝ}
    (hn : good n) (hc : Legal b C) (hw : BddAbove w)
    (hs : ∀ v ∈ w, r < v ∧ Ioo r v ⊆ w)
    (hl : Last n (barMarks b) y w u y (barMarks b (y, leftLim (n y) u)))
    (child : ∀ c ∈ readers (barMarks b (y, leftLim (n y) u)),
      Answer realStep n (barMarks b) r H (y+c) (Ioo r u) (f c))
    (ih : ∀ c ∈ readers (barMarks b (y, leftLim (n y) u)),
      optimal n b C pref R r H (y+c) (Ioo r u) (f c))
    (rank : let p := (y, leftLim (n y) u)
            Ranked (barMarks b p) f (C p) pref (R p)) :
    optimal n b C pref R r H y w (realStep (barMarks b (y, leftLim (n y) u)) 0 f) := by
  let p := (y, leftLim (n y) u)
  have step := selected_extend hn hc hw hs hl.mem hl.fire.1 hl.maximal
  dsimp only at rank step
  unfold optimal
  rw [step]
  constructor
  · rw [offer_extend, (ih _ rank.1).1]
    exact rank.2.1
  · intro q hq he
    obtain ⟨c, hread, z, hz, eq⟩ := hl.split_path hn.1 hq
    rw [sub_self] at eq
    subst q
    have hb := (max_real (child c hread) hn.1).2 (mem_image_of_mem _ hz)
    obtain ⟨hwin, ht⟩ := winning_child rank hread hb he
    exact extreme_step hn hc ⟨u, fun _ hv => hv.2.le⟩ p ht ((ih c hread).2 z hz hwin)

lemma optimal_of_answer (hn : good n) (hsr : s ≤ r) {a : ℝ}
    (hy : Answer realStep n (barMarks b) r (flow realStep n (barMarks b) s h r) y w a)
    (hw : w ⊆ Ioc r T) (hsub : ∀ v ∈ w, Ioo r v ⊆ w) :
    optimal n b (barParents n b s T h pref R) pref R r
      (flow realStep n (barMarks b) s h r) y w a := by
  have hc := legal n b s T h pref R
  induction hy with
  | @leaf y w no =>
    have hp := selected_path hn hc ⟨T, fun _ hv => (hw hv).2⟩
      (fun i hv => ⟨(hw hv).1, hsub i hv⟩) y
    rw [paths_leaf no, mem_singleton_iff] at hp
    unfold optimal
    rw [hp, paths_leaf no]
    simp [offer, extremeEnds]
  | @node y w u i g last f child ih =>
    have hi : y = i := by
      have hj := last.hit
      rwa [← last.fire.2, barMarks, same_output, (cell_data _).1,
        Finset.mem_singleton, sub_eq_zero] at hj
    subst i
    have hg : barMarks b (y, leftLim (n y) u) = g := last.fire.2
    subst g
    rw [sub_self]
    refine optimal_node hn hc ⟨T, fun _ hv => (hw hv).2⟩
      (fun i hv => ⟨(hw hv).1, hsub i hv⟩) last child ?_
      (ranked_at_ring hn hsr (hw last.mem).1 (hw last.mem).2 last.fire.1 child)
    exact fun c hread => ih c hread
      (fun _ hv => ⟨hv.1, hv.2.le.trans (hw last.mem).2⟩)
      (fun _ hx _ hv => ⟨hv.1, hv.2.trans hx.2⟩)

end Parent

theorem barParentSelection : BarParentSelection := by
  intro n hn b s T h pref R C
  have hc : Legal b C := Parent.legal n b s T h pref R
  refine ⟨hc, ?_⟩
  intro r t hsr _ ht w inner outer y p H
  have hw : w ⊆ Ioc r T := fun _ hv => ⟨(outer hv).1, (outer hv).2.trans ht⟩
  have hsub : ∀ i ∈ w, Ioo r i ⊆ w :=
    fun _ hi _ hv => inner ⟨hv.1, hv.2.trans_le (outer hi).2⟩
  refine ⟨Parent.selected_path hn hc ⟨T, fun _ hv => (hw hv).2⟩
    (fun i hv => ⟨(hw hv).1, hsub i hv⟩) y, ?_⟩
  obtain ⟨v, hv⟩ := answer_exists realStep hn (barMarks b) H (w := w) (s := r) (t := t)
    (fun _ hx => outer hx) y
  obtain ⟨he, hext⟩ := Parent.optimal_of_answer (pref := pref) (R := R) hn hsr hv hw hsub
  intro q hq
  change offer H p = v at he
  rw [he]
  exact ⟨(max_real hv hn.1).2 (mem_image_of_mem _ hq), hext q hq⟩

end TetrominoDeposition.Bar
