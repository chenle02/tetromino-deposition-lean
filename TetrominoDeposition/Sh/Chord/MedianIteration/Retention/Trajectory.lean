/-
Le Chen. P:sh-chord A4b. All cuts of one marked route and both faces at jumps. Book, Chapters
14 and 20. Includes the grid calculation from Cell/StripPathGrid.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.VisitsTarget
public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Link.Marked.Retention

open Graphical Cell
open Cell.Chord (optimalPieces recordScore piecePay relativeSite)

variable {n : Counts} {b : Marks} {s t r T : Time} {w : Set Time}
  {x y a c q : ℤ} {g : Mark} {l : List ℤ} {top : Bool}

lemma query_bounds (hw : w = queryTimes top 0 t) :
    Ioo 0 t ⊆ w ∧ w ⊆ Ioc 0 t := by
  subst w
  cases top
  · exact ⟨Subset.rfl, Ioo_subset_Ioc_self⟩
  exact ⟨Ioo_subset_Ioc_self, Subset.rfl⟩

/-- X is the site just after a cut. Q is the weight from the cut to
the top of the route. At an open top there is no launch in the last
segment at that endpoint. -/
def segments (n : Counts) (b : Marks) (w : Set Time) (t : Time) (X Q : Time → ℤ) :=
  ∀ s d, s ≤ d → d ≤ t → ∃ p, Route n b s (X d) (w ∩ Ioc s d) p (X s) (Q s-Q d)

lemma extend {X Q : Time → ℤ} (hw : w = queryTimes top 0 t)
    (hr : r ∈ w) (hf : fires n b a r g) (hit : y-a ∈ footprint g)
    (hm : ∀ u ∈ w, cover n b y u → u ≤ r) (hd : c ∈ readers g)
    (hy : X r = a+c) (hq : Q r = 0) (hs : segments n b (Ioo 0 r) r X Q) :
    segments n b w t (fun v => if v < r then X v else y)
      (fun v => if v < r then Q v + weight g (y-a) c else 0) := by
  intro s d hsd hdt
  obtain ⟨hw₁,hw₂⟩ := query_bounds hw
  have hrt := (hw₂ hr).2
  by_cases hdr : d < r
  · have he : w ∩ Ioc s d = Ioo 0 r ∩ Ioc s d := by
      ext u
      exact ⟨fun h => ⟨⟨(hw₂ h.1).1, h.2.2.trans_lt hdr⟩,h.2⟩,
        fun h => ⟨hw₁ ⟨h.1.1,h.1.2.trans_le hrt⟩,h.2⟩⟩
    simp only [he, ite_eq_left hdr, ite_eq_left (hsd.trans_lt hdr), add_sub_add_right_eq_sub]
    exact hs s d hsd hdr.le
  have hrd := le_of_not_gt hdr
  simp only [ite_eq_right hdr, sub_zero]
  by_cases hsr : s < r
  · have he : Ioo 0 r ∩ Ioc s r = Ioo s r := by
      ext u
      exact ⟨fun h => ⟨h.2.1,h.1.2⟩,
        fun h => ⟨⟨lt_of_le_of_lt bot_le h.1,h.2⟩, h.1,h.2.le⟩⟩
    obtain ⟨p,hp⟩ := hs s r hsr.le le_rfl
    rw [he,hy,hq,sub_zero] at hp
    rw [ite_eq_left hsr, ite_eq_left hsr, add_comm (Q s)]
    exact ⟨c::p,.step ⟨hr,hsr,hrd⟩ hf hit (fun u hu => hm u hu.1) hd hp⟩
  rw [ite_eq_right hsr, ite_eq_right hsr]
  exact ⟨[],.stop fun u hu h => (hu.2.1.not_ge ((hm u hu.1 h).trans (le_of_not_gt hsr)))⟩

/-- Construct all cuts coherently from the route derivation itself. No
uniqueness of the route for a given offset list is required. -/
lemma trajectory (h : Route n b 0 y w l x q) (hw : w = queryTimes top 0 t) :
    ∃ X Q : Time → ℤ, X 0 = x ∧ Q 0 = q ∧ X t = y ∧ Q t = 0 ∧ segments n b w t X Q ∧
      ∀ F : ℤ → Set Time, (∀ z, 0 ∉ F z) →
        (∀ v ∈ w, ∀ z : ℤ, |z-X v| ≤ 4 → v ∉ F z) → t ∉ F y →
          clearRoute F n b top t y l x q := by
  induction h generalizing top t with
  | @stop y w no =>
    refine ⟨fun _ => y,fun _ => 0,rfl,rfl,rfl,rfl,?_,?_⟩
    · intro s d _ _
      rw [sub_self]
      exact ⟨[],.stop fun v hv => no v hv.1⟩
    intro F h₀ hs ht
    rw [clearRoute]
    refine ⟨rfl,rfl,?_,hw ▸ no⟩
    intro u hu
    rcases hu.1.eq_or_lt with he | hlo
    · rw [← he]
      exact h₀ y
    rcases hu.2.eq_or_lt with he | hhi
    · rwa [he]
    exact hs u ((query_bounds hw).1 ⟨hlo,hhi⟩) y (by simp)
  | @step y w r a g c cs x k hr hf hit hm hd _ ih =>
    obtain ⟨X,Q,hx,hq,hy,hend,hseg,hclear⟩ := ih (top := false) (t := r) rfl
    obtain ⟨hw₁,hw₂⟩ := query_bounds hw
    obtain ⟨hr₀,hrt⟩ := hw₂ hr
    refine ⟨fun v => if v < r then X v else y,
      fun v => if v < r then Q v + weight g (y-a) c else 0,
      by simp only [ite_eq_left hr₀,hx], by simp only [ite_eq_left hr₀,hq,add_comm],
      ite_eq_right hrt.not_gt, ite_eq_right hrt.not_gt, extend hw hr hf hit hm hd hy hend hseg, ?_⟩
    intro F h₀ hs ht
    rw [clearRoute]
    refine ⟨r,hw ▸ hr,a,g,hf,hit,hw ▸ hm,hd,?_,?_⟩
    · intro u hu
      rcases hu.2.eq_or_lt with he | hhi
      · rwa [he]
      exact hs u (hw₁ ⟨hr₀.trans_le hu.1,hhi⟩) y (by simp [hu.1.not_gt])
    rw [add_sub_cancel_left]
    refine hclear F h₀ ?_ ?_
    · intro u hu z hz
      exact hs u (hw₁ ⟨hu.1,hu.2.trans_le hrt⟩) z (by simpa only [ite_eq_left hu.2] using hz)
    exact hs r hr (a+c) (by simpa only [ite_eq_right (lt_irrefl r)] using child_distance hit hd)

lemma times {i j : ℕ} (h : i ≤ j) (s : Time) :
    (i:Time)*s ≤ (j:Time)*s :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) bot_le

lemma total_pay (u : ℝ) (X Q : Time → ℤ) (s : Time) (j : ℕ) :
    (∑ i ∈ Finset.range j, piecePay u (X ((i:Time)*s)) (X (((i+1:ℕ):Time)*s))
      (Q ((i:Time)*s) - Q (((i+1:ℕ):Time)*s))) =
    piecePay u (X 0) (X ((j:Time)*s)) (Q 0 - Q ((j:Time)*s)) := by
  induction j with
  | zero => simp [piecePay]
  | succ j ih =>
    rw [Finset.sum_range_succ,ih]
    unfold piecePay
    push_cast
    ring

/-- One maximizing partition suffices for every child and every test
set. If the test fails then a marked position in that child witnesses
the failure. -/
lemma pieces {j : ℕ} {u : ℝ} {p : List ℤ × ℤ × ℤ}
    (ht : T = (j:Time)*s) (h : p ∈ routes n b 0 T 0)
    (hp : pay .output u p.2 = recordScore T u (n,b)) :
    ∃ x k, optimalPieces n b u T s j x k ∧
      ∀ i < j, ∀ (ν : ℝ) (F : ℤ → Set Time),
        (∀ y t, t ∈ F y → t ∈ Ioc ((i:Time)*s) (((i+1:ℕ):Time)*s)) →
        (∀ y t, t ∈ F y → relativeSite T ν t y ∉ markPositions n b T ν
          ((i:Time)*s) (((i+1:ℕ):Time)*s) (x i) (x (i+1)) (k i)) →
        clearRoute F n b true T 0 p.1 p.2.1 p.2.2 := by
  change Route n b 0 0 (Ioc 0 T) p.1 p.2.1 p.2.2 at h
  obtain ⟨X,Q,hx,hq,hy,hd,hseg,hclear⟩ := trajectory h (top := true) (t := T) rfl
  have hw : ∀ a d, a ≤ d → d ≤ T → Q a-Q d ∈ weightsAt n b a d (X a) (X d) := by
    intro a d had hdt
    have hsub : Ioc a d ⊆ Ioc 0 T := fun _ he => ⟨lt_of_le_of_lt bot_le he.1,he.2.trans hdt⟩
    simpa only [weightsAt,mem_ofPred_eq,inter_eq_self_of_subset_right hsub] using hseg a d had hdt
  refine ⟨fun i => X ((i:Time)*s),fun i => Q ((i:Time)*s)-Q (((i+1:ℕ):Time)*s),
    ⟨by simpa only [ht] using hy,?_,?_⟩,?_⟩
  · intro i hi
    exact hw _ _ (times (Nat.le_succ i) s) ((times (Nat.succ_le_iff.mpr hi) s).trans_eq ht.symm)
  · rw [total_pay,← ht,hx,hq,hy,hd]
    simpa only [piecePay,pay,EndFixed.start,EndFixed.finish,zero_add,sub_zero,recordScore] using hp
  intro i hi ν F htime hpos
  have he := (times (Nat.succ_le_iff.mpr hi) s).trans_eq ht.symm
  have h₀ : ∀ z, 0 ∉ F z := fun z hz => (htime z 0 hz).1.not_ge bot_le
  have hs : ∀ v ∈ Ioc 0 T, ∀ z : ℤ, |z-X v| ≤ 4 → v ∉ F z := by
    intro v hv z hz hbad
    obtain ⟨h₁,h₂⟩ := htime z v hbad
    apply hpos z v hbad
    refine ⟨v,⟨h₁.le,h₂⟩,X v,_,hw _ _ h₁.le hv.2,_,hw _ _ h₂ he,by dsimp only; omega,?_⟩
    rw [relativeSite,relativeSite,sub_sub_sub_cancel_right]
    exact_mod_cast hz
  refine hclear F h₀ hs ?_
  rcases (show (0:Time) ≤ T from bot_le).eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact h₀ 0
  exact hs T ⟨hpos,le_rfl⟩ 0 (by simp [hy])

end TetrominoDeposition.Sh.Link.Marked.Retention
