/-
Le Chen. T:sh-order, I10f. The exact finite enlargement for free terminal loss. Book,
Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightLocalProofFollow
public import TetrominoDeposition.Sh.UprightLocalProofWindow

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.LocalBox

open Graphical Shells
open Anchor (Span axis pre post)

variable {n : Counts} {a b : Layer} {p : History} {I J : Set ℤ} {v t h : ℝ} {e : Time}

lemma duration (hab : panel e 1 t a b) (hp : path n a b p) (v : ℝ) :
    cost v p = v*t-pay p := by
  rw [cost_eq hp,hab.2.1,hab.2.2]
  ring

lemma reach_finite (hI : I.Finite) (x : ℝ) : (reachBox I x).Finite := by
  let L : ℤ := ⌈4*x/3⌉₊
  refine (hI.biUnion (fun i _ => finite_Icc (a := i-L) (b := i+L))).subset ?_
  rintro j ⟨i,hi,h⟩
  refine mem_biUnion hi ?_
  change |j-i| ≤ L at h
  rw [abs_le] at h
  exact ⟨by omega,by omega⟩

lemma in_reach (I : Set ℤ) (x : ℝ) : I ⊆ reachBox I x :=
  fun i hi => ⟨i,hi,by simp⟩

lemma reach (hn : regular n) (hab : panel e 1 t a b) :
    boxLoss v h a b I univ n ↔ boxLoss v h a b I (reachBox I (v*t-h)) n := by
  refine ⟨fun H p hp hs _ => H p hp hs (fun _ _ => mem_univ _),?_⟩
  intro H p hp hs hJ
  let x := v*t-h
  let L := ⌈4*x/3⌉₊
  have hh : adds n n := ⟨hn,hn,fun _ _ h => h⟩
  obtain ⟨q,hq,hs',hc,h₁,h₂⟩ :=
    follow (K := reachBox I x) hh hab.1 hp hJ L (fun _ _ hd => ⟨_,hs,hd⟩)
  have hq' := H _ hq (hs'.symm ▸ hs) hc
  rw [duration hab hq] at hq'
  rw [duration hab hp]
  rcases le_or_gt p.steps.length L with hl|hl
  · exact hq'.trans_le (sub_le_sub_left (h₁ hl).2 _)
  · have hL : 4*(v*t-h)/3 ≤ (L:ℝ) := Nat.le_ceil _
    linarith [h₂ hl]

lemma loss_trivial (hn : regular n) (hab : panel e 1 t a b) (hx : v*t-h ≤ 0) :
    boxLoss v h a b I univ n ↔ I = ∅ := by
  constructor
  · intro H
    apply Set.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨p,hp,hs,_,_,hp0⟩ := still hn hab.1 i
    have he := H _ hp (hs.symm ▸ hi) (fun _ _ => mem_univ _)
    rw [duration hab hp] at he
    linarith
  · rintro rfl p _ hp
    exact hp.elim

/-- All of these properties hold using just regularity at each site.
Global finite depth is unnecessary for the local reader. -/
theorem boxes.{u} : BoxLaws.{u} where
  measurable _ _ _ _ _ hn e t J _ _ := box_ae hn e t J
  monotone v h _ _ hab I J _ _ hn := monotone hn hab v h I J
  confined _ _ v h _ _ ht hab I J _ _ := confined ht hab v h I J
  unrestricted e t v h a b ht hab I hI := by
    let x := v*t-h
    let K := reachBox I x
    refine ⟨fun _ => ⟨reach_finite hI x,?_,fun _ hn => reach hn hab⟩,
      fun hx _ hn => loss_trivial hn hab hx⟩
    obtain ⟨F,hF,hread⟩ := (confined ht hab v h I K).2.1
    exact ⟨F,hF,fun n hn => (hread n hn).trans (reach hn hab).symm⟩

end TetrominoDeposition.Sh.Upright.LocalBox
