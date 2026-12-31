/-
Le Chen. T:sh-order, I14b, I14c. From the hypotheses of W2 and W3 to the two equipped
originals and the assigned system of the matching proof. The accuracy e and the threshold of
the lines may be weakened.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Glue

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match
open Cell (AxisZ Copies Tag fillAt)
open Shells Shells.Variables
open Shells.Lines (Datum Near)

universe u

section Weaker

variable {S : Scales} {v r a d e e' σ H H' : ℝ} {X : AxisZ}

lemma Follows.weaken {l : Datum} (h : Follows S v a r d e σ l X) (he : e ≤ e')
    (hB : 0 ≤ S.B r) : Follows S v a r d e' σ l X := by
  obtain ⟨p,h1,h2,h3,h4,h5⟩ := h
  exact ⟨p,h1,h2,h3,fun c hc => (h4 c hc).trans he,
    h5.trans (mul_le_mul_of_nonneg_right (by linarith) hB)⟩

lemma Single.weaken {k : ℕ} {l : Fin k → Datum} {N : Set (ℝ × Tag)}
    (h : Single S v a r d e σ H l N X) (he : e ≤ e') (hH : H' ≤ H) (hr : 0 ≤ r)
    (hB : 0 ≤ S.B r) : Single S v a r d e' σ H' l N X := by
  intro p h1 h2 h3 h4 h5
  obtain ⟨g1,g2,i,g3,g4⟩ := h p h1 h2 h3 h4
    (h5.trans (mul_le_mul_of_nonneg_right (by linarith) hB))
  have her := mul_le_mul_of_nonneg_right he hr
  refine ⟨by linarith,?_,i,fun c hc => (g3 c hc).trans he,
    (mul_le_mul_of_nonneg_right (by linarith) hB).trans g4⟩
  linarith [mul_le_mul_of_nonneg_right (show d-e' ≤ d-e by linarith) hr]

end Weaker

variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'} {a : g.Last}
  {S : Scales} {v r D h R L : ℝ}

/-- The original m, on the axis of its copy. -/
abbrev base (O : Matching.Originals) (Z : Copies) (m : Bool) : System :=
  onAxis (O.system m) (side m Z)

/-- Its witnesses, about the cut. -/
abbrev guide (O : Matching.Originals) (m J : Bool) : History := about (O.d m) (O.o m) (O.p m J)

section Setup

variable (paths : UprightPaths.{u}) (hz : Sizes g S r) (hD : c.D₁ ≤ D) (h1 : ξ ≤ 1)
  (h' : ξ' ≤ ξ) {q : Matching.Parameters} (qE : q.E = E) (qΦ : g.tests D ⊆ q.Φ)
  (qD₀ : c.D₀ ≤ q.D₀) (qD : q.D = D) (qξ : q.ξ = ξ) (qh : q.h = h) (qτ : q.τ = a.τ)
  {O : Matching.Originals} {Z : Copies} (hP : O.Pass q S v r L R Z)
include paths hz h1 h' qE qΦ qD₀ qD qξ qh qτ hP

/-- Both originals are equipped with their given witnesses. -/
theorem equipped (m : Bool) :
    Equipped a S v r D h R q.ξ' q.w (base O Z m) (guide O m) (O.a m) := by
  subst qE qD qξ qh
  have hr := hz.r_pos
  have hW : 0 ≤ S.W r := zero_le_one.trans hz.one
  have hp := hP.admitted m m
  rw [assigned_self] at hp
  have hT : Tested q.E (g.tests q.D) S v r q.h R (side m Z) := fun o φ hφ =>
    hp.2.2 o φ (qΦ hφ)
  have hO := hP.ready m
  rw [qτ] at hO
  have hτ : a.τ ≤ 1 := ((a.lines h1 h' q.D).2.2.2.2.1).trans h1
  exact equip hz h1 h' hp.1 (original paths hr hW (hP.sees m) hO qD₀ (hP.meets m)) hT
    (witnesses paths hr hz.one hz.B_pos.le (hP.sees m) hO hτ (hP.witnesses m) c.wit₁
      (all_pass hT hr.le hW none).witness.long)

variable {Y F : Copies} {pts : Bool → Set (ℝ × Tag)} {σ : Fin 4 → ℝ}
  (hC : O.Changed q S v r R σ pts Z Y F) (qe : q.e ≤ a.e) (qH : c.Hc D ≤ q.Hc) (h0 : 0 < h)
  (hh : h ≤ g.h₀) {k l : Bool} {t : System} (ht : O.Assigned q S r Y F k l t)
include hC qe qH h0 hh ht

omit paths in
/-- The assigned system on the changed clocks. -/
theorem assignedAt :
    Assigned S v r D h a.e (c.Hc D) σ (base O Z k) (base O Z l)
      (onAxis t (assigned S r D (fillAt (hole S r D h) Y F) k l))
      (assigned S r D (fillAt (hole S r D h) Z F) k l) (seen S r D pts k l)
      (joint S v r (base O Z k) (base O Z l) (guide O k) (guide O l) (O.a k) (O.a l)) := by
  subst qE qD qξ qh
  have hr := hz.r_pos
  have hW : 0 < S.W r := zero_lt_one.trans_le hz.one
  have h16 := hh.trans g.sixteenth.le
  have hT := hP.admitted
  have hF := hC.filled
  have hA := hC.added
  have hZ (m : Bool) : RegularAxis (side m Z) := by
    rw [← assigned_self (S := S) (r := r) (D := q.D)]
    exact (hT m m).1
  have hf (m : Bool) : RegularAxis (side m (fillAt (hole S r q.D q.h) Z F)) := by
    rw [← assigned_self (S := S) (r := r) (D := q.D)]
    exact (hF m m).1
  have hp (m J : Bool) := (hP.witnesses m).1
  have path (m J : Bool) :
      Anchor.path (O.m m) (Anchor.pre (O.d m).H) (Anchor.pre 0) (O.p m J) := by
    cases J
    · exact (hP.witnesses m).1.2.1.1.1
    · exact (hP.witnesses m).1.1.1.1
  have el (i : Fin 4) : O.schedule S v r i (owner i k l) =
      joint S v r (base O Z k) (base O Z l) (guide O k) (guide O l) (O.a k) (O.a l) i := by
    refine (lines_eq (O.p (owner i k l)) (O.a (owner i k l)) (side (owner i k l) Z)
      (path (owner i k l)) i).trans ?_
    fin_cases i <;> rfl
  have two (i : Fin 4) := succeeds_split (d := stripSpan i) (a := stripStart r i)
    (by fin_cases i <;> norm_num [stripSpan]) (hC.lined k l i)
  exact {
    same := ⟨ht.2.1,ht.2.2.1,ht.2.2.2.1⟩
    regular := (hF k l).1
    finite := hA.seen_finite
    adds := fun x z => hA.launch hZ hf hr h0.le h16 x z
    strip := hA.seen_in
    box := hA.seen_box hW.le
    outside := fun x z hx => filled_outside hZ hf hr h0.le h16 x z hx
    inside := fun y j i k1 k2 k3 => by
      refine hole_agrees hZ hf hr.le h0.le ?_ ?_ k k1 (by linarith) k3.le
      · have := (hT l l).2.1
        rwa [assigned_self] at this
      · have := (hF l l).2.1
        rwa [assigned_self] at this
    follows := fun i j => by
      rw [← el]
      exact ((two i).1 j).weaken qe hz.B_pos.le
    single := fun i => by
      rw [← el]
      exact (two i).2.weaken qe qH hr.le hz.B_pos.le }

end Setup

end TetrominoDeposition.Sh.Upright.MatchPort
