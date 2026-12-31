/-
Le Chen. T:line-variance, Chapter 13. An optimal endpoint of a point search that also attains the
combined score has a predecessor with both properties. Exterior ties count as acceptance even when
the path itself waits.
-/
module

public import TetrominoDeposition.LineVariance.LastChange.ChangeTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.LineVariance.LastChange.Path

open Graphical Landing EveryJar

variable {g : Mark} {P Q : JarBoard} {a x y u v : ℤ}

theorem footprint_iff (ho : JarOffsets) (g : Mark) (j : ℤ) :
    j ∈ footprint g ↔ 0 ≤ j ∧ j ≤ (width g : ℤ) - 1 := by
  rw [(ho g).2.2.1, Finset.mem_Icc]

theorem spread_keeps (g : Mark) (P : JarBoard) (a y : ℤ) :
    P y ≤ jarSpread g P a y :=
  le_max_left _ _

theorem spread_mono (g : Mark) (a : ℤ) (h : Q ≤ P) :
    jarSpread g Q a ≤ jarSpread g P a := by
  have dep : jarDepart g Q a ≤ jarDepart g P a := by
    unfold jarDepart jarBest
    exact Finset.sup_le fun j hj =>
      (add_le_add_left (h (a+j)) _).trans (Finset.le_sup (f := fun i =>
        P (a+i) + (jarPeak g i : WithBot ℤ)) hj)
  intro y
  apply max_le_max (h y)
  unfold jarOffer
  split
  · exact add_le_add_left dep _
  · exact le_rfl

theorem search_mono (W : List JarLetter) (h : Q ≤ P) :
    jarSearch Q W ≤ jarSearch P W := by
  induction W generalizing Q P with
  | nil => exact h
  | cons z W ih => exact ih (spread_mono z.2 z.1 h)

/-- Lower bound from a single input column of the launch. -/
theorem step_le_offer (hx : x - a ∈ footprint g) (hy : y - a ∈ readers g)
    (hu : (u : WithBot ℤ) ≤ P x) :
    ((u + weight g (x-a) (y-a) : ℤ) : WithBot ℤ) ≤ jarOffer g P a y := by
  have h := Finset.le_sup (f := fun j => P (a+j) + (jarPeak g j : WithBot ℤ)) hx
  rw [show a + (x-a) = x by omega] at h
  have eq : u + weight g (x-a) (y-a) =
      (u + jarPeak g (x-a)) + (1 - (cost g (y-a) : ℤ)) := by
    unfold weight jarPeak
    omega
  rw [eq, WithBot.coe_add, WithBot.coe_add, jarOffer, ite_eq_left hy]
  exact add_le_add_left ((add_le_add_left hu _).trans h) _

theorem earn (hx : x - a ∈ footprint g) (hy : y - a ∈ readers g)
    (hu : (u : WithBot ℤ) ≤ P x) (hv : v ≤ u + weight g (x-a) (y-a)) :
    (v : WithBot ℤ) ≤ jarSpread g P a y :=
  (WithBot.coe_le_coe.mpr hv).trans ((step_le_offer hx hy hu).trans (le_max_right _ _))

/-- Invert a finite offer using a maximizer in the footprint. -/
theorem input_of_offer (ho : JarOffsets) (hv : jarOffer g Q a y = (v : WithBot ℤ)) :
    ∃ x u : ℤ, Q x = (u : WithBot ℤ) ∧ x - a ∈ footprint g ∧ y - a ∈ readers g ∧
      v = u + weight g (x-a) (y-a) := by
  have h0 : 0 ∈ footprint g := (footprint_iff ho g 0).mpr (by have := (ho g).1; omega)
  obtain ⟨j, hj, hm⟩ := Finset.exists_mem_eq_sup (footprint g) ⟨0, h0⟩
    (fun i => Q (a+i) + (jarPeak g i : WithBot ℤ))
  unfold jarOffer at hv
  split at hv
  next hy =>
    rw [jarDepart, jarBest, hm] at hv
    cases hq : Q (a+j) using WithBot.recBotCoe with
    | bot => simp [hq] at hv
    | coe u =>
      refine ⟨a+j, u, hq, ?_⟩
      rw [show a+j-a = j by omega]
      rw [hq, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_eq_coe] at hv
      refine ⟨hj, hy, ?_⟩
      unfold weight jarPeak at *
      omega
  next => simp at hv

/-- The step of the point search, with acceptance tested on the combined board. -/
inductive Step (P : JarBoard) (g : Mark) (a : ℤ) : ℤ → ℤ → ℤ → ℤ → Prop where
  | wait (x u : ℤ) (outside : x - a ∉ footprint g) : Step P g a x u x u
  | use {x u y v : ℤ} (hx : x - a ∈ footprint g) (hy : y - a ∈ readers g)
      (hv : v = u + weight g (x-a) (y-a)) (accepted : JarAccepts g P a y) :
      Step P g a x u y v

/-- The prefix optimality argument of J, applied once. -/
theorem predecessor (ho : JarOffsets) (hr : JarReward) (h : Q ≤ P)
    (hq : jarSpread g Q a y = (v : WithBot ℤ))
    (hp : jarSpread g P a y = (v : WithBot ℤ)) :
    ∃ x u : ℤ, Q x = (u : WithBot ℤ) ∧ P x = (u : WithBot ℤ) ∧ Step P g a x u y v := by
  have hold : P y ≤ (v : WithBot ℤ) := (spread_keeps g P a y).trans hp.le
  rcases max_choice (Q y) (jarOffer g Q a y) with he | he
  · have hqy := he.symm.trans hq
    have hpy : P y = (v : WithBot ℤ) := le_antisymm hold (hqy.ge.trans (h y))
    refine ⟨y, v, hqy, hpy, .wait y v ?_⟩
    intro hy
    obtain ⟨hm, hw⟩ := (hr g).1 _ hy _ hy (by simp)
    have hlt := earn (v := v+1) hy hm hpy.ge (by omega)
    rw [hp, WithBot.coe_le_coe] at hlt
    omega
  · obtain ⟨x, u, hx, hj, hc, hv⟩ := input_of_offer ho (he.symm.trans hq)
    have hl : (u : WithBot ℤ) ≤ P x := hx.ge.trans (h x)
    have hap := step_le_offer hj hc hl
    rw [← hv] at hap
    refine ⟨x, u, hx, ?_, .use hj hc hv ⟨ne_of_gt ((WithBot.bot_lt_coe v).trans_le hap),
      hold.trans hap⟩⟩
    obtain ⟨r, hr'⟩ := WithBot.ne_bot_iff_exists.mp
      (ne_of_gt ((WithBot.bot_lt_coe u).trans_le hl))
    have hle := earn hj hc hr'.le (le_refl _)
    rw [hp, WithBot.coe_le_coe] at hle
    rw [← hr', WithBot.coe_le_coe] at hl
    rw [← hr', WithBot.coe_eq_coe]
    omega

end TetrominoDeposition.LineVariance.LastChange.Path
