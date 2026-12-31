/-
Le Chen. The last tracking phase and the connection to a prescribed site. Book, Chapter 14.
Physical units, fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.LinkReach
public import TetrominoDeposition.Cell.TiltMinimum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

lemma alpha_floor (hc : MarkedClocks α P N M) (ha : 0 < (α:ℝ)) (w : ℝ) :
    (α:ℝ)*|w| ≤ velocity P N (marks ∘ M) w :=
  (le_add_of_nonneg_left (sub_nonneg.mpr α.2.2)).trans (tilt_floor hc ha w)

lemma terminal_tests (hc : MarkedClocks α P N M) (ha : 0 < (α:ℝ))
    (hf : LinkTail P N M V e B D) (hd : 0 ≤ D)
    (hV : 0 < V) (hr : velocity P N (marks ∘ M) 0 ≤ g*(V-1))
    (hl : 1 ≤ (l:ℝ)) (hb : (l:ℝ) ≤ B) (he : 2*e ≤ g*l)
    (hx : |(x:ℝ)-y| ≤ ((α:ℝ)-g)*l) (hc' : c ≤ 0) :
    P.real (missedLink N M l x y c) ≤ 3*D := by
  let v := velocity P N (marks ∘ M)
  let U : Finset ℝ := {0,V,-V}
  have hh : ∀ w ∈ U, |w| ≤ V+1 := by
    intro w hw
    simp [U] at hw
    rcases hw with rfl|rfl|rfl <;> simp [abs_of_pos hV]; linarith
  have hu : U.card ≤ 3 := by
    exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  refine le_trans (real_event_le ?_) ((link_tests hc hf hl hb 0 y hh).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hd))
  filter_upwards [search_event hc.1] with ω hn hm
  by_contra h
  obtain ⟨k,hk,hk'⟩ := link_from_prices (m:=M ω) hn.1 hn.2 hV hr (alpha_floor hc ha)
    he hx (fun _ hw => passed_link h hw)
  exact hm ⟨k,hk,hc'.trans hk'⟩

lemma best_zero (hv : ConvexOn ℝ univ v) (hV : 0 < V) (l X : ℝ) :
    bestValue v V l X ≤ l*v 0 := by
  simpa [objective] using best_le hv hV l X
    (show (0:ℝ) ∈ Icc (-V) V from ⟨neg_nonpos.mpr hV.le,hV.le⟩)

end Chord

end TetrominoDeposition.Cell
