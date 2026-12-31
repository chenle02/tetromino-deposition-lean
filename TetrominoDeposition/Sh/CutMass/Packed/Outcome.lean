/- Le Chen. A4. Read the changed-field event simultaneously for every near winner of either list. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Pair
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Shells.Diameter
open Anchor.Probe (Entry)
open Pairs (play)
open Shells.CuttingPlanarity (cutting)

variable {d : Data} {n : Counts} {v K H W R r : ℝ} {S : Scales} {z : Point}
  {a b c : Layer} {i j : ℤ} {A : Sources}

def outcome (d : Data) (r W K H : ℝ) (z : Point) : Set Counts :=
  {n | (∃ i : Entry d.A, ∃ j : Entry d.right,
    Pairs.close d d.A H i n ∧ Pairs.close d d.right H j n ∧
    far d (z.1-2*r) i.2 j.2 n ∧ slim d r W K z i.2 n) ∧
    (∀ i : Entry d.A, ∀ j : Entry d.right,
    Pairs.close d d.A H i n → Pairs.close d d.right H j n → ¬far d (z.1+r) i.2 j.2 n) ∧
    ∀ i : Entry d.A, Pairs.close d d.A H i n →
      window d z.1 (z.1+r) (fun x => |(x:ℝ)-z.2| ≤ 4*W) i.2 n}

lemma outcome_meas (d : Data) (r W K H : ℝ) (z : Point) :
    MeasurableSet (outcome d r W K H z) := by
  have h₁ := Pairs.close_meas d d.A H
  have h₂ := Pairs.close_meas d d.right H
  have h₃ (k : Script) : MeasurableSet {n | slim d r W K z k n} :=
    (window_meas d (z.1-8*r) (z.1+8*r) (fun x => ¬ |(x:ℝ)-z.2| ≤ K*W) k).compl
  exact (test_exists fun i => test_exists fun j => (h₁ i).inter ((h₂ j).inter
    ((far_meas d (z.1-2*r) i.2 j.2).inter (h₃ i.2)))).inter
    ((test_forall fun i => test_forall fun j => test_imp (h₁ i)
      (test_imp (h₂ j) (far_meas d (z.1+r) i.2 j.2).compl)).inter
    (test_forall fun i => test_imp (h₁ i)
      (window_meas d z.1 (z.1+r) (fun x => |(x:ℝ)-z.2| ≤ 4*W) i.2)))

lemma outcome_iff (hn : good n) (hr : 0 < r) (hz : Inside d r z) :
    n ∈ outcome d r W K H z ↔ After d n r W K H z := by
  have ha : 0 ≤ z.1 := by linarith [hz.1]
  have hb : z.1+r ≤ d.T := by linarith [hz.2]
  constructor
  · rintro ⟨⟨i,j,h₁,h₂,h₃,h₄⟩,h₅,h₆⟩
    have hp := checked hn h₁
    have hq := checked hn h₂
    refine ⟨⟨_,_,hp,hq,(far_iff hn hp.1 hq.1).mp h₃,(slim_iff hn.1 hp.1 hz).mp h₄⟩,?_,?_⟩
    · intro x y hx hy
      obtain ⟨u,hu,rfl⟩ := (Pairs.near_iff hn _).mp hx
      obtain ⟨w,hw,rfl⟩ := (Pairs.near_iff hn _).mp hy
      exact fun he => h₅ u w hu hw ((far_iff hn hx.1 hy.1).mpr he)
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := (Pairs.near_iff hn _).mp hx
      exact (window_iff hn.1 hx.1 ha hb _).mp (h₆ u hu)
  · rintro ⟨⟨x,y,hx,hy,he,hc⟩,h₁,h₂⟩
    obtain ⟨i,hi₀,rfl⟩ := (Pairs.near_iff hn _).mp hx
    obtain ⟨j,hj,rfl⟩ := (Pairs.near_iff hn _).mp hy
    refine ⟨⟨i,j,hi₀,hj,(far_iff hn hx.1 hy.1).mpr he,(slim_iff hn.1 hx.1 hz).mpr hc⟩,?_,?_⟩
    · intro u w hu hw hf
      have hp := checked hn hu
      have hq := checked hn hw
      exact h₁ _ _ hp hq ((far_iff hn hp.1 hq.1).mp hf)
    · intro u hu
      have hp := checked hn hu
      exact (window_iff hn.1 hp.1 ha hb _).mpr (h₂ _ hp)

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
