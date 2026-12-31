/-
Le Chen. I10a. The measurable maximum and the contender test for both price conventions.
P:sh-bar-count, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPathsProofScripts

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.PathProof.Reader

open Graphical Shells Diameter CuttingPlanarity
open Anchor (Face layer axis)

variable {k : ℕ} {pairs : Bool} {w : Problem k} {i : Entry k}

def test (pairs : Bool) (k : ℕ) : Set (Problem k × ℝ × Face × ℤ) :=
  {z | ∃ i j, allowed pairs z.1 i ∧ highest pairs z.1 j ∧
    value z.1 j - value z.1 i ≤ z.2.1 ∧ (hist z.1 i).site (layer z.2.2.1) = z.2.2.2}

lemma test_meas (pairs : Bool) (k : ℕ) : MeasurableSet (test pairs k) := by
  refine test_exists fun i => test_exists fun j => ?_
  exact (measurable_fst (allowed_meas pairs i)).inter
    ((measurable_fst (highest_meas pairs j)).inter
      ((measurableSet_le (((value_meas j).sub (value_meas i)).comp measurable_fst)
        measurable_snd.fst).inter
        (measurableSet_eq_fun (site_meas i measurable_fst measurable_snd.snd.fst)
          measurable_snd.snd.snd)))

lemma test_iff (hn : good w.1) (l : ℝ) (c : Face) (x : ℤ) :
    (w,l,c,x) ∈ test pairs k ↔
      ∃ p, contender w.1 (lo w) (hi w) (price pairs (dataAt w)) l p ∧ p.site (layer c) = x := by
  constructor
  · rintro ⟨i,j,ha,hh,hle,he⟩
    obtain ⟨hp,hf⟩ := sound hn ha
    exact ⟨_,⟨hp,_,_,hf,is_max hn hh,hle⟩,he⟩
  · rintro ⟨p,⟨hp,s,M,hf,hm,hle⟩,he⟩
    obtain ⟨i,ha,rfl,rfl⟩ := complete hn hp hf
    obtain ⟨j,hh,rfl⟩ := top_entry hn hm
    exact ⟨i,j,ha,hh,hle,he⟩

theorem listReader : ListReader := by
  intro k pairs
  obtain ⟨D,hD,hsub,huniq⟩ := refine_test (highest_meas (k := k) pairs)
  let num := fun w => pick (D w) (value w) 0
  let present := fun w : Problem k => ∃ i, highest pairs w i
  let M := fun w => if present w then (↑(num w) : WithBot ℝ) else ⊥
  have hp : MeasurableSet {w | present w} := test_exists (highest_meas pairs)
  have hm : Measurable num :=
    measurable_pick (p := D) (f := value) hD value_meas measurable_const
  refine ⟨M,test pairs k,?_,?_,test_meas _ _,?_⟩
  · have he : {w | M w = ⊥} = {w | present w}ᶜ := by
      ext w
      by_cases h : present w <;> simp [M,h]
    rw [he]
    exact hp.compl
  · have he : (fun w => (M w).unbotD 0) = fun w => if present w then num w else 0 := by
      funext w
      by_cases h : present w <;> simp [M,h]
    rw [he]
    exact Measurable.ite hp hm measurable_const
  · intro n hn a b _ A
    let w : Problem k := (n,a,b,A)
    refine ⟨?_,fun l c x _ => test_iff (w := w) hn l c x⟩
    change M w = Anchor.top (scores pairs w)
    by_cases h : present w
    · obtain ⟨i,hu⟩ := huniq w h
      exact (ite_eq_left h).trans ((congrArg (fun x : ℝ => (↑x : WithBot ℝ))
        (pick_eq (value w) 0 hu)).trans (Anchor.top_max (is_max (w := w) hn (hsub _ _ hu.1))).symm)
    · have he : ¬(scores pairs w).Nonempty := by
        intro hx
        obtain ⟨i,hh,_⟩ := top_entry (w := w) hn
          (hx.isGreatest_csSup (totals_finite hn (lo w) (hi w) pairs (dataAt w)))
        exact h ⟨i,hh⟩
      simp [M,h,Anchor.top,he]

end TetrominoDeposition.Sh.Upright.PathProof.Reader
