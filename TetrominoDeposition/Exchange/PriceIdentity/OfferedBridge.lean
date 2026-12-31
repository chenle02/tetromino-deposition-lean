/-
Le Chen. Bridge of PriceSample mAVal and mJVal to G02 offered and line score on good.
-/
module

public import TetrominoDeposition.Exchange.PriceIdentity.ScoreBridge
public import TetrominoDeposition.Gaussian.FlatMixed.Experiment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma mJVal_eq_lineScore {n : Counts} {b : Bits} {hor : Time} (hn : good n)
    (l : Ordered.Offers) :
    PriceSample.mJVal n b hor l =
      lineScore n (marks b) l.j (initialWindow hor) .output 0 := by
  unfold PriceSample.mJVal PriceSample.mJBot
  rw [sMax_eq_lineScore_coe hn]
  rfl

lemma mAVal_eq_offered {n : Counts} {b : Bits} {hor : Time} (hn : good n)
    {A : Finset ℤ} (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ) :
    PriceSample.mAVal n b hor (Gaussian.FlatSide.experiment A hA f j) =
      Gaussian.offered A hA f (fun i => lineScore n (marks b) i (initialWindow hor) .output 0) := by
  let l := Gaussian.FlatSide.experiment A hA f j
  let G : Fin l.size → ℝ := fun k =>
    lineScore n (marks b) (l.site k) (initialWindow hor) .output 0 + l.offer k
  have hG (k : Fin l.size) : G k = lineScore n (marks b) (l.site k) (initialWindow hor) .output 0 +
      f (l.site k) := by
    rfl
  have hoff : Gaussian.offered A hA f (fun i => lineScore n (marks b) i (initialWindow hor) .output 0) =
      A.sup' hA (fun i => lineScore n (marks b) i (initialWindow hor) .output 0 + f i) := rfl
  let Sreal := A.sup' hA (fun i => lineScore n (marks b) i (initialWindow hor) .output 0 + f i)
  have hsummand (k : Fin l.size) :
      ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.sMax n b hor (l.site k) =
        (↑(G k) : WithBot ℝ) := by
    rw [hG, sMax_eq_lineScore_coe hn]
    rw [← WithBot.coe_add]
    congr 1
    exact add_comm _ _
  have hmAB : PriceSample.mABot n b hor l =
      Finset.univ.sup (fun k : Fin l.size => (↑(G k) : WithBot ℝ)) := by
    unfold PriceSample.mABot
    exact Finset.sup_congr rfl (fun k _ => hsummand k)
  have hG_le (k : Fin l.size) : G k ≤ Sreal := by
    have hmem : l.site k ∈ A := (A.orderIsoOfFin rfl k).2
    have h1 := Finset.le_sup' (fun i => lineScore n (marks b) i (initialWindow hor) .output 0 + f i) hmem
    rw [hG]
    exact h1
  have hsite_surj (i : ℤ) (hi : i ∈ A) : ∃ k : Fin l.size, l.site k = i := by
    refine ⟨(A.orderIsoOfFin rfl).symm ⟨i, hi⟩, ?_⟩
    exact congrArg Subtype.val (OrderIso.apply_symm_apply (A.orderIsoOfFin rfl) ⟨i, hi⟩)
  have hmAB_le : PriceSample.mABot n b hor l = (↑Sreal : WithBot ℝ) := by
    apply le_antisymm
    · rw [hmAB]
      apply Finset.sup_le
      intro k _
      exact WithBot.coe_le_coe.mpr (hG_le k)
    · obtain ⟨i0, hi0, hi_eq⟩ := Finset.exists_mem_eq_sup' (s := A) (H := hA)
        (fun i => lineScore n (marks b) i (initialWindow hor) .output 0 + f i)
      obtain ⟨k0, hk0⟩ := hsite_surj i0 hi0
      have hGk : G k0 = Sreal := by
        rw [hG, hk0]
        exact hi_eq.symm
      have hle : (↑(G k0) : WithBot ℝ) ≤ PriceSample.mABot n b hor l := by
        rw [hmAB]
        exact Finset.le_sup (f := fun k : Fin l.size => (↑(G k) : WithBot ℝ)) (Finset.mem_univ k0)
      rw [← hGk] at *
      exact hle
  unfold PriceSample.mAVal
  change WithBot.unbotD 0 (PriceSample.mABot n b hor l) = _
  rw [hmAB_le, hoff]
  rfl

end TetrominoDeposition.Exchange.PriceIdentity
