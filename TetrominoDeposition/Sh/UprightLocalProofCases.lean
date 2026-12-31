/-
Le Chen. T:sh-order, I10f. Two exterior choices against the same interior event. Book,
Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightLocalProofSlots
public import TetrominoDeposition.Sh.UprightLocalProofQuiet
public import TetrominoDeposition.Sh.UprightLocalProofReach

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.LocalBox

open Graphical Shells
open Anchor (Span axis pre post)

variable {n : Counts} {a b : Layer} {e : Time} {v t h : ℝ} {I J : Set ℤ}
  {i R : ℤ} {σ : Slots e (e + t.toNNReal)}

lemma quiet_loss (hn : regular n) (ht : 0 < t) (hab : panel e 1 t a b)
    (hJ : J.Finite) (hsmall : (hJ.toFinset.card:ℝ) < v*t-h)
    (hin : siteData J n ∈ inside σ J R)
    (hout : siteData (reachBox I (v*t-h) \ J) n ∈ silent (e+t.toNNReal) _) :
    boxLoss v h a b I univ n := by
  refine (reach hn hab).mpr (fun p hp _ hc => ?_)
  have h₁ : ∀ i ∈ J, n i (e+t.toNNReal) ≤ 1 := fun j hj =>
    (hin ⟨j,hj⟩).2.2.le
  have h₀ : ∀ i ∈ reachBox I (v*t-h) \ J, n i (e+t.toNNReal) = 0 :=
    fun j hj => hout ⟨j,hj⟩
  rw [duration hab hp]
  linarith [few hn ht hab hJ h₁ h₀ hp hc]

lemma chain_wins (hn : regular n) (ht : 0 < t) (hab : panel e 1 t a b)
    (hi : i ∈ I) (hR : i ≤ R) (hrow : Ico i R ⊆ J)
    (hin : siteData J n ∈ inside σ J R)
    (hout : n R (σ.atTime 0) - n R e = ⌈4*(v*t-h)/3⌉₊) :
    ¬ boxLoss v h a b I univ n := by
  let d := (R-i).toNat
  have hd : R - (d:ℤ) = i := by unfold d; omega
  have ha : a ≤ pre (σ.atTime d) := by
    refine (earlier ?_).le
    rw [hab.2.1,one_mul]
    have hup := NNReal.coe_lt_coe.mpr (σ.upper d)
    rw [NNReal.coe_add,Real.coe_toNNReal _ ht.le] at hup
    exact neg_lt_neg hup
  have choice (j : ℤ) (hj : j ∈ Ico (R-(d:ℤ)) R) : ∃ s : Time,
      σ.atTime (slotIndex R j) < s ∧ s ≤ σ.atTime (slotIndex R j+1) ∧ ring n j s := by
    rw [hd] at hj
    have hm := hin ⟨j,hrow hj⟩
    let u := σ.atTime (slotIndex R j+1)
    have hl : n j (σ.atTime (slotIndex R j)) = 0 := hm.1
    have hu : n j u = 1 := hm.2.1
    have hp : 0 < n j u := by omega
    exact ⟨_,before_arrival hn hp hl.le, arrival_horizon _ _ _ _,(arrival_spec hn hp).1⟩
  obtain ⟨p,hp,hs,hp'⟩ := chain hn hab.2.2 σ.lower hout d hab.1 ha choice
  intro H
  have hbad := H p hp ((hs.trans hd).symm ▸ hi) (fun _ _ => mem_univ _)
  rw [duration hab hp] at hbad
  linarith [Nat.le_ceil (4*(v*t-h)/3)]

end TetrominoDeposition.Sh.Upright.LocalBox
