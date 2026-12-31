/-
Le Chen. A group whose prefix also passes. Search by induction on the number of
groups, using the fresh group at the last cut. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioGroupProb

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Duration

open Graphical Cell Cell.PhysicalScaleRatio

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

def missed (H G : ℕ → Set Ω) (n : ℕ) : Set Ω :=
  ⋂ i ∈ Finset.range n, (H i ∩ G i)ᶜ

omit [MeasurableSpace Ω] in
lemma missed_step (H G : ℕ → Set Ω) (n : ℕ) :
    missed H G (n+1) = missed H G n \ (H n ∩ G n) := by
  ext ω
  simp only [missed, mem_iInter, Finset.range_add_one, Finset.forall_mem_insert,
    Set.mem_sdiff, mem_compl_iff]
  exact and_comm

/-- Failure after n groups is bounded by the prefix error plus a geometric
term. No independence between a prefix and the groups it contains is used. -/
lemma missed_mass {α : unitInterval} {M : Ω → Bits} (hc : MarkedClocks α P N M)
    {a : ℕ → Time} (ha : Monotone a) {H G : ℕ → Set Ω}
    (hH : ∀ i, MeasurableSet (H i)) (hG : ∀ i, MeasurableSet (G i))
    (h₁ : ∀ i, RecProx P (preStopped N M (a i)) (H i))
    (h₂ : ∀ i, RecProx P (preStopped N M (a (i+1))) (G i))
    (h₃ : ∀ i, RecProx P (preResume N M (a i)) (G i))
    {p : ℝ} (hp : 0 < p) (hg : ∀ i, p ≤ P.real (G i))
    (n : ℕ) (hh : ∀ i < n, P.real (H i)ᶜ ≤ 1/10) :
    P.real (missed H G n) ≤ 1/10 + (1-p)^n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (probReal_le_one (P := P) (missed H G 0)).trans
      (by norm_num : (1:ℝ) ≤ 1/10 + 1)
  | succ n ih =>
    let E := missed H G n
    have hE : RecProx P (preStopped N M (a n)) E := by
      apply RecProx.of_finset _ (Finset.range n) (fun i => (H i ∩ G i)ᶜ)
      intro i hi
      have hlt := Finset.mem_range.mp hi
      exact ((RecProx.stopped_le hc (ha hlt.le) (h₁ i)).inter
        (RecProx.stopped_le hc (ha hlt) (h₂ i))).compl
    have hprod : P.real (E ∩ (H n ∩ G n)) = P.real (E ∩ H n) * P.real (G n) := by
      rw [← inter_assoc]
      exact measureReal_inter_of_cut_prox hc (a n) (hE.inter (h₁ n)) (h₃ n)
    rw [missed_step]
    have he := measureReal_inter_add_sdiff (μ := P) (s := E) ((hH n).inter (hG n))
    rw [hprod] at he
    have hpart := measureReal_inter_add_sdiff (μ := P) (s := E) (hH n)
    have hsmall : P.real (E \ H n) ≤ 1 / 10 :=
      (measureReal_mono (show E \ H n ⊆ (H n)ᶜ from fun _ h => h.2)).trans (hh n n.lt_succ_self)
    have hm := mul_le_mul_of_nonneg_left (hg n) (show 0 ≤ P.real (E ∩ H n) from measureReal_nonneg)
    have hqn : 0 ≤ 1 - p := sub_nonneg.mpr ((hg n).trans (probReal_le_one _))
    have hmul := mul_le_mul_of_nonneg_right (ih fun i hi => hh i (by omega)) hqn
    rw [pow_succ]
    change P.real (E \ (H n ∩ G n)) ≤ _
    change P.real E * _ ≤ _ at hmul
    linarith [mul_le_mul_of_nonneg_right hsmall hp.le,
      congrArg (fun r : ℝ => r*p) hpart]

end TetrominoDeposition.Sh.Duration
