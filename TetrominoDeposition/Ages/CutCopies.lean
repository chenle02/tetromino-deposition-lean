/-
Le Chen. Independent copies of the short score at two deterministic cuts. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.CutCopiesWinner
public import TetrominoDeposition.Ages.JoinLaw
public import TetrominoDeposition.Ages.RealPartition

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Function

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {s t : ℝ}

/-- Partition the future event by the chosen site. Each fixed site has
the same earlier score law, independent of its part of the partition. -/
lemma cut_selected (h : LineInput.{v}) (hk : X.KernelInput) (hs : 0 ≤ s)
    {Z : Ω → ℤ} (hz : ∀ i, X.Reads (X.future s) {ω | Z ω = i})
    {E : Set Ω} (he : X.Reads (X.future s) E) (u a : ℝ) :
    X.law.real {ω | a < X.score 0 s u 0 ω} * X.law.real E =
      X.law.real {ω | a < X.score 0 s u (Z ω) ω ∧ ω ∈ E} := by
  let L (i : ℤ) := {ω | a < X.score 0 s u i ω}
  let R (i : ℤ) := E ∩ {ω | Z ω = i}
  have hl (i : ℤ) : X.Reads (X.past s) (L i) :=
    (X.past_sees h le_rfl hs (zero_add s).le).score hk le_rfl hs u i
      (fun b => a < b) (fun _ _ hab ha => ha.trans_le hab)
  have hr (i : ℤ) : X.Reads (X.future s) (R i) := he.inter (hz i)
  have hd : Pairwise (Disjoint on R) :=
    fun _ _ hij => Set.disjoint_left.mpr fun _ hi hj => hij (hi.2.symm.trans hj.2)
  have hd' : Pairwise (Disjoint on (fun i => L i ∩ R i)) :=
    fun _ _ hij => (hd hij).mono inter_subset_right inter_subset_right
  obtain ⟨hp,hf,hi⟩ := X.clock_cut h s
  have hR := real_partition hd (fun i => (hr i).nullSet hf)
  have hI := real_partition hd' (fun i => ((hl i).nullSet hp).inter ((hr i).nullSet hf))
  have hprod (i : ℤ) : X.law.real (L i ∩ R i) = X.law.real (L 0) * X.law.real (R i) := by
    rw [(hl i).indep (hr i) hi]
    exact congrArg (· * X.law.real (R i)) (congrArg ENNReal.toReal (X.score_exceed_eq h 0 s u i a))
  have h₁ : E = ⋃ i, R i := by ext ω; simp [R]
  have h₂ : {ω | a < X.score 0 s u (Z ω) ω ∧ ω ∈ E} = ⋃ i, L i ∩ R i := by
    ext ω
    simp [L,R]
  simp_rw [hprod] at hI
  rw [h₂,h₁]
  exact (hR.mul_left (X.law.real (L 0))).unique hI

lemma cut_copies (h : LineInput.{v}) (hk : X.KernelInput)
    (hs : 0 ≤ s) (hst : s ≤ t) (u : ℝ) :
    ∃ Z : Ω → ℤ, (∀ᵐ ω ∂X.law, X.HasScore s t u (Z ω) 0 ω (X.score s t u 0 ω)) ∧
      ∀ a b : ℝ, X.law.real {ω | a < X.score 0 s u 0 ω} *
        X.law.real {ω | X.score 0 s u 0 ω ≤ b} =
        X.law.real {ω | a < X.score 0 s u (Z ω) ω ∧ X.score t s u 0 ω ≤ b} := by
  have ht := hs.trans hst
  obtain ⟨Z,hw,hz⟩ := (X.future_sees h hk hs le_rfl t).choose_winner hk hs ht u 0
  refine ⟨Z,hw,?_⟩
  intro a b
  have he := (X.future_sees h hk hs hst s).score_le hk ht hs u 0 b
  have hb : X.law.real {ω | X.score t s u 0 ω ≤ b} =
      X.law.real {ω | X.score 0 s u 0 ω ≤ b} :=
    congrArg ENNReal.toReal ((X.score_law h t s u 0).measure_mem_eq (measurableSet_Iic (a := b)))
  rw [← hb]
  exact cut_selected h hk hs hz he u a

end TetrominoDeposition.Ages.Diagram
