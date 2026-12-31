/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.SliceHistogram

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {n : Counts} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {r m i : ℕ} {y j : ℤ} {u b : ℝ}

lemma rows_total (K : Finset ℤ) (H : List Letter) :
    (rows (fun i => decide (i ∈ K)) H).length = ∑ i ∈ K, (lettersFrom i H).length := by
  induction H with
  | nil =>
    exact (Finset.sum_eq_zero (s:=K) (f:=fun i => (lettersFrom i []).length)
      (fun _ _ => rfl)).symm
  | cons z H ih =>
    let φ := fun i : ℤ => if z.1 = i then (1:ℕ) else 0
    have e (i : ℤ) : (lettersFrom i (z::H)).length = (lettersFrom i H).length + φ i := by
      by_cases g : z.1 = i
      · rw [lettersFrom,List.filter_cons_of_pos (by exact beq_iff_eq.mpr g),List.length_cons]
        unfold φ
        rw [ite_eq_left g]
        rfl
      · rw [lettersFrom,List.filter_cons_of_neg (by exact fun h => g (beq_iff_eq.mp h))]
        unfold φ
        rw [ite_eq_right g,Nat.add_zero]
        rfl
    have hφ : ∑ i ∈ K, φ i = if z.1 ∈ K then 1 else 0 := Finset.sum_ite_eq K z.1 _
    rw [Finset.sum_congr rfl (fun i _ => e i),Finset.sum_add_distrib,hφ,← ih]
    by_cases g : z.1 ∈ K
    · rw [ite_eq_left g,rows,List.filter_cons_of_pos (by exact decide_eq_true g)]
      rfl
    · rw [ite_eq_right g,rows,List.filter_cons_of_neg (by exact fun h => g (of_decide_eq_true h))]
      rfl

lemma apart (a b i l : ℤ) (hin : i ∈ Finset.Icc a b) (hout : l ∉ Finset.Icc a b)
    (hl : l ≠ a-2 ∧ l ≠ a-1 ∧ l ≠ b+1 ∧ l ≠ b+2) :
    i+2 < l ∨ l+2 < i := by
  rw [Finset.mem_Icc] at hin hout
  omega

lemma sheltered.component {H : List Letter} (hs : sheltered n s t j m)
    (hc : ∀ i : ℤ, (lettersFrom i H).length ≤ n i t - n i s) :
    ∃ p : ℤ → Bool, p j = true ∧ separatedRows p H ∧ (rows p H).length ≤ m := by
  classical
  obtain ⟨a,b,ha,hb,h₁,h₂,h₃,h₄,hm⟩ := hs
  have hz (z : Letter) (h : z ∈ H) : n z.1 t ≠ n z.1 s := by
    intro e
    have h' : z ∈ lettersFrom z.1 H := List.mem_filter.mpr ⟨h,by simp⟩
    have g := hc z.1
    rw [e,Nat.sub_self] at g
    exact (Nat.not_lt_of_ge g) (List.length_pos_of_mem h')
  have hq (z : Letter) (h : z ∈ H) :
      z.1 ≠ a-2 ∧ z.1 ≠ a-1 ∧ z.1 ≠ b+1 ∧ z.1 ≠ b+2 := by
    have ht := hz z h
    exact ⟨fun e => ht (e.symm ▸ h₁),fun e => ht (e.symm ▸ h₂),
      fun e => ht (e.symm ▸ h₃),fun e => ht (e.symm ▸ h₄)⟩
  refine ⟨fun i => decide (i ∈ Finset.Icc a b),by simp [ha,hb],?_,?_⟩
  · intro z g w f he
    have x := hq z g
    have y := hq w f
    by_cases hz' : z.1 ∈ Finset.Icc a b <;> by_cases hw' : w.1 ∈ Finset.Icc a b
    · exact (he (by simp [hz',hw'])).elim
    · exact apart a b _ _ hz' hw' y
    · exact (apart a b _ _ hw' hz' x).symm
    · exact (he (by simp [hz',hw'])).elim
  · rw [rows_total]
    exact (Finset.sum_le_sum fun i _ => hc i).trans hm

end Competition

end TetrominoDeposition.Cell
