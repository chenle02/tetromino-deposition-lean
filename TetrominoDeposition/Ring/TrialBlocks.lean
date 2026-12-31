/-
Le Chen. The exact mass of a block with a specified mark and anchor sequence. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.Miss
public import TetrominoDeposition.Ring.Sweep
public import TetrominoDeposition.Ring.UnitSpeed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ] {g : Mark}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → ℕ → Letter L}

def trials (z : ℕ → Letter L) (i : ℕ) (j : Fin (2*L)) := z (i*(2*L)+j.val)

omit [NeZero L] in
lemma blocks_injective (L : ℕ) :
    Injective (fun p : Σ _i : ℕ, Fin (2*L) => p.1*(2*L) + p.2.val) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  change i*(2*L)+a.val = j*(2*L)+b.val at he
  have hi : i = j := by
    rcases lt_trichotomy i j with hl | heq | hl
    · have h := Nat.mul_le_mul_right (2*L) hl
      rw [Nat.succ_mul] at h
      omega
    · exact heq
    · have h := Nat.mul_le_mul_right (2*L) hl
      rw [Nat.succ_mul] at h
      omega
  subst j
  rw [Fin.val_injective (Nat.add_left_cancel he)]

omit [IsProbabilityMeasure μ] in
lemma IID.trials (h : IID P (letterLaw L μ) Z) :
    IID P (wordLaw L μ (2*L)) (Ring.trials ∘ Z) := by
  refine ⟨Measurable.of_eval fun _ => Measurable.of_eval fun _ => h.1.eval,
    Cell.regroup h.1 h.2.1 (fun i (j : Fin (2*L)) => i*(2*L)+j.val) (blocks_injective L),?_⟩
  intro i
  exact ((h.later (i*(2*L))).prefix_law (2*L))

omit [NeZero L] in
lemma reset_mark {a : Letter L} (ha : a ∈ resetWord L g) : a.2 = g := by
  simp only [resetWord,List.mem_append,List.mem_singleton,sweep_mem] at ha
  rcases ha with ((⟨_,_,rfl⟩ | rfl) | ⟨_,_,rfl⟩) <;> rfl

omit [IsProbabilityMeasure μ] in
lemma letter_mass (μ : Measure Mark) (a : Letter L) :
    (letterLaw L μ).real {a} = μ.real {a.2} / (L : ℝ) := by
  obtain ⟨x,g⟩ := a
  rw [measureReal_def,letterLaw,← singleton_prod_singleton,Measure.prod_prod,uniformOn_univ,
    Measure.count_singleton,ZMod.card,ENNReal.toReal_mul,ENNReal.toReal_div,
    ENNReal.toReal_one,ENNReal.toReal_natCast]
  change 1 / (L : ℝ) * μ.real {g} = μ.real {g} / L
  ring

lemma word_atom {w : List (Letter L)} (hw : w.length = 2*L) (hg : ∀ a ∈ w, a.2 = g) :
    ∃ v : Fin (2*L) → Letter L, List.ofFn v = w ∧
      (wordLaw L μ (2*L)).real {v} = resetChance L μ g := by
  have exists_v (n : ℕ) (he : w.length = n) : ∃ v : Fin n → Letter L, List.ofFn v = w := by
    subst n
    exact ⟨w.get,List.ofFn_get w⟩
  obtain ⟨v,rfl⟩ := exists_v _ hw
  refine ⟨v,rfl,?_⟩
  rw [measureReal_def,wordLaw,Measure.pi_singleton,ENNReal.toReal_prod]
  calc
    _ = ∏ _i : Fin (2*L), μ.real {g} / (L : ℝ) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← measureReal_def,letter_mass,hg (v i) (List.mem_ofFn.mpr ⟨i,rfl⟩)]
    _ = _ := by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,resetChance]

end TetrominoDeposition.Ring
