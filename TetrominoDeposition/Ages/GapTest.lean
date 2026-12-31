/-
Le Chen. Comparing an independent path to the stationary current. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapUniform
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include G in
lemma path_test {P : Profile ℝ} {ω : Ω} {x y : ℤ} {q : ℝ}
    (n : ℕ) (hn : good (X.N ω)) (hd : Cell.exactDepth (X.N ω))
    (hP : P 0 = 0) (hp : X.HasScore 0 (Y.time n) 0 x y ω q)
    (hy : |(y:ℝ)| ≤ A*Y.W n)
    (hi : |Y.dev n P x| ≤ ε*Y.B n)
    (ho : Y.out n (P,ω) ∉ Y.high n A ε)
    (hs : |Y.S n (Y.out n (P,ω)) - Y.S n P| ≤ δ) (hA : δ*A ≤ ε) :
    q-Y.time n*X.speed 0+Y.S n P*((x:ℝ)-y)*Y.H n ≤
      Y.gain n (P,ω)+3*ε*Y.B n := by
  have h₁ := (evolve_output G.line hn hd _ P _).1 _ _ hp
  have h₂ : Y.dev n (Y.out n (P,ω)) y ≤ ε*Y.B n :=
    le_of_not_gt fun h => ho ⟨y,hy,h⟩
  have he := (Y.affine_bound G n hs hy).trans
    (mul_le_mul_of_nonneg_right hA (G.B_pos (Y.one n)).le)
  have h₃ := (abs_le.mp hi).1
  simp only [dev,affine,gain,current,out,repin,hP] at h₂ he h₃ ⊢
  linarith only [h₁,h₂,he,h₃]

def testBad (n : ℕ) (A ε δ : ℝ) : Set (Profile ℝ × Ω) :=
  {z | Y.out n z ∈ Y.high n A ε} ∪ {z | δ < |Y.S n (Y.out n z) - Y.S n z.1|}

lemma out_measurable (n : ℕ) : Measurable (Y.out n) :=
  Measurable.of_eval fun i => (X.evolve_joint (Y.time n) i).sub (X.evolve_joint (Y.time n) 0)

lemma testBad_measurable (n : ℕ) (A ε δ : ℝ) : MeasurableSet (Y.testBad n A ε δ) :=
  ((Y.high_measurable n A ε).preimage (Y.out_measurable n)).union
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (((Y.S_measurable n).comp (Y.out_measurable n)).sub ((Y.S_measurable n).comp measurable_fst))))

include G in
lemma test_prob {η : ℝ} (hA : 1 ≤ A) (he : 0 < ε) (hd : 0 < δ)
    (hη : 0 < η) (hle : δ ≤ η) :
    ∀ᶠ n in atTop, (ν.prod X.law).real (Y.testBad n A ε δ) ≤ 2*η := by
  have hν := G.limit.1
  filter_upwards [Y.uniform_upper G hA he hη,Y.slope_time G le_rfl hd] with n hn hs
  have ht := zero_le_one.trans (Y.one n)
  have hm := ((G.inv.2 _ ht).1).measureReal_eq (Y.high_measurable n A ε)
  rw [two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add (hm.trans_le hn)
    ((hs _ ⟨ht,(one_mul _).ge⟩).trans hle))

end GapRow

end Diagram

end TetrominoDeposition.Ages
