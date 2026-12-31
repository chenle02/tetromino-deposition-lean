/-
Le Chen. Growth of widths and dyadic indices along a list of hits. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapSetup
public import TetrominoDeposition.Ages.RatioIterate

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

/-- Only the growth, monotone slopes and record equality are needed
from the particular choice of first hitting times. -/
structure HitList (X : Diagram Ω) (cap : ℝ) (T : ℕ → ℝ) : Prop where
  one : ∀ i, 1 ≤ T i
  record : ∀ i, X.envelope 0 (1/8) (T i) = 1+X.fluct (T i) 0
  twice : ∀ i, 2*X.envelope 0 (1/8) (T i) ≤ X.envelope 0 (1/8) (T (i+1))
  anti : Antitone (fun i => X.slope 0 (1/8) cap (T i))

def LongLists (X : Diagram Ω) (cap : ℝ) (T : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ i : ℕ,
    X.slope 0 (1/8) cap (T i)/2 < X.slope 0 (1/8) cap (T (i+N))

namespace HitList

lemma grow (ht : X.HitList cap T) (i n : ℕ) :
    2^n*X.envelope 0 (1/8) (T i) ≤ X.envelope 0 (1/8) (T (i+n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left ih zero_le_two).trans (ht.twice _)

lemma dyadic (ht : X.HitList cap T) (G : X.GapSetup ν cap) :
    ∃ f : ℕ → ℕ, (∀ i, (2:ℝ)^(f i) ≤ X.width 0 (1/8) cap (T i)) ∧
      (∀ i, X.width 0 (1/8) cap (T i) < 2*(2:ℝ)^(f i)) ∧
      ∀ i n : ℕ, f i + n ≤ f (i+n) := by
  choose f hf hf' using fun i => exists_nat_pow_near (G.W_one (ht.one i)) one_lt_two
  have h₁ (i) : X.width 0 (1/8) cap (T i) < 2*(2:ℝ)^(f i) := by
    simpa only [pow_succ'] using hf' i
  refine ⟨f,hf,h₁,?_⟩
  intro i n
  have h₂ := G.H_pos (ht.one (i+n))
  have h₃ : 2^n*X.width 0 (1/8) cap (T i) ≤ X.width 0 (1/8) cap (T (i+n)) := by
    unfold width
    rw [← mul_div_assoc]
    exact div_le_div₀ (G.B_pos (ht.one (i+n))).le (ht.grow i n) h₂ (ht.anti (Nat.le_add_right _ _))
  have h₄ := ((mul_le_mul_of_nonneg_left (hf i) (by positivity : 0 ≤ (2:ℝ)^n)).trans
    h₃).trans_lt (h₁ _)
  rw [← pow_add,← pow_succ'] at h₄
  have hlt := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h₄
  omega

end HitList

end Diagram

end TetrominoDeposition.Ages
