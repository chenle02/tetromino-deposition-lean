/-
Le Chen. Unit (iii) AffineTails: Markov's inequality, nonnegative integer
passage extraction, and the pointwise extension lower bound for joining a
maximizing piece to a fresh nonnegative-weight connecting leg.
-/
module

public import TetrominoDeposition.Speed.AffineTails.CutPassage

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

/-- First-moment Markov inequality for `|X|` with no measurability side goals. -/
lemma markov_abs_real_le {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {X : S → ℝ} (hX : Integrable X P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |X ω|} ≤ (∫ ω, |X ω| ∂P) / ε := by
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (f := fun ω => |X ω|) (Eventually.of_forall fun ω => abs_nonneg _) hX.abs ε
  have h2 : P.real {ω | ε ≤ |X ω|} * ε ≤ ∫ ω, |X ω| ∂P := by
    rw [mul_comm]
    exact h1
  exact (le_div_iff₀ hε).mpr h2

/-- On good records a nonnegative `passage` is the cast of a nonnegative integer `q`. -/
lemma passage_int_of_nonneg {n : Counts} {b : Marks} {s t : Time} {x y : ℤ}
    (_hn : good n) (_hst : s ≤ t) (hp : (0 : WithBot ℤ) ≤ passage n b s t x y) :
    ∃ q : ℤ, (0 : ℝ) ≤ (q : ℝ) ∧ passage n b s t x y = (↑q : WithBot ℤ) := by
  unfold passage at hp ⊢
  split_ifs at hp ⊢ with h
  · refine ⟨sSup (weightsAt n b s t x y), ?_, rfl⟩
    have hz : (0 : ℤ) ≤ sSup (weightsAt n b s t x y) := by
      exact_mod_cast hp
    exact_mod_cast hz
  · have hlt : (⊥ : WithBot ℤ) < (0 : WithBot ℤ) := WithBot.bot_lt_coe (0 : ℤ)
    exact absurd hp (not_le_of_gt hlt)

lemma leg_mk {n : Counts} {b : Marks} {s t : Time} {x y : ℤ} {v : ℝ} {q : ℤ}
    (hp : (↑q : WithBot ℤ) ≤ passage n b s t x y) :
    leg n b s t x y v ((q : ℝ) + v * ((x : ℝ) - (y : ℝ))) :=
  ⟨q, hp, rfl⟩

/-- Join a piece ending at `y` over `(0, s]` to a connecting leg over `(s, s + m]` ending
at `y_c` (`|y - y_c| ≤ L`). On success of the connection, the joined piece bounds the
window score at fixed output `y_c` from below, with an explicit linear loss. -/
lemma winScore_lower_of_join {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] {N : S → Counts} {B : S → Bits}
    {u ν θ : ℝ} {x y y_c q₁ : ℤ} {s : Time} {m : ℕ} {L : ℝ}
    (_hL : 0 ≤ L) (hmm : (0 : ℝ) ≤ (m : ℝ))
    (hy_dist : |((y : ℝ) - y_c)| ≤ L)
    (ω : S) (hn : good (N ω)) (he : exactDepth (N ω))
    (hpass₁ : passage (N ω) (marks (B ω)) (0 : Time) s x y = (↑q₁ : WithBot ℤ))
    (hconn : ¬ (passage (N ω) (marks (B ω)) s (s + (m : Time)) y y_c <
      (0 : WithBot ℤ))) :
    (q₁ : ℝ) + (u + θ) * ((x : ℝ) - y) - (s : ℝ) * (velocity P N (marks ∘ B) u + ν * θ) -
        (|u + θ| * L + (m : ℝ) * |velocity P N (marks ∘ B) u + ν * θ|) ≤
      winAffineScore P N B u ν θ y_c
        (⟨(0, s + (m : Time)), bot_le⟩ : Window) ω := by
  have hge0 : (0 : WithBot ℤ) ≤ passage (N ω) (marks (B ω)) s (s + (m : Time)) y y_c :=
    le_of_not_gt hconn
  obtain ⟨q₂, hq₂0, hpass₂⟩ := passage_int_of_nonneg hn (le_add_right (le_refl s)) hge0
  have hleg₁ : leg (N ω) (marks (B ω)) (0 : Time) s x y (u + θ)
      ((q₁ : ℝ) + (u + θ) * ((x : ℝ) - y)) :=
    leg_mk (le_of_eq hpass₁.symm)
  have hleg₂ : leg (N ω) (marks (B ω)) s (s + (m : Time)) y y_c (u + θ)
      ((q₂ : ℝ) + (u + θ) * ((y : ℝ) - y_c)) :=
    leg_mk (le_of_eq hpass₂.symm)
  have hjoin := leg.join hn (zero_le : (0 : Time) ≤ s) (le_add_right (le_refl s)) hleg₁ hleg₂
  have hlow := leg_to_winAffineScore_le P N B u ν θ
    (bot_le : (0 : Time) ≤ s + (m : Time)) ((q₁ : ℝ) + (u + θ) * ((x : ℝ) - y) +
      ((q₂ : ℝ) + (u + θ) * ((y : ℝ) - y_c))) ω hn he hjoin
  have hdur : (((s + (m : Time) : Time)) : ℝ) - ((0 : Time) : ℝ) = (s : ℝ) + (m : ℝ) := by
    simp [NNReal.coe_add]
  have hboundL : |u + θ| * |((y : ℝ) - y_c)| ≤ |u + θ| * L :=
    mul_le_mul_of_nonneg_left hy_dist (abs_nonneg _)
  have hneg : -(|u + θ| * L) ≤ (u + θ) * ((y : ℝ) - y_c) := by
    have h1 := neg_abs_le ((u + θ) * ((y : ℝ) - y_c))
    have h2 : |(u + θ) * ((y : ℝ) - y_c)| = |u + θ| * |(y : ℝ) - y_c| := abs_mul _ _
    rw [h2] at h1
    linarith
  have hposm : (m : ℝ) * (velocity P N (marks ∘ B) u + ν * θ) ≤
      (m : ℝ) * |velocity P N (marks ∘ B) u + ν * θ| := by
    have h1 := le_abs_self ((m : ℝ) * (velocity P N (marks ∘ B) u + ν * θ))
    rw [abs_mul, abs_of_nonneg hmm] at h1
    exact h1
  have hlow' : (((q₁ : ℝ) + (u + θ) * ((x : ℝ) - y)) +
      ((q₂ : ℝ) + (u + θ) * ((y : ℝ) - y_c))) - ((s : ℝ) + (m : ℝ)) *
        (velocity P N (marks ∘ B) u + ν * θ) ≤
      winAffineScore P N B u ν θ y_c (⟨(0, s + (m : Time)), bot_le⟩ : Window) ω := by
    rw [← hdur]
    exact hlow
  linarith

end AffineTails
end TetrominoDeposition.Speed
