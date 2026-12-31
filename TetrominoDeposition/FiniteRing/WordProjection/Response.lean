/-
Le Chen. L:word-projection. The response of one translated pair after a fixed suffix. Book,
Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.WordProjection.Centered
public import TetrominoDeposition.FiniteRing.WordProjection.Exterior
public import TetrominoDeposition.FiniteRing.WordProjection.Iteration

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Test

open MeasureTheory ProbabilityTheory Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
    {fast slow : List (Letter L)} {S P : Finset (ZMod L)}

def score (f : Surface L) (v w : List (Letter L)) (z : ZMod L) (b : List (Letter L)) : ℝ :=
  value (run (w.map (turn z)) (run b f)) v

private lemma response_hit (ha : Admissible L μ) (W : WordPair fast slow S P)
    (hi : ∀ g, 0 < μ.real {g} → isolatedFrom fast slow P g)
    {w : List (Letter L)} (hw : w = fast ∨ w = slow)
    (f : Surface L) (v : List (Letter L)) (n : ℕ) (z : ZMod L) :
    avg L μ (n+fast.length) (fun b => value (run b f) v * hit w P z b) =
    ticket μ n fast * avg L μ n (vacant (inRegion P z) (score f v w z)) := by
  apply test_hit W hw
  intro b hb he
  unfold score
  rw [commute ha hi hb hw he f, he]

private lemma difference (ha : Admissible L μ) (W : WordPair fast slow S P)
    (hi : ∀ g, 0 < μ.real {g} → isolatedFrom fast slow P g)
    (f : Surface L) (v : List (Letter L)) (n : ℕ) (z : ZMod L) :
    avg L μ (n+fast.length) (fun b => value (run b f) v * sign fast slow P z b) =
      ticket μ n fast * avg L μ n
        (vacant (inRegion P z) (fun b => score f v fast z b - score f v slow z b)) := by
  have e (b : List (Letter L)) :
      vacant (inRegion P z) (fun w => score f v fast z w - score f v slow z w) b =
      vacant (inRegion P z) (score f v fast z) b - vacant (inRegion P z) (score f v slow z) b := by
    unfold vacant
    split <;> simp
  simp only [sign,mul_sub]
  rw [avg_diff, response_hit ha W hi (.inl rfl), response_hit ha W hi (.inr rfl),
    ← mul_sub, ← avg_diff]
  rw [funext e]

lemma response (ha : Admissible L μ) (W : WordPair fast slow S P)
    (hi : ∀ g, 0 < μ.real {g} → isolatedFrom fast slow P g)
    (n : ℕ) (hn : n ≤ L / 1024) (f : Surface L) (v : List (Letter L)) :
    ticket μ n fast * (5/6 + value f v - avg L μ n (fun w => value (run w f) v)) ≤
    avg L μ (n+fast.length) (fun w => value (run w f) v * totalSign fast slow P w) := by
  obtain ⟨z,hz⟩ := witness W f v
  let X (y : ZMod L) := vacant (inRegion P y) (fun b => score f v fast y b - score f v slow y b)
  have hz' : 5/6 + value f v - avg L μ n (fun w => value (run w f) v) ≤ avg L μ n (X z) := by
    let A : List (Letter L) → ℝ := vacant (inRegion P z) (fun _ => 1)
    have h : avg L μ n (fun b => A b + value f v - value (run b f) v) ≤
        avg L μ n (X z) := by
      apply avg_le
      intro b hb
      have hg := run_grows (supported_fit ha hb) f
      unfold X A vacant score value
      split
      · linarith only [hz _ hg]
      · obtain ⟨y,hy⟩ := suffix_site v f 0
        linarith only [hy (run b f), hg y]
    have hc : avg L μ n (fun b => A b + value f v) = avg L μ n A + value f v := by
      unfold avg
      rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,probReal_univ,one_smul]
    rw [avg_diff,hc] at h
    have hA : 5/6 ≤ avg L μ n A := exterior μ (region_card W) z n hn
    exact (sub_le_sub (add_le_add hA le_rfl) le_rfl).trans h
  have hp (y : ZMod L) : 0 ≤ ticket μ n fast * avg L μ n (X y) := by
    apply mul_nonneg (ticket_nonneg _ _ _)
    refine integral_nonneg fun u => ?_
    unfold X vacant
    split
    · exact sub_nonneg.mpr (dominates W v y _)
    · exact le_rfl
  simp only [totalSign,Finset.mul_sum]
  rw [avg_sum _ (fun y b => value (run b f) v * sign fast slow P y b)]
  simp_rw [difference ha W hi]
  exact (mul_le_mul_of_nonneg_left hz' (ticket_nonneg _ _ _)).trans
    (Finset.single_le_sum (f := fun y => ticket μ n fast * avg L μ n (X y))
      (fun y _ => hp y) (Finset.mem_univ z))

end TetrominoDeposition.FiniteRing.Test
