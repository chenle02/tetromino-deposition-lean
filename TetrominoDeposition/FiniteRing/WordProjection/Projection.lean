/-
Le Chen. L:word-projection. Delete a window on a cofinal subsequence and take the fixed-count
limit. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.WordProjection.Response
public import TetrominoDeposition.FiniteRing.WordProjection.Asymptotics
public import TetrominoDeposition.Ring.DepthCost
public import TetrominoDeposition.Ring.RateClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Test

open MeasureTheory ProbabilityTheory Graphical TetrominoDeposition.Ring

open Filter
open scoped Topology

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {fast slow : List (Letter L)} {S P : Finset (ZMod L)}

omit [NeZero L] in
private lemma scalar {q x y V : ℝ} {j : ℕ} (hL : (0:ℝ) < L) (hq : 0 ≤ q)
    (he : y - x ≤ 1/3)
    (hv : (j:ℝ) * (2*(1/(156*(L:ℝ)))*q*(5/6 + x - y) -
      (1/(156*(L:ℝ)))^2 * (78*q*L)) ≤ V) :
    q * j ≤ 312 * (L : ℝ) * V := by
  have hn := mul_le_mul_of_nonneg_right he (show 0 ≤ (j:ℝ)*q by positivity)
  have hm := mul_le_mul_of_nonneg_left hv (show 0 ≤ 312*(L:ℝ) by positivity)
  refine le_trans ?_ hm
  field_simp
  linarith

private lemma subsequence (ha : Admissible L μ) (W : WordPair fast slow S P)
    (hi : ∀ g, 0 < μ.real {g} → isolatedFrom fast slow P g)
    (n : ℕ) (hn : n ≤ L / 1024) :
    ∃ᶠ N : ℕ in atTop, ticket μ n fast * ((N / (n + fast.length) : ℕ) : ℝ) ≤
      312 * (L : ℝ) * variance (originColumn id N) (streamLaw L μ) := by
  let k := n + fast.length
  have hk : 0 < k := by have := W.1; unfold k; omega
  have hL : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hb (i : ℕ) : level μ (0 : Surface L) i ≤ 0 + 96 * Real.exp 1 / L * i := by
    rw [zero_add,div_mul_eq_mul_div,le_div_iff₀ hL,mul_comm]
    exact depth_mean_cost ha (stream_iid L μ) i
  have hf := frequent hn hb
  apply frequently_atTop.mpr
  intro B
  obtain ⟨i,hB,hi'⟩ := frequently_atTop.mp hf B
  let N := i + k
  let j := N / k
  let r := N % k
  have hj : 1 ≤ j := (Nat.le_div_iff_mul_le hk).mpr (by dsimp [N]; omega)
  have eN : j*k + r = N := by rw [Nat.mul_comm]; exact Nat.div_add_mod N k
  have ei : (j-1)*k + r = i := by
    rw [Nat.sub_mul,one_mul]
    have h := Nat.mul_le_mul_right k hj
    dsimp only [N] at eN
    omega
  let X := originColumn (L := L) id N
  let c := ∫ z, X z ∂streamLaw L μ
  have he := iterate μ (n := n) (totalSign fast slow P) (centered W n) (budget W n)
    (response ha W hi n hn) j r (0 : Surface L) c
  rw [eN,ei,avg_prefix (stream_iid L μ)] at he
  refine ⟨N, hB.trans (Nat.le_add_right _ _), ?_⟩
  have hm : AEMeasurable (originColumn id N) (streamLaw L μ) :=
    (height_columns ha (stream_iid L μ) N 0).aemeasurable
  rw [variance_eq_integral hm]
  exact scalar hL (ticket_nonneg μ n fast) hi' he

lemma projected {σ : ℝ} (ha : Admissible L μ) (W : WordPair fast slow S P)
    (hi : ∀ g, 0 < μ.real {g} → isolatedFrom fast slow P g)
    (hv : Tendsto (fun N : ℕ => variance (originColumn id N) (streamLaw L μ) / N)
      atTop (𝓝 σ)) :
    ticket μ (L/1024) fast / ((L/1024 + fast.length : ℕ):ℝ) ≤ 312 * (L:ℝ) * σ := by
  have h := W.1
  exact lowerRate (by omega) hv (subsequence ha W hi (L/1024) le_rfl)

end TetrominoDeposition.FiniteRing.Test
