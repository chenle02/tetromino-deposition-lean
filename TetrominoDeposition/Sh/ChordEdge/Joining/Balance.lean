/-
Le Chen. P:sh-chord B2. Balance the two drifts at the moving centre and test the next
displacement. Adapted from Cell/Edge/Joining. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Family

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

open Link.MarkReplace
open Filter
open Edge (lev lev_coe nnJ nnJ_ge nn_lev)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {ρ : Measure Film} [IsProbabilityMeasure ρ] {g : Ω → Film}
  {r T v M C δ ε η d a H l₀ : ℝ} {J i I : ℕ} {t : Time}

lemma centred_sq {μ : Measure Film} [IsProbabilityMeasure μ] {X : Film → ℝ}
    (h1 : Integrable X μ) (h2 : Integrable (fun G => X G ^ 2) μ) :
    Integrable (fun G => (X G - ∫ G, X G ∂μ) ^ 2) μ ∧
      ∫ G, (X G - ∫ G, X G ∂μ) ^ 2 ∂μ ≤ ∫ G, X G ^ 2 ∂μ := by
  set m := ∫ G, X G ∂μ
  have e : (fun G => (X G - m) ^ 2) = fun G => (X G ^ 2 - 2 * m * X G) + m ^ 2 :=
    funext fun G => by ring
  have ia : Integrable (fun G => X G ^ 2 - 2 * m * X G) μ := h2.sub (h1.const_mul (2 * m))
  rw [e]
  refine ⟨ia.add (integrable_const _), ?_⟩
  rw [integral_add ia (integrable_const _), integral_sub h2 (h1.const_mul _), integral_const_mul,
    integral_const]
  simp only [probReal_univ, one_smul]
  nlinarith [sq_nonneg m]

/-- For a prescribed displacement relative to the new centre, take the integer
part of the fraction of fast windows needed to match its mean. -/
def count (m : Bool → ℝ) (n : ℕ) (z : ℝ) :=
  ⌊(z - n * m false) / (m true - m false)⌋₊

lemma balance {m : Bool → ℝ} {n : ℕ} {z : ℝ}
    (hr : 0 < r) (hd : 0 < d)
    (hf : (1-d/4)*r ≤ m true) (hs : m false ≤ (1-d)*r)
    (hf' : m true ≤ r) (hs' : -r ≤ m false)
    (hz : |z - (1-d/2)*n*r| ≤ d/16*n*r) :
    let a := count m n z
    (z - ∑ j ∈ range n, m (decide (j < a)))^2 ≤ (2*r)^2 := by
  let c := (1-d/2)*r
  let R := m true - c
  let L := c - m false
  have hp : 0 < R := by unfold R c; nlinarith
  have hq : 0 < L := by unfold L c; nlinarith
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hR : d/16*r ≤ R := by unfold R c; nlinarith
  have hL : d/16*r ≤ L := by unfold L c; nlinarith
  have h1 : -((n:ℝ)*L) ≤ z - n*c := by
    unfold c
    linarith [(abs_le.mp hz).1,mul_le_mul_of_nonneg_left hL hn]
  have h2 : z - n*c ≤ (n:ℝ)*R := by
    unfold c
    linarith [(abs_le.mp hz).2,mul_le_mul_of_nonneg_left hR hn]
  obtain ⟨ha,h0,hu⟩ := Edge.count_mean hp hq h1 h2
  let a := count m n z
  have he : ⌊(z - n*c + n*L) / (R + L)⌋₊ = a := by
    unfold a count R L
    ring_nf
  rw [he] at ha h0 hu
  have he' : (∑ j ∈ range n, m (decide (j < a))) =
      a * m true + ((n-a:ℕ):ℝ)*m false := by
    have hs (j : ℕ) : m (decide (j < a)) = if j < a then m true else m false := by
      by_cases h : j < a <;> simp [h]
    rw [sum_congr rfl fun j _ => hs j,Edge.sum_ite_range,min_eq_left ha]
  change (z - ∑ j ∈ range n, m (decide (j < a)))^2 ≤ (2*r)^2
  rw [he',Nat.cast_sub ha]
  rw [Nat.cast_sub ha] at h0 hu
  unfold R L at h0 hu
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- One level, on the fresh record before the later levels. Here z is
the required displacement minus the next centre. -/
theorem step (hc : Inputs μ ρ frames labels) {k : Kit} (hrules : Rules μ r k)
    (hC : 0 < C) (hr : 0 < r) (hd : 0 < d)
    (hf : ∀ b, Stats ρ k b v M r C (turn d r b))
    (n : ℕ) (hn : 1 ≤ n) {z θ : ℝ}
    (hθ : d/32*n*r ≤ θ) (hz : |z - (1-d/2)*n*r| ≤ d/16*n*r) :
    ρ {g | θ < |z - (k.blk v (fun j => decide (j < count (k.avg ρ) n z)) n 0 0 g).1|} ≤
      ENNReal.ofReal ((8+2*C) / ((d/32)^2*n)) := by
  have hcs := fun b => centred_sq (μ:=ρ) (hf b).int (hf b).int_sq
  have ht : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  have hh := blk_cheb k v (fun j => decide (j < count (k.avg ρ) n z))
    hc hrules.ch hrules.wt (k.avg ρ) (fun b => (hf b).int)
    (fun b => (hcs b).1) (fun _ => rfl) (fun b => (hcs b).2.trans (hf b).sq) n z ht
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  have h₁ : (1-d/4)*r ≤ k.avg ρ true := by simpa [turn] using (hf true).mean
  have h₂ : k.avg ρ false ≤ (1-d)*r := by simpa [turn] using (hf false).mean
  have hb := balance (m:=k.avg ρ) hr hd h₁ h₂ (hf true).upper (hf false).lower hz
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply Edge.cheb_ratio (by positivity) hr (by positivity) (by positivity) _ hθ
  linarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg r)]

end TetrominoDeposition.Sh.ChordEdge.Joining
