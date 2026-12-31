/-
Le Chen. Moments. The local tests at one pair (i,x) are independent over the scales.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.CutsFailures
public import TetrominoDeposition.Shells.Count.Bound
public import TetrominoDeposition.Shells.Diameter.Regions

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Exchange.Moments

open Shells Shells.Count
open Cell (AxisZ)

/-- E:tt-grid. The centre of the pair (i,x) at scale r. -/
def centre (r W : ℝ) (i x : ℤ) : Centre :=
  (r*⌊(i:ℝ)/r⌋-20*r,⌈W⌉*⌊(x:ℝ)/⌈W⌉⌋)

lemma centre_time {r W : ℝ} (hr : 0 < r) (i x : ℤ) :
    (i:ℝ)-21*r ≤ (centre r W i x).1 ∧ (centre r W i x).1+r ≤ (i:ℝ)-19*r := by
  have h1 := Int.floor_le ((i:ℝ)/r)
  have h2 := Int.lt_floor_add_one ((i:ℝ)/r)
  rw [le_div_iff₀ hr] at h1
  rw [div_lt_iff₀ hr] at h2
  unfold centre
  constructor <;> nlinarith

/-- Rectangles at distinct dyadic scales have disjoint times. -/
lemma centre_apart {j k : ℕ} (h : j < k) (W W' : ℝ) (i x : ℤ) :
    (centre (2^k) W' i x).1+2^k ≤ (centre (2^j) W i x).1 := by
  have h1 := (centre_time (W := W') (r := 2^k) (by positivity) i x).2
  have h2 := (centre_time (W := W) (r := 2^j) (by positivity) i x).1
  have h3 : (2:ℝ)*2^j ≤ 2^k := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ one_le_two h
  have h4 : (0:ℝ) < 2^j := by positivity
  linarith

/-- The failures of the tests at one pair are independent over the scales. -/
lemma failures_indep {μ : Measure AxisZ} [IsProbabilityMeasure μ] (hμ : Diameter.ClockLaw μ)
    {W : ℝ → ℝ} {ξ : ℝ} {G : ℝ → Centre → Set AxisZ} {J : Finset ℕ}
    (hG : ∀ j ∈ J, Tests μ (2^j) (W (2^j)) ξ (G (2^j))) (i x : ℤ) :
    iIndepSet (fun j : ↥J => (G (2^j.val) (centre (2^j.val) (W (2^j.val)) i x))ᶜ) μ := by
  let z (j : ↥J) := centre (2^j.val) (W (2^j.val)) i x
  let R (j : ↥J) := Common.box (z j).1 (z j).2 (2^j.val) (W (2^j.val))
  have hg (j : ↥J) := hG j.val j.2 (z j)
  let g (j : ↥J) : AxisZ → ℝ := (G (2^j.val) (z j))ᶜ.indicator 1
  have hi : iIndepFun g μ := by
    refine hμ.separate _ R (fun j => lt_add_of_pos_right _ (by positivity)) ?_ g
      (fun j => measurable_one.indicator (hg j).1.compl) ?_
    · intro j k hjk
      rcases lt_or_gt_of_ne (show j.val ≠ k.val from fun h => hjk (Subtype.ext h)) with h | h
      · exact .inr (.inl (centre_apart h (W (2^j.val)) (W (2^k.val)) i x))
      · exact .inl (centre_apart h (W (2^k.val)) (W (2^j.val)) i x)
    · intro j X Y hX hY hl
      have := (hg j).2.1 X Y hX hY hl
      have h : X ∈ G (2^j.val) (z j) ↔ Y ∈ G (2^j.val) (z j) := Iff.of_eq this
      by_cases hx' : X ∈ G (2^j.val) (z j)
      · simp [g,hx',h.mp hx']
      · simp [g,hx',mt h.mpr hx']
  have he (j : ↥J) : (G (2^j.val) (z j))ᶜ = g j ⁻¹' {1} := by
    ext X; by_cases h : X ∈ G (2^j.val) (z j) <;> simp [g,indicator,h]
  rw [iIndepSet_iff_meas_biInter fun j => (hg j).1.compl]
  intro s
  have := hi.measure_inter_preimage_eq_mul s (sets := fun _ => {1})
    (fun _ _ => measurableSet_singleton _)
  simpa only [he] using this

/-- Outside probability 2^q ξ^m fewer than m of the q tests at one pair fail. -/
theorem failures_rare {μ : Measure AxisZ} [IsProbabilityMeasure μ] (hμ : Diameter.ClockLaw μ)
    {W : ℝ → ℝ} {ξ : ℝ} {G : ℝ → Centre → Set AxisZ} {J : Finset ℕ}
    (hG : ∀ j ∈ J, Tests μ (2^j) (W (2^j)) ξ (G (2^j))) (i x : ℤ) (m : ℕ) :
    μ {X | ∃ T : Finset ↥J, m ≤ T.card ∧
      ∀ j ∈ T, X ∉ G (2^j.val) (centre (2^j.val) (W (2^j.val)) i x)} ≤
      2^J.card * ENNReal.ofReal ξ^m := by
  have h := many_failures (failures_indep hμ hG i x) Finset.univ (ξ := ENNReal.ofReal ξ)
    (fun j _ => by
      have hj := hG j.val j.2 (centre (2^j.val) (W (2^j.val)) i x)
      rw [← ofReal_measureReal,probReal_compl_eq_one_sub hj.1]
      exact ENNReal.ofReal_le_ofReal (by linarith [hj.2.2])) m
  rw [Finset.card_univ,Fintype.card_coe] at h
  refine (measure_mono ?_).trans h
  rintro X ⟨T,hT,hX⟩
  exact ⟨T,Finset.subset_univ _,hT,hX⟩

end TetrominoDeposition.Exchange.Moments
