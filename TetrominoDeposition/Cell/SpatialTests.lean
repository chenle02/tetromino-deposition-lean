/- Le Chen. Tests for one spatial difference at dyadic radii, from the local cover. The cover is
`LocalCover` of LocalCoverTarget.lean. Book, Chapter 15. -/
module

public import TetrominoDeposition.Cell.LocalCoverTarget
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory

open scoped Topology

namespace TetrominoDeposition.Cell

open Graphical SpatialTest

universe u

namespace BondTest

/-! ### Local tests -/

variable {A A' : Tag → Set Time}

lemma isLocal_mono {F : Set ClockField} (h : IsLocal A F) (hA : ∀ p, A p ⊆ A' p) :
    IsLocal A' F := by
  classical
  obtain ⟨D, hD, he⟩ := h
  let g : (Observation → ℕ) → Observation → ℕ := fun f o =>
    if o.2.1 ≤ o.2.2 ∧ Ioc o.2.1 o.2.2 ⊆ A o.1 then f o else 0
  have hg : Measurable g := by
    refine Measurable.of_eval fun o => ?_
    by_cases ho : o.2.1 ≤ o.2.2 ∧ Ioc o.2.1 o.2.2 ⊆ A o.1
    · simpa only [g, ho, and_self, ite_true] using measurable_pi_apply o
    · simpa only [g, ho, ite_false] using measurable_const
  have hr : ∀ x, region A x = g (region A' x) := by
    intro x
    funext o
    obtain ⟨p, s, t⟩ := o
    by_cases ho : s ≤ t ∧ Ioc s t ⊆ A p
    · have ho' : s ≤ t ∧ Ioc s t ⊆ A' p := ⟨ho.1, ho.2.trans (hA p)⟩
      simp [region, g, ho, ho']
    · simp [region, g, ho]
  refine ⟨g ⁻¹' D, hg hD, ?_⟩
  rw [he]
  ext x
  change region A x ∈ D ↔ g (region A' x) ∈ D
  rw [hr]

lemma isLocal_iUnion {ι : Type*} [Countable ι] {F : ι → Set ClockField}
    (h : ∀ i, IsLocal A (F i)) : IsLocal A (⋃ i, F i) := by
  choose D hD he using h
  refine ⟨⋃ i, D i, MeasurableSet.iUnion hD, ?_⟩
  rw [preimage_iUnion]
  exact iUnion_congr he

lemma isLocal_empty : IsLocal A (∅ : Set ClockField) :=
  ⟨∅, MeasurableSet.empty, by rw [preimage_empty]⟩

end BondTest

open BondTest IncrementSupply

/-- E:fixed-spatial at m = 1 (Chapter 15): the failure for the bond at i is covered by tests at
dyadic radii R = 2^l ≥ 1 + x. The test at R reads the last R time units and the sites within
256R. The tests are sets of fields, chosen before the clock space. -/
def BondTests (α : unitInterval) : Prop :=
  ∀ om : ℝ, 0 < om → om < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (s : Time) (i : ℤ) (x : ℝ), 0 ≤ x → ∃ T : ℕ → Set ClockField,
      (∀ l : ℕ, (2:ℝ)^l < 1 + x → T l = ∅) ∧
      (∀ l : ℕ, IsLocal (box s ((2:Time)^l) i (256 * 2^l)) (T l)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
        (∀ᵐ ω ∂P, 1 + x <
            |rest (N ω) (marks (M ω)) s (i+1) - rest (N ω) (marks (M ω)) s i| →
          ∃ l, fieldOf (N ω) (M ω) ∈ T l) ∧
        ∀ l : ℕ, P.real {ω | fieldOf (N ω) (M ω) ∈ T l} ≤ C * Real.exp (-((2:ℝ)^l)^(1 - om))

namespace BondTest

/-- A power and a smaller stretched exponential are absorbed. -/
lemma absorb {δ β γ : ℝ} (hδ : 0 < δ) (hβ : 0 < β) (hγ : γ < β) (E : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ l : ℕ,
      ((2:ℝ)^l)^E * Real.exp (-δ * ((2:ℝ)^l)^β) ≤ D * Real.exp (-((2:ℝ)^l)^γ) := by
  have hr : Tendsto (fun l : ℕ => (2:ℝ)^l) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have h1 := (isLittleO_log_rpow_atTop hβ).def (show 0 < δ/(2*(|E|+1)) by positivity)
  have h2 : ∀ᶠ y : ℝ in atTop, y^γ ≤ δ/2 * y^β := by
    filter_upwards [(tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).eventually_lt_const
      (half_pos hδ), eventually_gt_atTop 0] with y h0 hy
    calc y^γ = y^(-(β-γ)) * y^β := by rw [← Real.rpow_add hy]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h0.le (Real.rpow_nonneg hy.le β)
  let f := fun l : ℕ =>
    ((2:ℝ)^l)^E * Real.exp (-δ * ((2:ℝ)^l)^β) * Real.exp (((2:ℝ)^l)^γ)
  have hf : ∀ l, 0 ≤ f l := fun l => by positivity
  have hev : ∀ᶠ l : ℕ in atTop, f l ≤ 1 := by
    filter_upwards [hr.eventually h1, hr.eventually h2] with l a b
    have hp : (0:ℝ) < 2^l := by positivity
    have hx : 0 ≤ ((2:ℝ)^l)^β := by positivity
    rw [Real.norm_of_nonneg hx, Real.norm_eq_abs] at a
    have a' : Real.log (2^l) * E ≤ δ/2 * ((2:ℝ)^l)^β := by
      calc Real.log (2^l) * E ≤ |Real.log (2^l)| * (|E|+1) :=
            (le_abs_self _).trans (by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
        _ ≤ δ/(2*(|E|+1)) * ((2:ℝ)^l)^β * (|E|+1) :=
            mul_le_mul_of_nonneg_right a (by positivity)
        _ = δ/2 * ((2:ℝ)^l)^β := by field_simp
    simp only [f]
    rw [Real.rpow_def_of_pos hp, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    linarith
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hev
  refine ⟨1 + ∑ l ∈ Finset.range J, f l,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun l _ => hf l), fun l => ?_⟩
  have hl : f l ≤ 1 + ∑ l ∈ Finset.range J, f l := by
    have hs := Finset.sum_nonneg (s := Finset.range J) fun l _ => hf l
    by_cases hl : l < J
    · linarith [Finset.single_le_sum (fun l _ => hf l) (Finset.mem_range.mpr hl)]
    · linarith [hJ l (not_lt.mp hl)]
  rw [Real.exp_neg (((2:ℝ)^l)^γ), ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact hl

lemma exists_level (y : ℝ) : ∃ l : ℕ, y ≤ 2^l :=
  (pow_unbounded_of_one_lt y one_lt_two).imp fun _ => le_of_lt

open scoped Classical in
/-- The least dyadic radius above a number, as an exponent. -/
def level (y : ℝ) : ℕ := Nat.find (exists_level y)

lemma level_spec {y : ℝ} (hy : 1 ≤ y) : y ≤ 2^(level y) ∧ (2:ℝ)^(level y) ≤ 2 * y := by
  classical
  refine ⟨Nat.find_spec (exists_level y), ?_⟩
  rcases Nat.eq_zero_or_pos (level y) with h | h
  · rw [h, pow_zero]; linarith
  · have hlt : (2:ℝ)^(level y - 1) < y :=
      not_le.mp (Nat.find_min (exists_level y) (Nat.sub_lt h one_pos))
    calc (2:ℝ)^(level y) = 2 * 2^(level y - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel h]
      _ ≤ 2 * y := by linarith

end BondTest

/-- The conversion at Chapter 15. -/
theorem bondTests_of_cover (α : unitInterval) (h : LocalCover.{u} α) : BondTests.{u} α := by
  obtain ⟨_, _, h⟩ := h
  intro om h0 h1
  obtain ⟨A, C, c, hA, hC, hc, H⟩ := h (om/2) (by linarith) (by linarith)
  -- radii: R is the least power of two above K S
  let K := max C 1
  have hK : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := by linarith
  -- at most q (l+1) scales have the radius 2^l
  obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 ≤ A^q := (pow_unbounded_of_one_lt 2 hA).imp fun _ => le_of_lt
  let β := 1 - om/2
  let δ := c * (1/(2*K))^β
  have hβ : 0 < β := by simp only [β]; linarith
  have hδ : 0 < δ := by positivity
  obtain ⟨D, hD, hab⟩ := absorb hδ hβ (show 1 - om < β by simp only [β]; linarith) (1 + C)
  refine ⟨(q+1) * (C * 2^C) * D, by positivity, ?_⟩
  intro s i x hx
  obtain ⟨F, hF, HF⟩ := H s i 1 le_rfl 1 x one_pos le_rfl hx
  let S := fun j : ℕ => (1 + x) * A^j
  have hSe : ∀ j, scaleAt (((1:ℕ):ℝ) + x) A j = S j := fun j => by
    simp only [scaleAt, S, Nat.cast_one]
  have hAj : ∀ j : ℕ, 1 ≤ A^j := fun j => one_le_pow₀ hA.le
  have hSx : ∀ j, 1 + x ≤ S j := fun j => le_mul_of_one_le_right (by linarith) (hAj j)
  have hSA : ∀ j, A^j ≤ S j := fun j => le_mul_of_one_le_left (by linarith [hAj j]) (by linarith)
  have hS1 : ∀ j, 1 ≤ S j := fun j => by linarith [hSx j]
  have hKS : ∀ j, S j ≤ K * S j := fun j => le_mul_of_one_le_left (by linarith [hS1 j]) hK
  have hCK : ∀ j, C * S j ≤ K * S j := fun j =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [hS1 j])
  let lev := fun j => level (K * S j)
  have hl1 : ∀ j, K * S j ≤ 2^(lev j) := fun j => (level_spec ((hS1 j).trans (hKS j))).1
  have hl2 : ∀ j, (2:ℝ)^(lev j) ≤ 2 * (K * S j) := fun j =>
    (level_spec ((hS1 j).trans (hKS j))).2
  let T := fun l : ℕ => ⋃ j : ℕ, if lev j = l then F j else ∅
  have hj : ∀ l j, lev j = l → j < (q+1) * (l+1) := by
    intro l j hj
    by_contra hc
    have h2 := (hSA j).trans ((hKS j).trans (hl1 j))
    rw [hj] at h2
    have h3 : (2:ℝ)^(l+1) ≤ A^j := by
      calc (2:ℝ)^(l+1) ≤ (A^q)^(l+1) := pow_le_pow_left₀ (by norm_num) hq _
        _ = A^(q*(l+1)) := (pow_mul _ _ _).symm
        _ ≤ A^j := pow_le_pow_right₀ hA.le (by nlinarith)
    have h4 : (2:ℝ)^l < 2^(l+1) := pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self l)
    linarith
  refine ⟨T, ?_, ?_, ?_⟩
  · intro l hl
    refine iUnion_eq_empty.mpr fun j => ?_
    split_ifs with hjl
    · exfalso
      have := hl1 j
      rw [hjl] at this
      linarith [hSx j, hKS j]
    · rfl
  · intro l
    refine isLocal_iUnion fun j => ?_
    split_ifs with hjl
    · have hloc := hF j
      rw [hSe] at hloc
      refine isLocal_mono hloc fun p v hv => ?_
      have h2 := hl1 j
      rw [hjl] at h2
      have hp : (0:ℝ) < 2^l := by positivity
      refine ⟨hv.1.trans (by linarith [hCK j]), ?_, hv.2.2⟩
      have hle : (C * S j).toNNReal ≤ (2:Time)^l := by
        rw [Real.toNNReal_le_iff_le_coe]
        push_cast
        linarith [hCK j]
      exact (tsub_le_tsub_left hle s).trans_lt hv.2.1
    · exact isLocal_empty
  · intro Ω _ P _ N M hm
    obtain ⟨hcov, hp⟩ := HF Ω P N M hm
    let E := fun j : ℕ => {ω | fieldOf (N ω) (M ω) ∈ F j}
    have hbound : ∀ j, P.real (E j) ≤
        C * (1 + S j)^C * Real.exp (-c * (S j * A^(-((j:ℝ) * (om/2))))) := fun j => by
      have := hp j
      rw [hSe] at this
      refine this.trans_eq ?_
      rw [Real.one_rpow]
      congr 2
      ring
    refine ⟨?_, fun l => ?_⟩
    · filter_upwards [hcov] with ω hω hbig
      obtain ⟨j, hj'⟩ := hω (by simpa only [Nat.cast_one, mul_one] using hbig)
      exact ⟨lev j, mem_iUnion.mpr ⟨j, by simpa using hj'⟩⟩
    · let B := C * (2 * 2^l)^C * Real.exp (-δ * ((2:ℝ)^l)^β)
      have hB0 : 0 ≤ B := by positivity
      have hB : ∀ j, lev j = l → P.real (E j) ≤ B := by
        intro j hjl
        refine (hbound j).trans ?_
        have h2 := (hKS j).trans (hl1 j)
        have h3 := hl2 j
        rw [hjl] at h2 h3
        have hs0 : 0 < S j := by linarith [hS1 j]
        have hone : (1:ℝ) ≤ 2^l := one_le_pow₀ one_le_two
        have e1 : (1 + S j)^C ≤ (2 * 2^l)^C :=
          Real.rpow_le_rpow (by linarith) (by linarith) hC.le
        have e2 : δ * ((2:ℝ)^l)^β ≤ c * (S j * A^(-((j:ℝ) * (om/2)))) := by
          have a1 : (S j)^(-(om/2)) ≤ A^(-((j:ℝ) * (om/2))) := by
            have : A^(-((j:ℝ) * (om/2))) = (A^j)^(-(om/2)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; ring
            rw [this]
            exact Real.rpow_le_rpow_of_nonpos (by linarith [hAj j]) (hSA j) (by linarith)
          have a2 : (S j)^β = S j * (S j)^(-(om/2)) := by
            simp only [β, sub_eq_add_neg]
            rw [Real.rpow_add hs0, Real.rpow_one]
          have a3 : (1/(2*K))^β * ((2:ℝ)^l)^β ≤ (S j)^β := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            refine Real.rpow_le_rpow (by positivity) ?_ hβ.le
            rw [one_div, inv_mul_le_iff₀ (by positivity)]
            linarith
          calc δ * ((2:ℝ)^l)^β = c * ((1/(2*K))^β * ((2:ℝ)^l)^β) := by simp only [δ]; ring
            _ ≤ c * (S j)^β := mul_le_mul_of_nonneg_left a3 hc.le
            _ ≤ _ := by
              rw [a2]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a1 hs0.le) hc.le
        refine mul_le_mul (mul_le_mul_of_nonneg_left e1 hC.le)
          (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by positivity)
      have hsub : {ω | fieldOf (N ω) (M ω) ∈ T l} ⊆
          ⋃ j ∈ Finset.range ((q+1)*(l+1)), if lev j = l then E j else ∅ := by
        intro ω hω
        obtain ⟨j, hω⟩ := mem_iUnion.mp hω
        by_cases hjl : lev j = l
        · refine mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (hj l j hjl))) ?_
          simpa [hjl, E] using hω
        · simp [hjl] at hω
      have hcount : ((l:ℝ) + 1) ≤ 2^l := by exact_mod_cast Nat.lt_two_pow_self
      calc P.real {ω | fieldOf (N ω) (M ω) ∈ T l} ≤ P.real (⋃ j ∈ Finset.range ((q+1)*(l+1)),
            if lev j = l then E j else ∅) := measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ j ∈ Finset.range ((q+1)*(l+1)), P.real (if lev j = l then E j else ∅) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _j ∈ Finset.range ((q+1)*(l+1)), B := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with hjl
            · exact hB j hjl
            · simpa using hB0
        _ = (q+1) * (l+1) * B := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ (q+1) * 2^l * B := by
            refine mul_le_mul_of_nonneg_right ?_ hB0
            exact mul_le_mul_of_nonneg_left hcount (by positivity)
        _ = (q+1) * (C * 2^C) * (((2:ℝ)^l)^(1+C) * Real.exp (-δ * ((2:ℝ)^l)^β)) := by
            simp only [B]
            rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_add (by positivity),
              Real.rpow_one]
            ring
        _ ≤ (q+1) * (C * 2^C) * (D * Real.exp (-((2:ℝ)^l)^(1-om))) :=
            mul_le_mul_of_nonneg_left (hab l) (by positivity)
        _ = _ := by ring

end TetrominoDeposition.Cell
