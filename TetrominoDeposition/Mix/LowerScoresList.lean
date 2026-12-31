/-
Le Chen. Proof of `LowerScoresSupplyEvery`, first part: the choice of the
list in L:mix-n-f07. A law with most of its mass on a set has values of the set on both sides
of its mean, up to a small error (`group_low`, `group_high`), and two whole scores around a
target give a list of any length whose sum stays within their distance of the target
(`list_near`). This replaces the sampling and Chebyshev's inequality in the book. Book,
Chapter 19.
-/
module

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

/-- Two values around μ give a list of any length with the sum within their distance of N μ. -/
lemma list_near {u v : ℤ} {μ : ℝ} (hu : (u:ℝ) ≤ μ) (hv : μ ≤ v) {P : ℤ → Prop} (pu : P u)
    (pv : P v) (N : ℕ) : ∃ z : Fin N → ℤ, (∀ i, P (z i)) ∧
      (u:ℝ) - v ≤ ∑ i, (z i : ℝ) - N * μ ∧ ∑ i, (z i : ℝ) - N * μ ≤ v - u := by
  suffices ∃ z : Fin N → ℤ, (∀ i, P (z i)) ∧
      (u:ℝ) - μ ≤ ∑ i, (z i : ℝ) - N * μ ∧ ∑ i, (z i : ℝ) - N * μ ≤ v - μ by
    obtain ⟨z,h,h₁,h₂⟩ := this
    exact ⟨z,h,by linarith,by linarith⟩
  induction N with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,by simp [hu],by simp [hv]⟩
  | succ N ih =>
    obtain ⟨z,h,h₁,h₂⟩ := ih
    rcases le_total (∑ i, (z i : ℝ) - N * μ) 0 with s | s
    · refine ⟨Fin.snoc z v,fun i => ?_,?_,?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using pv
        · simpa using h i
      all_goals
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        push_cast
        linarith
    · refine ⟨Fin.snoc z u,fun i => ?_,?_,?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using pu
        · simpa using h i
      all_goals
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        push_cast
        linarith

/-- The same from a usable value below M + δ and one above M - δ: the sum is within N δ and the
distance of the two values of N M. -/
lemma list_mean {u v : ℤ} {M δ R : ℝ} (hδ : 0 ≤ δ) (hu : (u:ℝ) ≤ M + δ) (hv : M - δ ≤ v)
    (hR : |(u:ℝ) - v| ≤ R) {P : ℤ → Prop} (pu : P u) (pv : P v) (N : ℕ) :
    ∃ z : Fin N → ℤ, (∀ i, P (z i)) ∧ |∑ i, (z i : ℝ) - N * M| ≤ N * δ + R := by
  have n0 : (0:ℝ) ≤ N := N.cast_nonneg
  obtain ⟨r₁,r₂⟩ := abs_le.mp hR
  rcases le_total (u:ℝ) v with h | h
  · obtain ⟨z,p,h₁,h₂⟩ := list_near (le_max_left (u:ℝ) (M - δ)) (max_le h hv) pu pv N
    refine ⟨z,p,abs_le.mpr ?_⟩
    have a := mul_le_mul_of_nonneg_left (le_max_right (u:ℝ) (M - δ)) n0
    have b := mul_le_mul_of_nonneg_left (max_le hu (by linarith : M - δ ≤ M + δ)) n0
    constructor <;> linarith
  · refine ⟨fun _ => v,fun _ => pv,abs_le.mpr ?_⟩
    have a := mul_le_mul_of_nonneg_left hv n0
    have b := mul_le_mul_of_nonneg_left (h.trans hu) n0
    have r : 0 ≤ R := (abs_nonneg _).trans hR
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    constructor <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- A set with almost all of the mass has a point where G is at most its mean plus δ. -/
lemma point_low {G : Ω → ℝ} (hG : Integrable G ν) {E : Set Ω} (mE : MeasurableSet E) {r e δ : ℝ}
    (hr : ν.real Eᶜ ≤ r) (he : ∫ ω in Eᶜ, |G ω| ∂ν ≤ e) (hδ : 0 ≤ δ)
    (small : (|∫ ω, G ω ∂ν| + δ) * r + e < δ) : ∃ ω ∈ E, G ω ≤ ∫ ω, G ω ∂ν + δ := by
  by_contra! no
  set M := ∫ ω, G ω ∂ν with hM
  have s : ∫ ω in E, G ω ∂ν + ∫ ω in Eᶜ, G ω ∂ν = M := integral_add_compl mE hG
  have a : (M + δ) * ν.real E ≤ ∫ ω in E, G ω ∂ν :=
    setIntegral_ge_of_const_le_real mE (measure_ne_top _ _) (fun ω hω => (no ω hω).le)
      hG.integrableOn
  have b : -e ≤ ∫ ω in Eᶜ, G ω ∂ν := by
    have := abs_integral_le_integral_abs (μ := ν.restrict Eᶜ) (f := G)
    linarith [(abs_le.mp (this.trans he)).1]
  have p : ν.real E = 1 - ν.real Eᶜ := by rw [probReal_compl_eq_one_sub mE]; ring
  have q : (M + δ) * ν.real Eᶜ ≤ (|M| + δ) * r :=
    mul_le_mul (by linarith [le_abs_self M]) hr measureReal_nonneg (by positivity)
  rw [p] at a
  nlinarith

/-- And a point where G is at least its mean minus δ. -/
lemma point_high {G : Ω → ℝ} (hG : Integrable G ν) {E : Set Ω} (mE : MeasurableSet E) {r e δ : ℝ}
    (hr : ν.real Eᶜ ≤ r) (he : ∫ ω in Eᶜ, |G ω| ∂ν ≤ e) (hδ : 0 ≤ δ)
    (small : (|∫ ω, G ω ∂ν| + δ) * r + e < δ) : ∃ ω ∈ E, ∫ ω, G ω ∂ν - δ ≤ G ω := by
  obtain ⟨ω,h,h'⟩ := point_low hG.neg mE hr (by simpa using he) hδ
    (by simpa [integral_neg] using small)
  simp only [Pi.neg_apply, integral_neg] at h'
  exact ⟨ω,h,by linarith⟩

/-- The points of A whose whole score has mass at least τ in A. -/
def heavy (ν : Measure Ω) (G : Ω → ℝ) (A : Set Ω) (τ : ℝ) : Set Ω :=
  {ω | ω ∈ A ∧ τ ≤ ν.real (A ∩ {ω' | ⌊G ω'⌋ = ⌊G ω⌋})}

omit [IsProbabilityMeasure ν] in
lemma heavy_meas {G : Ω → ℝ} (hG : Measurable G) {A : Set Ω} (mA : MeasurableSet A) (τ : ℝ) :
    MeasurableSet (heavy ν G A τ) :=
  mA.inter ((Measurable.floor hG) (show MeasurableSet {z : ℤ | τ ≤ ν.real (A ∩ {ω' | ⌊G ω'⌋ = z})}
    from MeasurableSet.of_discrete))

/-- The light scores together have mass at most (2 L + 1) τ, when |G| ≤ L on A. -/
lemma light_mass {G : Ω → ℝ} {A : Set Ω} {L : ℕ} (hL : ∀ ω ∈ A, |G ω| ≤ L) {τ : ℝ} (hτ : 0 ≤ τ) :
    ν.real (A \ heavy ν G A τ) ≤ (2 * L + 1) * τ := by
  let I := (Finset.Icc (-(L:ℤ)) L).filter fun z => ν.real (A ∩ {ω | ⌊G ω⌋ = z}) < τ
  have sub : A \ heavy ν G A τ ⊆ ⋃ z ∈ I, A ∩ {ω | ⌊G ω⌋ = z} := by
    rintro ω ⟨hA,hω⟩
    have h := abs_le.mp (hL ω hA)
    refine mem_iUnion₂.mpr ⟨⌊G ω⌋,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,?_⟩,hA,rfl⟩
    · exact Int.le_floor.mpr (by push_cast; exact h.1)
    · exact Int.floor_le_iff.mpr (by push_cast; linarith)
    · exact not_le.mp fun k => hω ⟨hA,k⟩
  calc _ ≤ ν.real (⋃ z ∈ I, A ∩ {ω | ⌊G ω⌋ = z}) := measureReal_mono sub (measure_ne_top _ _)
    _ ≤ ∑ z ∈ I, ν.real (A ∩ {ω | ⌊G ω⌋ = z}) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _z ∈ I, τ := Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2.le
    _ = I.card * τ := by simp
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ hτ
      have c : I.card ≤ 2 * L + 1 := (Finset.card_filter_le _ _).trans (by
        rw [Int.card_Icc]; omega)
      exact_mod_cast c

/-- **Usable scores on both sides of the mean.** On A the score is at most L, off A it has little
mass and mean. Then some whole score of mass at least τ in A lies below the mean plus δ, and one
lies above the mean minus δ and one. -/
theorem heavy_scores {G : Ω → ℝ} (mG : Measurable G) (hG : Integrable G ν) {A : Set Ω}
    (mA : MeasurableSet A) {L : ℕ} (hL : ∀ ω ∈ A, |G ω| ≤ L) {τ ε δ : ℝ} (hτ : 0 ≤ τ)
    (hε : ∫ ω in Aᶜ, (1 + |G ω|) ∂ν ≤ ε) (hδ : 0 ≤ δ)
    (small : (|∫ ω, G ω ∂ν| + δ) * (ε + (2*L+1) * τ) + (ε + L * ((2*L+1) * τ)) < δ) :
    ∃ u v : ℤ, |(u:ℝ)| ≤ L ∧ |(v:ℝ)| ≤ L ∧ τ ≤ ν.real (A ∩ {ω | ⌊G ω⌋ = u}) ∧
      τ ≤ ν.real (A ∩ {ω | ⌊G ω⌋ = v}) ∧ (u:ℝ) ≤ ∫ ω, G ω ∂ν + δ ∧
      ∫ ω, G ω ∂ν - δ - 1 ≤ v := by
  let E := heavy ν G A τ
  have mE : MeasurableSet E := heavy_meas mG mA τ
  have EA : E ⊆ A := fun ω h => h.1
  have split : Eᶜ = Aᶜ ∪ (A \ E) := by
    ext ω
    have := @EA ω
    simp only [mem_compl_iff, mem_union, mem_sdiff]
    tauto
  have dis : Disjoint Aᶜ (A \ E) := disjoint_compl_left.mono_right sdiff_subset
  have light := light_mass (ν := ν) hL hτ
  have iA : IntegrableOn (fun ω => |G ω|) Aᶜ ν := hG.abs.integrableOn
  have off : ν.real Aᶜ + ∫ ω in Aᶜ, |G ω| ∂ν ≤ ε := by
    refine le_trans (le_of_eq ?_) hε
    rw [integral_add (integrable_const _) iA]
    simp
  have a0 : 0 ≤ ∫ ω in Aᶜ, |G ω| ∂ν := integral_nonneg fun _ => abs_nonneg _
  have m0 : 0 ≤ ν.real Aᶜ := measureReal_nonneg
  have hr : ν.real Eᶜ ≤ ε + (2*L+1) * τ := by
    rw [split]
    exact (measureReal_union_le _ _).trans (by linarith)
  have he : ∫ ω in Eᶜ, |G ω| ∂ν ≤ ε + L * ((2*L+1) * τ) := by
    rw [split, setIntegral_union dis (mA.diff mE) iA hG.abs.integrableOn]
    have : ∫ ω in A \ E, |G ω| ∂ν ≤ L * ν.real (A \ E) := by
      have h := setIntegral_mono_on (μ := ν) hG.abs.integrableOn
        (integrableOn_const (C := (L:ℝ)) (measure_ne_top _ _)) (mA.diff mE)
        fun ω hω => hL ω hω.1
      refine h.trans_eq ?_
      simp [mul_comm]
    have := mul_le_mul_of_nonneg_left light (Nat.cast_nonneg L : (0:ℝ) ≤ L)
    linarith
  have size (ω : Ω) (h : ω ∈ E) : |((⌊G ω⌋ : ℤ) : ℝ)| ≤ L := by
    have k := abs_le.mp (hL ω h.1)
    refine abs_le.mpr ⟨?_,(Int.floor_le _).trans k.2⟩
    exact_mod_cast Int.le_floor.mpr (show ((-(L:ℤ) : ℤ) : ℝ) ≤ G ω by push_cast; exact k.1)
  obtain ⟨p,hp,lp⟩ := point_low hG mE hr he hδ small
  obtain ⟨q,hq,lq⟩ := point_high hG mE hr he hδ small
  exact ⟨⌊G p⌋,⌊G q⌋,size p hp,size q hq,hp.2,hq.2,(Int.floor_le _).trans lp,
    by linarith [Int.lt_floor_add_one (G q)]⟩

end TetrominoDeposition.Mix
