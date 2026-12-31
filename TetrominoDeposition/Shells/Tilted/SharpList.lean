/-
Le Chen. The sum over all lists of bins with the exact rate of one interval. Book,
Chapter 16 (E:tt-index-mgf).
-/
module

public import TetrominoDeposition.Shells.Tilted.BinTail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Shells.Tilted

universe u

/-- One bound for the sum of the weights exp(-x|d|), for every x ≥ 1. -/
lemma weight_sum : ∃ H : ℝ, 1 ≤ H ∧ ∀ x : ℝ, 1 ≤ x → ∀ s : Finset ℤ,
    ∑ d ∈ s, Real.exp (-(x*|(d:ℝ)|)) ≤ H := by
  let w (z : ℤ) := Real.exp (|(z:ℝ)| * (-1))
  have hw : Summable w := by
    have hh := Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-1:ℝ) < 0)
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa only [w,Int.cast_neg,abs_neg,Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hh
  refine ⟨max 1 (∑' z, w z),le_max_left _ _,fun x hx s => ?_⟩
  refine le_trans (Finset.sum_le_sum fun d _ => ?_)
    ((hw.sum_le_tsum s fun _ _ => (Real.exp_pos _).le).trans (le_max_right _ _))
  refine Real.exp_le_exp.mpr ?_
  nlinarith [abs_nonneg (d:ℝ)]

lemma prod_sum {g : ℤ → ℝ} (hg : ∀ z, 0 ≤ g z) (h : ∀ s : Finset ℤ, ∑ z ∈ s, g z ≤ 1) (m : ℕ)
    (s : Finset (Fin m → ℤ)) : (∑ d ∈ s, ∏ j, g (d j)) ≤ 1 := by
  let F := s.biUnion (fun d => Finset.univ.image d)
  have hs : s ⊆ Fintype.piFinset (fun _ : Fin m => F) := by
    intro d hd
    exact Fintype.mem_piFinset.mpr fun j =>
      Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_image_of_mem d (Finset.mem_univ j)⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => Finset.prod_nonneg fun _ _ => hg _)).trans ?_
  rw [← Finset.sum_pow']
  exact pow_le_one₀ (Finset.sum_nonneg fun z _ => hg z) (h F)

lemma sharp_chernoff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ G H θ y : ℝ} (hτ : 0 < τ) (hG : 0 < G) (hH : 0 < H) {m : ℕ} (d : Fin m → ℤ)
    {X : Fin m → Ω → ℝ} (hi : iIndepFun X μ)
    (hm : ∀ j, Integrable (fun ω => Real.exp (τ*X j ω)) μ ∧
      (∫ ω, Real.exp (τ*X j ω) ∂μ) ≤ G) :
    μ.real {ω | m*(Real.log (G*H)/τ) + θ*∑ j, |(d j:ℝ)| + y/τ < ∑ j, X j ω} ≤
      Real.exp (-y) * ∏ j, (Real.exp (-(τ*θ*|(d j:ℝ)|))/H) := by
  have ha (j : Fin m) : AEMeasurable (X j) μ := by
    have hb := (hm j).1.aemeasurable.log.div_const τ
    simpa only [Real.log_exp,mul_div_cancel_left₀ _ hτ.ne'] using hb
  have he := hi.mgf_sum₀ (t := τ) ha Finset.univ
  have hp : 0 < mgf (∑ j, X j) μ τ := by
    rw [he]
    exact Finset.prod_pos fun j _ => mgf_pos (hm j).1
  let L := m*(Real.log (G*H)/τ) + θ*∑ j, |(d j:ℝ)| + y/τ
  have hs : -τ*L = -y + ∑ j : Fin m, (-Real.log (G*H)-τ*θ*|(d j:ℝ)|) := by
    unfold L
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    field_simp
    ring
  refine (measureReal_mono ?_).trans
    ((measure_ge_le_exp_mul_mgf L hτ.le (mgf_pos_iff.mp hp)).trans ?_)
  · intro ω hω
    rw [mem_ofPred_eq,Finset.sum_apply]
    exact le_of_lt hω
  rw [he,hs,Real.exp_add,Real.exp_sum,mul_assoc,← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ ?_ fun j _ => ?_) (Real.exp_pos _).le
  · exact fun _ _ => mul_nonneg (Real.exp_pos _).le mgf_nonneg
  · refine (mul_le_mul_of_nonneg_left (hm j).2 (Real.exp_pos _).le).trans_eq ?_
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_neg,Real.exp_log (by positivity)]
    field_simp

/-- All lists which start in I. The rate of one interval is log(GH)/τ, where G bounds
its exponential moment and H the sum of the weights of the changes of bin. -/
lemma sharp_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ G H θ : ℝ} (hτ : 0 < τ) (hG : 0 < G) (hH : 0 < H)
    (hw : ∀ s : Finset ℤ, ∑ d ∈ s, Real.exp (-(τ*θ*|(d:ℝ)|)) ≤ H)
    (m : ℕ) (I : Finset ℤ) (y : ℝ) (Z : ℕ → ℤ → Ω → ℝ)
    (hm : ∀ j < m, ∀ b : ℤ, Integrable (fun ω => Real.exp (τ*Z j b ω)) μ ∧
      (∫ ω, Real.exp (τ*Z j b ω) ∂μ) ≤ G)
    (hi : ∀ b : ℕ → ℤ, iIndepFun (fun j : Fin m => Z j (b j)) μ) :
    μ.real {ω | ∃ b : ℕ → ℤ, b 0 ∈ I ∧
      m*(Real.log (G*H)/τ) + θ*∑ j ∈ Finset.range m, |(b (j+1):ℝ)-b j| + y/τ <
        ∑ j ∈ Finset.range m, Z j (b j) ω} ≤ I.card * Real.exp (-y) := by
  let p (i : ℤ) (d : Fin m → ℤ) (n : ℕ) :=
    i + ∑ j ∈ Finset.range n, if h : j < m then d ⟨j,h⟩ else 0
  let E (i : ℤ) (d : Fin m → ℤ) := {ω | m*(Real.log (G*H)/τ) + θ*∑ j, |(d j:ℝ)| + y/τ <
    ∑ j : Fin m, Z j (p i d j) ω}
  have hb (i : ℤ) (d : Fin m → ℤ) :
      μ.real (E i d) ≤ Real.exp (-y) * ∏ j, (Real.exp (-(τ*θ*|(d j:ℝ)|))/H) :=
    sharp_chernoff hτ hG hH d (hi (p i d)) (fun j => hm j j.isLt _)
  have hone (i : ℤ) : μ.real (⋃ d, E i d) ≤ Real.exp (-y) := by
    refine union_sum (E i) (Real.exp_pos _).le fun s => ?_
    refine (Finset.sum_le_sum (fun d _ => hb i d)).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_of_le_one_right (Real.exp_pos _).le
      (prod_sum (g := fun z => Real.exp (-(τ*θ*|(z:ℝ)|))/H) (fun _ => by positivity)
        (fun s => ?_) m s)
    rw [← Finset.sum_div]
    exact div_le_one_of_le₀ (hw s) hH.le
  have hall : μ.real (⋃ i ∈ I, ⋃ d, E i d) ≤ I.card * Real.exp (-y) := by
    refine (measureReal_biUnion_finset_le I _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => hone i)).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hall
  rintro ω ⟨b,hb₀,h⟩
  let d (j : Fin m) := b (j.val+1) - b j
  have hp (j : Fin m) : p (b 0) d j = b j := by
    unfold p
    have hs := Finset.sum_congr (s₁ := Finset.range j.val) rfl
      (f := fun k => if h : k < m then d ⟨k,h⟩ else 0)
      (g := fun k => b (k+1)-b k) (fun k hk => dite_eq_left ((Finset.mem_range.mp hk).trans j.isLt))
    rw [hs,Finset.sum_range_sub,add_sub_cancel]
  refine mem_iUnion₂.mpr ⟨b 0,hb₀,mem_iUnion.mpr ⟨d,?_⟩⟩
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at h
  simpa only [E,mem_ofPred_eq,d,Int.cast_sub,hp] using h

end TetrominoDeposition.Shells.Tilted
