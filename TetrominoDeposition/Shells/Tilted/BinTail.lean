/-
Le Chen. The sum of the errors over all lists of bins, with its own tail. Book, Chapter
16 (E:tt-bin-sum).
-/
module

public import TetrominoDeposition.Shells.Diameter.BinWeight
public import TetrominoDeposition.Shells.Diameter.BinChernoff

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Shells.Tilted

open Diameter (binWeight bin_weight)

universe u

lemma list_chernoff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ C K y : ℝ} (hτ : 0 < τ) {m : ℕ} (d : Fin m → ℤ)
    {X : Fin m → Ω → ℝ} (hi : iIndepFun X μ)
    (hm : ∀ j, Integrable (fun ω => Real.exp (τ*X j ω)) μ ∧
      (∫ ω, Real.exp (τ*X j ω) ∂μ) ≤ C) :
    μ.real {ω | K*m + (1/8)*∑ j, |(d j:ℝ)| + y/τ < ∑ j, X j ω} ≤
      Real.exp (-y) * ∏ j, binWeight τ C K (d j) := by
  have ha (j : Fin m) : AEMeasurable (X j) μ := by
    have hb := (hm j).1.aemeasurable.log.div_const τ
    simpa only [Real.log_exp,mul_div_cancel_left₀ _ hτ.ne'] using hb
  have he := hi.mgf_sum₀ (t := τ) ha Finset.univ
  have hp : 0 < mgf (∑ j, X j) μ τ := by
    rw [he]
    exact Finset.prod_pos fun j _ => mgf_pos (hm j).1
  let L := K*m + (1/8)*∑ j, |(d j:ℝ)| + y/τ
  have hs : -τ*L = -y + ∑ j, -τ*(K+|(d j:ℝ)|/8) := by
    unfold L
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,← Finset.sum_div]
    field_simp
    ring
  refine (measureReal_mono ?_).trans
    ((measure_ge_le_exp_mul_mgf L hτ.le (mgf_pos_iff.mp hp)).trans ?_)
  · intro ω hω
    rw [mem_ofPred_eq,Finset.sum_apply]
    exact le_of_lt hω
  rw [he,hs,Real.exp_add,Real.exp_sum,mul_assoc,← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ ?_ ?_) (Real.exp_pos _).le
  · exact fun _ _ => mul_nonneg (Real.exp_pos _).le mgf_nonneg
  · exact fun j _ => mul_le_mul_of_nonneg_left (hm j).2 (Real.exp_pos _).le

lemma union_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Countable ι] (E : ι → Set Ω) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ s : Finset ι, ∑ j ∈ s, μ.real (E j) ≤ c) : μ.real (⋃ j, E j) ≤ c := by
  have h : (∑' j, μ (E j)) ≤ ENNReal.ofReal c := by
    refine CompleteLattice.summable.tsum_le_of_sum_le fun s => ?_
    have hh := ENNReal.ofReal_le_ofReal (hs s)
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)] at hh
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hh
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_iUnion_le E).trans h)).trans_eq (ENNReal.toReal_ofReal hc)

/-- All lists which start in a finite set I of bins. -/
lemma list_tail {τ C : ℝ} (hτ : 0 < τ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] (m : ℕ) (I : Finset ℤ) (y : ℝ) (Z : ℕ → ℤ → Ω → ℝ),
      (∀ j < m, ∀ b : ℤ, Integrable (fun ω => Real.exp (τ*Z j b ω)) μ ∧
        (∫ ω, Real.exp (τ*Z j b ω) ∂μ) ≤ C) →
      (∀ b : ℕ → ℤ, iIndepFun (fun j : Fin m => Z j (b j)) μ) →
      μ.real {ω | ∃ b : ℕ → ℤ, b 0 ∈ I ∧
        K*m + (1/8)*∑ j ∈ Finset.range m, |(b (j+1):ℝ)-b j| + y/τ <
        ∑ j ∈ Finset.range m, Z j (b j) ω} ≤ I.card * Real.exp (-(m+y)) := by
  obtain ⟨K,hK,hw⟩ := bin_weight hτ hC
  refine ⟨K,hK,?_⟩
  intro Ω _ μ _ m I y Z hm hi
  let p (i : ℤ) (d : Fin m → ℤ) (n : ℕ) :=
    i + ∑ j ∈ Finset.range n, if h : j < m then d ⟨j,h⟩ else 0
  let E (i : ℤ) (d : Fin m → ℤ) := {ω | K*m + (1/8)*∑ j, |(d j:ℝ)| + y/τ <
    ∑ j : Fin m, Z j (p i d j) ω}
  have hb (i : ℤ) (d : Fin m → ℤ) :
      μ.real (E i d) ≤ Real.exp (-y) * ∏ j, binWeight τ C K (d j) :=
    list_chernoff hτ d (hi (p i d)) (fun j => hm j j.isLt _)
  have hone (i : ℤ) : μ.real (⋃ d, E i d) ≤ Real.exp (-(m+y)) := by
    refine union_sum (E i) (Real.exp_pos _).le fun s => ?_
    refine (Finset.sum_le_sum (fun d _ => hb i d)).trans ?_
    rw [← Finset.mul_sum,neg_add_rev,Real.exp_add]
    exact mul_le_mul_of_nonneg_left (hw m s) (Real.exp_pos _).le
  have hall : μ.real (⋃ i ∈ I, ⋃ d, E i d) ≤ I.card * Real.exp (-(m+y)) := by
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
