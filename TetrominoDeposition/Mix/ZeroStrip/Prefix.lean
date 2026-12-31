/-
Le Chen. High prefixes are rare at the Brownian endpoint. The clocks and the noise up to the
first high prefix are independent of the later ones, and a fresh path from a fixed output to
its site would make the whole score high.
-/
module

public import TetrominoDeposition.Mix.ZeroStrip.Arrive

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroStrip

open Graphical ZeroRays ZeroScore ZeroTails

/-- Countably many events have disjoint parts with the same union, in the same σ-algebra. -/
lemma parts {Ω ι : Type*} [Countable ι] {m : MeasurableSpace Ω} {R : ι → Set Ω}
    (hR : ∀ i, MeasurableSet[m] (R i)) : ∃ D : ι → Set Ω, (∀ i, MeasurableSet[m] (D i)) ∧
      (∀ i, D i ⊆ R i) ∧ Pairwise (Disjoint on D) ∧ ⋃ i, R i ⊆ ⋃ i, D i := by
  classical
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat ι
  refine ⟨fun i => R i \ ⋃ j, ⋃ _ : f j < f i, R j,fun i =>
    (hR i).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hR j),
    fun i => sdiff_subset,fun i j hij => ?_,fun ω hω => ?_⟩
  · refine disjoint_left.mpr fun ω h₁ h₂ => ?_
    rcases lt_trichotomy (f i) (f j) with k | k | k
    · exact h₂.2 (mem_iUnion₂.mpr ⟨i,k,h₁.1⟩)
    · exact hij (hf k)
    · exact h₁.2 (mem_iUnion₂.mpr ⟨j,k,h₂.1⟩)
  · have ne : ∃ m, ∃ i, f i = m ∧ ω ∈ R i := by
      obtain ⟨i,hi⟩ := mem_iUnion.mp hω
      exact ⟨_,i,rfl,hi⟩
    obtain ⟨i,hi,hr⟩ := Nat.find_spec ne
    refine mem_iUnion.mpr ⟨i,hr,fun k => ?_⟩
    obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp k
    exact Nat.find_min ne (hi ▸ hj) ⟨j,rfl,hj'⟩

section Events

variable {Ω : Type*} {N : Ω → Counts} {W : Ω → Noise} {g : ℝ → ℝ} {b ν η : ℝ}

/-- Some path from the age s down to 0 is high: its reward plus η/4 |d₂| is above c plus η/8 |d₁|,
where d₁ is the displacement of its site from the line that ends in 0 at the age t. -/
def lofty (g : ℝ → ℝ) (b ν η : ℝ) (N : Ω → Counts) (W : Ω → Noise) (t : Time) (c : ℝ) (s : Time) :
    Set Ω :=
  ⋃ z : ℤ, ⋃ x : ℤ, reach N W 0 s z x
    (level g b 0 s z x (c + η / 8 * |dis ν s t 0 z| - η / 4 * |dis ν 0 s z x|))

lemma lofty_past {t s s' : Time} (h : s ≤ s') (c : ℝ) :
    MeasurableSet[Past N W s'] (lofty g b ν η N W t c s) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => reach_past bot_le h _ _ _

lemma mem_lofty {ω : Ω} (hω : Fine (N ω) (W ω)) {t s : Time} {c : ℝ} :
    ω ∈ lofty g b ν η N W t c s ↔ ∃ z x q, Hop (N ω) (W ω) 0 s z x q ∧
      c + η / 8 * |dis ν s t 0 z| < rew g b 0 s z x q + η / 4 * |dis ν 0 s z x| := by
  simp only [lofty, mem_iUnion, mem_reach hω (show (0 : Time) ≤ s from bot_le)]
  refine exists_congr fun z => exists_congr fun x => exists_congr fun q => ?_
  constructor
  · rintro ⟨h₁,h₂⟩; exact ⟨h₂,by linarith⟩
  · rintro ⟨h₁,h₂⟩; exact ⟨by linarith,h₁⟩

end Events

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {g : ℝ → ℝ} {b ν η B : ℝ}

/-- **Restart after an event of the past.** On A some event R i of the past holds, and then the
event G i of the future, of probability at least 1/4, forces X. -/
theorem past_restart {ι : Type*} [Countable ι] (h : StickyNoise P N W) (s : Time) {A X : Set Ω}
    {R G : ι → Set Ω} (hA : MeasurableSet[Past N W s] A)
    (hR : ∀ i, MeasurableSet[Past N W s] (R i)) (hG : ∀ i, MeasurableSet[Future N W s] (G i))
    (low : ∀ i, ENNReal.ofReal (1 / 4) ≤ P (G i)) (cover : ∀ᵐ ω ∂P, ω ∈ A → ∃ i, ω ∈ R i)
    (force : ∀ᵐ ω ∂P, ω ∈ A → ∀ i, ω ∈ R i → ω ∈ G i → ω ∈ X) : P A ≤ 4 * P (A ∩ X) := by
  obtain ⟨D,mD,sub,dis,un⟩ := parts hR
  have four : 4 * ENNReal.ofReal (1 / 4) = 1 := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  calc P A ≤ P (⋃ i, A ∩ D i) := measure_mono_ae (by
        filter_upwards [cover] with ω c hω
        obtain ⟨i,hi⟩ := mem_iUnion.mp (un (mem_iUnion.mpr (c hω)))
        exact mem_iUnion.mpr ⟨i,hω,hi⟩)
    _ ≤ ∑' i, P (A ∩ D i) := measure_iUnion_le _
    _ ≤ ∑' i, 4 * P (G i ∩ (A ∩ D i)) := by
      refine tsum_le_tsum fun i => ?_
      rw [future_past h s (hG i) (hA.inter (mD i)), ← mul_assoc]
      calc P (A ∩ D i) = 4 * ENNReal.ofReal (1 / 4) * P (A ∩ D i) := by rw [four, one_mul]
        _ ≤ _ := by gcongr; exact low i
    _ = 4 * P (⋃ i, G i ∩ (A ∩ D i)) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion
        (fun i j hij => (dis hij).mono (inter_subset_right.trans inter_subset_right)
          (inter_subset_right.trans inter_subset_right))
        fun i => (future_le h s _ (hG i)).inter (past_le h s _ (hA.inter (mD i)))]
    _ ≤ _ := by
      refine mul_le_mul_right (measure_mono_ae ?_) _
      filter_upwards [force] with ω f hω
      obtain ⟨i,h₁,h₂,h₃⟩ := mem_iUnion.mp hω
      exact ⟨h₂,f h₂ i (sub i h₃) h₁⟩

/-- **High prefixes are rare on a grid.** The constants do not depend on the grid. -/
theorem lofty_grid (F : Facts g P N W b ν η B) : ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
    ∀ t : Time, T₀ ≤ t → ∀ τ : ℕ → Time, Monotone τ → ∀ j, τ j ≤ t →
      P (⋃ i ∈ Finset.range (j+1), lofty g b ν η N W t (C * scale g P N W b (2 * t)) (τ i)) ≤
        ENNReal.ofReal (1 / 8) := by
  obtain ⟨K,T₁,hK,hT₁,come⟩ := arrive F
  obtain ⟨A,M,T₂,hA,hM,hT₂,up⟩ := upper_tail F
  have hη := F.pos
  have hη1 := F.small
  set S := (boxSum (η / 4)).toReal
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have hS : boxSum (η / 4) = ENNReal.ofReal S :=
    (ENNReal.ofReal_toReal (boxSum_lt (by linarith)).ne).symm
  have hM0 : 0 < M := by linarith
  set C := M * (A + (2 * K + 1) + 1 + 32 * S) with hC
  refine ⟨C,max T₁ T₂,by positivity,hT₁.trans (le_max_left _ _),fun t ht τ hτ j hj => ?_⟩
  have g₁ : T₁ ≤ t := (le_max_left _ _).trans ht
  have t1 : (1 : ℝ) ≤ t := hT₁.trans g₁
  have g₂ : T₂ ≤ 2 * t := ((le_max_right _ _).trans ht).trans (by linarith)
  obtain ⟨k,k₁,k₂,come⟩ := come t g₁
  have hD := F.scale_pos (show (1 : ℝ) ≤ 2 * t by linarith)
  set D := scale g P N W b (2 * t) with hDd
  have hD0 : 0 < D := by linarith
  set L := M * D with hL
  have hDL : D ≤ L := le_mul_of_one_le_left hD0.le (by linarith)
  have hL0 : 0 < L := by linarith
  have hT' : ((t + k : Time) : ℝ) ≤ 2 * t := by push_cast; linarith
  let U (l : ℤ) : ℝ := C * D - (2 * K * D + 1) + η / 8 * (|(l : ℝ)| * L - L)
  let X : Set Ω := ⋃ l : ℤ, over g b ν η N W (t + k) (0 + 0 + l * L) L (U l)
  have pX : P X ≤ ENNReal.ofReal (1 / 32) := by
    calc P X ≤ ∑' l : ℤ, P (over g b ν η N W (t + k) (0 + 0 + l * L) L (U l)) :=
          measure_iUnion_le _
      _ ≤ ∑' l : ℤ, ENNReal.ofReal (Real.exp (-(32 * S))) *
          ENNReal.ofReal (Real.exp (-(η / 4 / 2 * |(l : ℝ)|))) := by
        refine tsum_le_tsum fun l => (up (2 * t) g₂ (t + k) hT' _ _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        change A - U l / L ≤ _
        have e : U l / L = C * D / L - (2 * K * D + 1) / L + η / 8 * (|(l : ℝ)| - 1) := by
          simp only [U]; field_simp
        have e₁ : C * D / L = A + (2 * K + 1) + 1 + 32 * S := by rw [hC, hL]; field_simp
        have e₂ : (2 * K * D + 1) / L ≤ 2 * K + 1 := by
          rw [div_le_iff₀ hL0]
          calc _ ≤ (2 * K + 1) * D := by linarith
            _ ≤ _ := by gcongr
        rw [e, e₁]; linarith
      _ = ENNReal.ofReal (Real.exp (-(32 * S)) * S) := by
        rw [ENNReal.tsum_mul_left]
        change _ * boxSum (η / 4) = _
        rw [hS, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
        linarith [Real.add_one_le_exp (32 * S)]
  let E (i : ℕ) : Set Ω := lofty g b ν η N W t (C * D) (τ i)
  let A' (i : ℕ) : Set Ω := E i \ ⋃ l, ⋃ _ : l < i, E l
  have mA (i : ℕ) : MeasurableSet[Past N W (τ i)] (A' i) :=
    (lofty_past le_rfl _).diff (MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun hl =>
      lofty_past (hτ hl.le) _)
  have dA : Pairwise (Disjoint on A') := by
    intro i l h
    refine disjoint_left.mpr fun ω h₁ h₂ => ?_
    rcases lt_or_gt_of_ne h with q | q
    · exact h₂.2 (mem_iUnion₂.mpr ⟨i,q,h₁.1⟩)
    · exact h₁.2 (mem_iUnion₂.mpr ⟨l,q,h₂.1⟩)
  have uA : ⋃ i ∈ Finset.range (j+1), E i ⊆ ⋃ i ∈ Finset.range (j+1), A' i := by
    classical
    intro ω hω
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hω
    have ne : ∃ i, ω ∈ E i := ⟨i,h⟩
    refine mem_iUnion₂.mpr ⟨Nat.find ne,Finset.mem_range.mpr
      ((Nat.find_min' ne h).trans_lt (Finset.mem_range.mp hi)),Nat.find_spec ne,fun k => ?_⟩
    obtain ⟨l,hl,hl'⟩ := mem_iUnion₂.mp k
    exact Nat.find_min ne hl hl'
  have one (i : ℕ) (hi : i ∈ Finset.range (j+1)) : P (A' i) ≤ 4 * P (A' i ∩ X) := by
    have hit : τ i ≤ t := (hτ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans hj
    have hik : τ i ≤ t + k := hit.trans le_self_add
    let o (z : ℤ) : ℤ := ⌊(z : ℝ) - ν * ((t : ℝ) - τ i)⌋
    have ho (z : ℤ) : |dis ν (τ i) t (o z) z| ≤ 1 := by
      have h₁ := Int.floor_le ((z : ℝ) - ν * ((t : ℝ) - τ i))
      have h₂ := Int.lt_floor_add_one ((z : ℝ) - ν * ((t : ℝ) - τ i))
      simp only [dis, o]
      rw [abs_le]; constructor <;> linarith
    refine past_restart F.sticky (τ i)
      (R := fun z => ⋃ x : ℤ, reach N W 0 (τ i) z x (level g b 0 (τ i) z x
        (C * D + η / 8 * |dis ν (τ i) t 0 z| - η / 4 * |dis ν 0 (τ i) z x|)))
      (G := fun z => reach N W (τ i) (t + k) (o z) z (level g b (τ i) (t + k) (o z) z (-(K * D))))
      (mA i) (fun z => MeasurableSet.iUnion fun x => reach_past bot_le le_rfl _ _ _)
      (fun z => reach_future _ _ _ _ _) (fun z => come (τ i) t hit le_rfl (o z) z (ho z))
      (.of_forall fun ω hω => mem_iUnion.mp hω.1) ?_
    filter_upwards [F.fine] with ω hω _ z hz hG
    obtain ⟨x,hx⟩ := mem_iUnion.mp hz
    obtain ⟨q₂,h₂,hx⟩ := (mem_reach hω (show (0 : Time) ≤ τ i from bot_le)).mp hx
    obtain ⟨q₁,h₁,hz⟩ := (mem_reach hω hik).mp hG
    obtain ⟨l,hl,far⟩ := box_index hL0 0 0 (o z)
    have far := far 0 ⟨le_rfl,by linarith⟩
    rw [sub_zero, sub_zero] at far
    refine mem_iUnion.mpr ⟨l,o z,hl,0,bot_le,x,q₁ + q₂,hz.join hx bot_le hik,?_⟩
    have near : |(o z : ℝ)| - 1 ≤ |dis ν (τ i) t 0 z| := by
      have e : (o z : ℝ) = dis ν (τ i) t 0 z - dis ν (τ i) t (o z) z := by
        simp only [dis]; push_cast; ring
      have := abs_sub (dis ν (τ i) t 0 z) (dis ν (τ i) t (o z) z)
      rw [← e] at this
      linarith [ho z]
    have side : |dis ν (τ i) (t + k) (o z) z| ≤ 1 + K * D := by
      have e : dis ν (τ i) (t + k) (o z) z = dis ν (τ i) t (o z) z - ν * k := by
        simp only [dis]; push_cast; ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      rw [abs_mul, abs_of_nonneg k0]
      linarith [ho z]
    have tri : |dis ν 0 (τ i) z x| - |dis ν (τ i) (t + k) (o z) z| ≤ |dis ν 0 (t + k) (o z) x| := by
      have e : dis ν 0 (τ i) z x = dis ν 0 (t + k) (o z) x - dis ν (τ i) (t + k) (o z) z := by
        rw [dis_add ν 0 (τ i) (t + k) (o z) z x]; ring
      have := abs_sub (dis ν 0 (t + k) (o z) x) (dis ν (τ i) (t + k) (o z) z)
      rw [← e] at this
      linarith
    rw [rew_add g b 0 (τ i) (t + k) (o z) z x]
    have m₁ := mul_le_mul_of_nonneg_left far (by linarith : 0 ≤ η / 8)
    have m₂ := mul_le_mul_of_nonneg_left near (by linarith : 0 ≤ η / 8)
    have m₃ := mul_le_mul_of_nonneg_left tri (by linarith : 0 ≤ η / 2)
    have m₄ := mul_le_mul_of_nonneg_left side (by linarith : 0 ≤ η / 2)
    have m₅ : 0 ≤ η * |dis ν 0 (τ i) z x| := by positivity
    have m₆ : η * (K * D) ≤ K * D := mul_le_of_le_one_left (by positivity) hη1
    simp only [U]
    nlinarith
  calc _ ≤ P (⋃ i ∈ Finset.range (j+1), A' i) := measure_mono uA
    _ ≤ ∑ i ∈ Finset.range (j+1), P (A' i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.range (j+1), 4 * P (A' i ∩ X) := Finset.sum_le_sum one
    _ = 4 * P.restrict X (⋃ i ∈ Finset.range (j+1), A' i) := by
      have hM (i : ℕ) : MeasurableSet (A' i) := past_le F.sticky _ _ (mA i)
      rw [← Finset.mul_sum, measure_biUnion_finset (fun i _ l _ h => dA h) fun i _ => hM i]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (Measure.restrict_apply (hM i)).symm
    _ ≤ 4 * P X := by
      refine mul_le_mul_right ((measure_mono (subset_univ _)).trans ?_) _
      rw [Measure.restrict_apply_univ]
    _ ≤ 4 * ENNReal.ofReal (1 / 32) := by gcongr
    _ = _ := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num

end TetrominoDeposition.Mix.ZeroStrip
