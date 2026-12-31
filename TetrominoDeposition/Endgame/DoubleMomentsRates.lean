/-
Le Chen. A common threshold for the two laws and all the monomials. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.DoubleMomentsTails

@[expose] public section
noncomputable section

open MeasureTheory Filter Finset

namespace TetrominoDeposition.Endgame.Three

def Matched (P Q : Measure Point) (D : ℝ) (f : Point → ℝ) : Prop :=
  Integrable f P ∧ Integrable f Q ∧ |(∫ x, f x ∂P) - (∫ x, f x ∂Q)| ≤ D

def Small (P : Measure Point) (B : ℝ) : Prop :=
  ∀ i, Integrable (fun x : Point => x i) P ∧ |∫ x : Point, x i ∂P| ≤ B ∧
    Integrable (fun x : Point => x i ^ 2) P ∧ (∫ x : Point, x i ^ 2 ∂P) ≤ B

lemma small_eventually {P : ℕ → Measure Point} {ε : ℝ} (he : 0 < ε)
    (hp : Moments P ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, Small (P t) (B * (t : ℝ)^ε) := by
  obtain ⟨a, ha, h₁⟩ := hp 1 le_rfl
  obtain ⟨b, hb, h₂⟩ := hp 2 (by decide)
  refine ⟨a+b, by positivity, ?_⟩
  filter_upwards [h₁,h₂,eventually_ge_atTop 1] with t h₁ h₂ ht
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  intro i
  specialize h₁ i
  specialize h₂ i
  simp only [pow_one, Nat.cast_one, one_mul] at h₁
  simp only [sq_abs, Nat.cast_ofNat, show 2 * (ε / 2) = ε by ring] at h₂
  refine ⟨h₁.1.mono' (continuous_apply i).aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).le), ?_, h₂.1, ?_⟩
  · refine abs_integral_le_integral_abs.trans (h₁.2.trans ?_)
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le ht' (by linarith))
      (by positivity) (by positivity)
  · exact h₂.2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

lemma tail_eventually {P : ℕ → Measure Point} {ε e : ℝ} (hp : Moments P ε)
    (m : ℕ) (hm : e ≤ (m : ℝ) * ε) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℕ in atTop,
      Integrable (majorant ((t : ℝ)^(2*ε)) m) (P t) ∧
      (∫ x, majorant ((t : ℝ)^(2*ε)) m x ∂P t) ≤ A * (t : ℝ)^(4*ε-e) := by
  obtain ⟨a, ha, hh⟩ := hp (m+3) (by omega)
  refine ⟨3*a, by positivity, ?_⟩
  filter_upwards [hh,eventually_ge_atTop 1] with t h ht
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have ht0 : 0 < (t : ℝ) := by linarith
  have hi (i) (_ : i ∈ (univ : Finset (Fin 3))) := (h i).1
  unfold majorant
  refine ⟨(integrable_finsetSum _ hi).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ hi]
  have hb := sum_le_sum (s := univ) fun i _ => (h i).2
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hb
  refine (div_le_div_of_nonneg_right hb (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast ht0.le, ← mul_assoc, mul_div_assoc, ← Real.rpow_sub ht0]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le ht'
  push_cast
  nlinarith [show 0 ≤ (m : ℝ) * ε by positivity]

lemma mesh_exists {L D : ℝ} (hl : 1 ≤ L) (hd : 0 < D) :
    ∃ g : Mesh, g.L = L ∧ g.h ≤ D := by
  have hl0 : 0 < L := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2*L/D)
  have hn0 : 0 < (n : ℝ) := lt_trans (by positivity) hn
  refine ⟨⟨L, 2*L/n, n, hl, by positivity, ?_⟩, rfl, ?_⟩
  · field_simp
  · exact (div_le_iff₀ hn0).mpr (by linarith [(div_lt_iff₀ hd).mp hn])

lemma matched_eventually {P Q : ℕ → Measure Point} [∀ t, IsProbabilityMeasure (P t)]
    [∀ t, IsProbabilityMeasure (Q t)] {ε e A : ℝ} (he : 0 < ε)
    (hp : Moments P ε) (hq : Moments Q ε) (ha : 0 < A)
    (ho : ∀ᶠ t : ℕ in atTop, ∀ z, |(∫ x, offer z x ∂P t) - (∫ x, offer z x ∂Q t)| ≤
      A * (t : ℝ)^(-e)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ s : List (Fin 3), s.length ≤ 3 →
      Matched (P t) (Q t) (C * (t : ℝ)^(4*ε-e)) (poly s) := by
  obtain ⟨m,hm⟩ := exists_nat_ge (e / ε)
  have hm' := (div_le_iff₀ he).mp hm
  obtain ⟨a,ha',hta⟩ := tail_eventually hp m hm' he
  obtain ⟨b,hb',htb⟩ := tail_eventually hq m hm' he
  obtain ⟨_,_,hpa⟩ := small_eventually he hp
  obtain ⟨_,_,hqb⟩ := small_eventually he hq
  refine ⟨500*A + 126*(a+b), by positivity, ?_⟩
  filter_upwards [hta,htb,hpa,hqb,ho,eventually_ge_atTop 1] with t h₁ h₂ h₃ h₄ h₅ ht
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have ht0 : 0 < (t : ℝ) := by linarith
  have hl := Real.one_le_rpow ht' (by positivity : 0 ≤ 2*ε)
  obtain ⟨g,hg,hd⟩ := mesh_exists hl (show 0 < A * (t : ℝ)^(-e) by positivity)
  rw [← hg] at h₁ h₂
  intro s hs
  refine ⟨poly_int g.large h₁.1 s hs, poly_int g.large h₂.1 s hs, ?_⟩
  have hh := g.moment_gap (fun i => (h₃ i).1) (fun i => (h₄ i).1)
    h₁.1 h₂.1 hd h₅ s hs
  refine hh.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add h₁.2 h₂.2) (by norm_num : (0:ℝ) ≤ 126))).trans_eq ?_)
  have hw : g.L^2 * (t : ℝ)^(-e) = (t : ℝ)^(4*ε-e) := by
    rw [hg, show 4*ε-e = (2*ε)*(↑(2:ℕ) : ℝ) + (-e) by push_cast; ring,
      Real.rpow_add ht0, Real.rpow_mul_natCast ht0.le]
  linear_combination 500 * A * hw

end TetrominoDeposition.Endgame.Three
