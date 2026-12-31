/-
Le Chen. Two lists of tests about the same site, as one list.
-/
module

public import TetrominoDeposition.Cell.RedrawTarget
public import TetrominoDeposition.Cell.LocalTests

@[expose] public section

open Set MeasureTheory

namespace TetrominoDeposition.Cell.Slab

open Graphical SpatialTest

lemma entry_weaken {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : Ω → Counts} {M : Ω → Bits}
    {t : Time} {i : ℤ} {om c₀ c₀' K K' c c' h : ℝ} {l : ℕ} {F : Set ClockField}
    (hh : 0 ≤ h) (hc₀ : c₀' ≤ c₀) (hK0 : 0 ≤ K) (hK : K ≤ K') (hc : c' ≤ c)
    (H : c₀ * h ≤ (2:ℝ)^l ∧ MeasurableSet (univ : Set ClockField) ∧
      IsLocal (box t (K * (2:ℝ)^l).toNNReal i (K * (2:ℝ)^l)) F ∧
      μ {w | fieldOf (N w) (M w) ∈ F} ≤
        ENNReal.ofReal (K * Real.exp (-(c * (2:ℝ)^((l:ℝ) * (1-om)))))) :
    c₀' * h ≤ (2:ℝ)^l ∧ MeasurableSet (univ : Set ClockField) ∧
      IsLocal (box t (K' * (2:ℝ)^l).toNNReal i (K' * (2:ℝ)^l)) F ∧
      μ {w | fieldOf (N w) (M w) ∈ F} ≤
        ENNReal.ofReal (K' * Real.exp (-(c' * (2:ℝ)^((l:ℝ) * (1-om))))) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := H
  have hK' : 0 ≤ K' := hK0.trans hK
  have g : K * (2:ℝ)^l ≤ K' * 2^l := by gcongr
  refine ⟨(mul_le_mul_of_nonneg_right hc₀ hh).trans h₁,h₂,
    h₃.mono (box_mono (Real.toNNReal_le_toNNReal g) (by simpa using g)),
    h₄.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  gcongr

theorem two_lists {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : Ω → Counts} {M : Ω → Bits}
    {s : Time} {i : ℤ} {om c₁ c₂ K₁ K₂ d₁ d₂ h : ℝ} (hh : 0 ≤ h) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    {l₁ l₂ : ℕ → ℕ} {u₁ u₂ : ℕ → Time} {z₁ z₂ : ℕ → ℤ} {F₁ F₂ : ℕ → Set ClockField}
    (H₁ : Redraw.TestList μ N M s i om c₁ K₁ d₁ h l₁ u₁ z₁ (fun _ => univ) F₁)
    (H₂ : Redraw.TestList μ N M s i om c₂ K₂ d₂ h l₂ u₂ z₂ (fun _ => univ) F₂) :
    ∃ (l : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField),
      Redraw.TestList μ N M s i om (min c₁ c₂) (K₁+K₂+1) (min d₁ d₂) h l u z (fun _ => univ) F ∧
      ∀ x, x ∉ Redraw.failed s (fun _ => univ) F →
        x ∉ Redraw.failed s (fun _ => univ) F₁ ∧ x ∉ Redraw.failed s (fun _ => univ) F₂ := by
  let l : ℕ → ℕ := fun k => if k % 2 = 0 then l₁ (k/2) else l₂ (k/2)
  let u : ℕ → Time := fun k => if k % 2 = 0 then u₁ (k/2) else u₂ (k/2)
  let z : ℕ → ℤ := fun k => if k % 2 = 0 then z₁ (k/2) else z₂ (k/2)
  let F : ℕ → Set ClockField := fun k => if k % 2 = 0 then F₁ (k/2) else F₂ (k/2)
  refine ⟨l,u,z,F,⟨fun k => ?_,fun x j => ?_⟩,fun x hx => ⟨?_,?_⟩⟩
  · by_cases hk : k % 2 = 0
    · simp only [l, u, z, F, hk, ite_true]
      exact entry_weaken hh (min_le_left _ _) (by linarith) (by linarith) (min_le_left _ _)
        (H₁.1 (k/2))
    · simp only [l, u, z, F, hk, ite_false]
      exact entry_weaken hh (min_le_right _ _) (by linarith) (by linarith) (min_le_right _ _)
        (H₂.1 (k/2))
  · have sub : {k | l k = j ∧ x ∈ (fun _ : ℕ => (univ : Set ClockField)) k} ⊆
        (fun k => 2*k) '' {k | l₁ k = j ∧ x ∈ (fun _ : ℕ => (univ : Set ClockField)) k} ∪
        (fun k => 2*k+1) '' {k | l₂ k = j ∧ x ∈ (fun _ : ℕ => (univ : Set ClockField)) k} := by
      rintro k ⟨hk,-⟩
      by_cases h2 : k % 2 = 0
      · simp only [l, h2, ite_true] at hk
        exact .inl ⟨k/2,⟨hk,mem_univ _⟩,by dsimp only; omega⟩
      · simp only [l, h2, ite_false] at hk
        exact .inr ⟨k/2,⟨hk,mem_univ _⟩,by dsimp only; omega⟩
    refine (encard_le_encard sub).trans ((encard_union_le _ _).trans ((add_le_add
      ((encard_image_le _ _).trans (H₁.2 x j)) ((encard_image_le _ _).trans (H₂.2 x j))).trans ?_))
    have b2 : (2:ℝ) ≤ 1 + 2^j := by linarith [one_le_pow₀ (M₀ := ℝ) one_le_two (n := j)]
    let X := (1 + (2:ℝ)^j)^(K₁+K₂+1)
    have p₁ : (1 + (2:ℝ)^j)^K₁ ≤ X := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have p₂ : (1 + (2:ℝ)^j)^K₂ ≤ X := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have p₃ : 2 ≤ X := by
      calc (2:ℝ) ≤ (1 + (2:ℝ)^j)^(1:ℝ) := by rw [Real.rpow_one]; exact b2
        _ ≤ X := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have q₁ := (Nat.ceil_lt_add_one (show 0 ≤ K₁ * (1 + (2:ℝ)^j)^K₁ by positivity)).le
    have q₂ := (Nat.ceil_lt_add_one (show 0 ≤ K₂ * (1 + (2:ℝ)^j)^K₂ by positivity)).le
    have r₁ : K₁ * (1 + (2:ℝ)^j)^K₁ ≤ K₁ * X := by gcongr
    have r₂ : K₂ * (1 + (2:ℝ)^j)^K₂ ≤ K₂ * X := by gcongr
    have fin : ⌈K₁ * (1 + (2:ℝ)^j)^K₁⌉₊ + ⌈K₂ * (1 + (2:ℝ)^j)^K₂⌉₊ ≤ ⌈(K₁+K₂+1) * X⌉₊ := by
      have : ((⌈K₁ * (1 + (2:ℝ)^j)^K₁⌉₊ + ⌈K₂ * (1 + (2:ℝ)^j)^K₂⌉₊ : ℕ) : ℝ) ≤
          (K₁+K₂+1) * X := by push_cast; linarith
      exact_mod_cast this.trans (Nat.le_ceil _)
    rw [← Nat.cast_add]
    exact Nat.cast_le.2 fin
  · rintro ⟨k,hk,hf⟩
    refine hx ⟨2*k,hk,?_⟩
    simp only [F, show 2*k % 2 = 0 by omega, show 2*k/2 = k by omega, ite_true]
    exact hf
  · rintro ⟨k,hk,hf⟩
    refine hx ⟨2*k+1,hk,?_⟩
    simp only [F, show ¬ (2*k+1) % 2 = 0 by omega, show (2*k+1)/2 = k by omega, ite_false]
    exact hf

end TetrominoDeposition.Cell.Slab
