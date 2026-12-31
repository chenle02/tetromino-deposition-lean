/-
Le Chen. A countable family of local tests, each with a size, as a list of tests at dyadic
radii. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.RedrawTarget
public import TetrominoDeposition.Cell.LocalTests

@[expose] public section

open Set MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical SpatialTest

universe u

namespace Slab

/-- The dyadic number above a size. -/
lemma dyadic {Y : ℝ} (hY : 1 ≤ Y) : ∃ l : ℕ, Y ≤ 2^l ∧ (2:ℝ)^l ≤ 2 * Y := by
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near hY (one_lt_two : (1:ℝ) < 2)
  exact ⟨n+1,h₂.le,by rw [pow_succ]; linarith⟩

theorem list_of_tests {ι : Type} [Countable ι] {om c₀ K c h : ℝ} (h0 : 0 < om) (h1 : om < 1)
    (hK : 1 ≤ K) (hc : 0 < c) {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → Counts} {M : Ω → Bits} {s : Time} (i : ℤ) (Y : ι → ℝ) (t : ι → Time) (y : ι → ℤ)
    (F : ι → Set ClockField) (hY : ∀ e, 1 ≤ Y e) (hh : ∀ e, c₀ * h ≤ Y e) (ht : ∀ e, t e ≤ s)
    (hF : ∀ e, IsLocal (box (t e) (K * Y e).toNNReal (y e) (K * Y e)) (F e))
    (hP : ∀ e, μ {ω | fieldOf (N ω) (M ω) ∈ F e} ≤
      ENNReal.ofReal (K * Real.exp (-(c * (Y e)^(1-om)))))
    (hN : ∀ j : ℕ, {e | Y e ≤ 2^j ∧ (2:ℝ)^j ≤ 2 * Y e}.encard ≤
      ((⌈K * (1 + (2:ℝ)^j)^K⌉₊ : ℕ) : ℕ∞)) :
    ∃ (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F' : ℕ → Set ClockField),
      Redraw.TestList μ N M s i om c₀ (K+1) (c/2) h lev u z (fun _ => univ) F' ∧
      ∀ x, x ∉ Redraw.failed s (fun _ => univ) F' → ∀ e, x ∉ F e := by
  classical
  let _ : Encodable ι := Encodable.ofCountable ι
  choose l hl₁ hl₂ using fun e => dyadic (hY e)
  obtain ⟨L₀,hL₀⟩ := pow_unbounded_of_one_lt (c₀ * h) (one_lt_two : (1:ℝ) < 2)
  let lev : ℕ → ℕ := fun k => (Encodable.decode₂ ι k).elim (k + L₀) l
  let u : ℕ → Time := fun k => (Encodable.decode₂ ι k).elim 0 fun e => s - t e
  let z : ℕ → ℤ := fun k => (Encodable.decode₂ ι k).elim 0 fun e => y e - i
  let F' : ℕ → Set ClockField := fun k => (Encodable.decode₂ ι k).elim ∅ F
  refine ⟨lev,u,z,F',⟨fun k => ?_,fun x j => ?_⟩,fun x hx e he => ?_⟩
  · rcases hk : Encodable.decode₂ ι k with _ | e
    · simp only [lev, u, z, F', hk, Option.elim_none]
      refine ⟨hL₀.le.trans (pow_le_pow_right₀ one_le_two (by omega)),MeasurableSet.univ,
        isLocal_empty _,by simp⟩
    · simp only [lev, u, z, F', hk, Option.elim_some]
      have two : (0:ℝ) < 2^(l e) := by positivity
      refine ⟨(hh e).trans (hl₁ e),MeasurableSet.univ,?_,(hP e).trans (ENNReal.ofReal_le_ofReal ?_)⟩
      · rw [tsub_tsub_cancel_of_le (ht e), show i + (y e - i) = y e by ring]
        have g : K * Y e ≤ (K+1) * 2^(l e) :=
          mul_le_mul (by linarith) (hl₁ e) (by linarith [hY e]) (by linarith)
        exact (hF e).mono (box_mono (Real.toNNReal_le_toNNReal g) (by simpa using g))
      · refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
        have g₁ : ((2:ℝ)^(l e) / 2)^(1-om) ≤ (Y e)^(1-om) :=
          Real.rpow_le_rpow (by positivity) (by linarith [hl₂ e]) (by linarith)
        have g₂ : ((2:ℝ)^(l e) / 2)^(1-om) = (2:ℝ)^((l e:ℝ)*(1-om)) / (2:ℝ)^(1-om) := by
          rw [Real.div_rpow two.le zero_le_two, Real.rpow_mul zero_le_two, Real.rpow_natCast]
        have g₃ : (2:ℝ)^(1-om) ≤ 2 := by
          calc (2:ℝ)^(1-om) ≤ (2:ℝ)^(1:ℝ) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
            _ = 2 := Real.rpow_one 2
        have g₄ : (2:ℝ)^((l e:ℝ)*(1-om)) / 2 ≤ (Y e)^(1-om) := by
          refine le_trans ?_ (g₂ ▸ g₁)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) g₃
        have g₅ := mul_le_mul_of_nonneg_left g₄ hc.le
        linarith
  · have sub : {k | lev k = j ∧ x ∈ (fun _ : ℕ => (univ : Set ClockField)) k} ⊆
        Encodable.encode '' {e | Y e ≤ 2^j ∧ (2:ℝ)^j ≤ 2 * Y e} ∪ {j - L₀} := by
      rintro k ⟨hk,-⟩
      rcases g : Encodable.decode₂ ι k with _ | e
      · simp only [lev, g, Option.elim_none] at hk
        exact .inr (by simp only [mem_singleton_iff]; omega)
      · simp only [lev, g, Option.elim_some] at hk
        subst hk
        exact .inl ⟨e,⟨hl₁ e,hl₂ e⟩,Encodable.decode₂_eq_some.1 g⟩
    refine (encard_le_encard sub).trans ((encard_union_le _ _).trans ?_)
    rw [encard_singleton]
    refine (add_le_add_left ((encard_image_le _ _).trans (hN j)) 1).trans ?_
    have b1 : (1:ℝ) ≤ 1 + 2^j := by linarith [show (0:ℝ) < 2^j by positivity]
    have p1 : 1 ≤ (1 + (2:ℝ)^j)^K := Real.one_le_rpow b1 (by linarith)
    have p2 : (1 + (2:ℝ)^j)^K ≤ (1 + (2:ℝ)^j)^(K+1) :=
      Real.rpow_le_rpow_of_exponent_le b1 (by linarith)
    have fin : ⌈K * (1 + (2:ℝ)^j)^K⌉₊ + 1 ≤ ⌈(K+1) * (1 + (2:ℝ)^j)^(K+1)⌉₊ := by
      rw [← Nat.ceil_add_one (by positivity)]
      refine Nat.ceil_le_ceil ?_
      nlinarith
    exact_mod_cast fin
  · refine hx ⟨Encodable.encode e,mem_univ _,?_⟩
    simp only [F', Encodable.encodek₂, Option.elim_some]
    exact he

end Slab

end TetrominoDeposition.Cell
