/-
Le Chen. Paired contacts from the end estimate and the late recursion. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PairedContactsAbsorb
public import TetrominoDeposition.Cell.IncrementSupplyClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply FlatIncrements Competition

universe u

/-- L:fixed-pair, conditional on the price estimate, the near-end
estimate and the late-time redraw recursion. -/
theorem pairedContacts : PairedContactsSupply.{u} := by
  intro α _ hp he hl
  obtain ⟨lp, C, hp0, _, price⟩ := hp
  obtain ⟨le', P₁, he0, _, hP₁, he⟩ := he
  obtain ⟨η, hη, hη1, late⟩ := hl
  let lam := min η (min lp le') / 2
  have hm : 0 < min η (min lp le') := by positivity
  have h0 : 0 < lam := half_pos hm
  have hmin : lam < min η (min lp le') := half_lt_self hm
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hmin
  obtain ⟨h₃, h₄⟩ := lt_min_iff.mp h₂
  let ω := lam / 10
  obtain ⟨P₀, _, recur⟩ := late ω (by positivity) (by unfold ω; linarith)
  let P := max P₁ P₀
  have hP : 1 ≤ P := hP₁.trans (le_max_left _ _)
  obtain ⟨E, early⟩ := he P (le_max_left _ _)
  have per_order : ∀ p : ℕ, ∃ K : ℝ,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
        ∀ t : Time, 1 ≤ (t:ℝ) → ∀ n : ℕ, 1 ≤ n → ∀ h : ℝ, 1 ≤ h →
          contactCount μ N M t n p h ≤
            ENNReal.ofReal (K * scale μ N M t n p * Real.exp (K * h ^ (1 - lam))) := by
    intro p
    obtain ⟨A, B, D, c, H, ha, hb, hd, hc, hh, step⟩ := recur P (le_max_right _ _) p
    obtain ⟨L, hL, cost⟩ := PairedBound.costs (E := E p) (C := C p) ha hb
      (show 1-η ≤ 1-lam by linarith) (show 1-lp ≤ 1-lam by linarith)
      (show 1-le' ≤ 1-lam by linarith)
    obtain ⟨K, _, absorb⟩ := PairedBound.absorb (A := A) (D := D) (by positivity)
      (by positivity) hc (show 0 < 1-lam by linarith)
      (show 1-lam < 1-ω by unfold ω; linarith) hL hh
    refine ⟨K, fun Ω _ μ _ N M h t ht n hn => ?_⟩
    have hT := IncrementSupply.scale_nonneg μ N M t n p
    refine absorb (contactCount μ N M t n p) _ _ hT ht
      (fun _ _ hxy => IncrementSupply.count_mono h t n p hxy) ?_ ?_
    · intro x hx
      have hx1 := ht.trans hx
      have hpow : x ≤ x^P := by
        simpa using Real.rpow_le_rpow_of_exponent_le hx1 hP
      have hcut : (t:ℝ) ≤ 3 * x^P := by linarith
      have hearly := early Ω μ N M h t ht n hn p x hx1
      rw [endContactCount, min_eq_left hcut] at hearly
      exact hearly.trans ((le_add_of_nonneg_right bot_le).trans (cost x hx1 _ hT))
    · intro x hx
      have hx1 := hh.trans hx
      have hbx : 1 ≤ B*x := one_le_mul_of_one_le_of_one_le hb hx1
      rw [PairedBound.split_time μ N M t n p hx1 P]
      refine (add_le_add (early Ω μ N M h t ht n hn p x hx1) (step Ω μ N M h t ht n hn x hx)).trans ?_
      rw [← add_assoc]
      exact add_le_add ((add_le_add le_rfl
        (mul_le_mul_right (price Ω μ N M h t ht n hn p _ hbx) _)).trans
          (cost x hx1 _ hT)) le_rfl
  choose K hK using per_order
  exact ⟨lam, K, h0, h₁.trans hη1, fun Ω _ μ _ N M h t ht n hn p =>
    hK p Ω μ N M h t ht n hn⟩

end TetrominoDeposition.Cell
