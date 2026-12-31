/-
Le Chen. Independent errors on consecutive slabs for any prescribed list. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Data
public import TetrominoDeposition.Shells.Diameter.BinLists

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Shells.Diameter.Data

open Cell (AxisZ)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

private lemma bin_separate {t : ℝ} (ht : 0 < t) (a : ℝ) (m : ℕ)
    (Z : ℕ → ℤ → AxisZ → ℝ) (hm : ∀ j b, Measurable (Z j b))
    (hr : ∀ (j : ℕ) b, (Region.mk (a+j*t) (a+j*t+t) univ).Local (Z j b))
    (b : ℕ → ℤ) : iIndepFun (fun j : Fin m => Z j (b j)) D.μ := by
  let R (j : Fin m) := Region.mk (a+(j:ℕ)*t) (a+(j:ℕ)*t+t) univ
  have hle (i j : Fin m) (h : i < j) : (R i).hi ≤ (R j).lo := by
    dsimp only [R]
    rw [add_assoc,← add_one_mul,← Nat.cast_succ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) ht.le)
  refine D.clocks.separate _ R (fun _ => lt_add_of_pos_right _ ht) ?_ _ (fun _ => hm _ _)
    (fun _ => hr _ _)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Or.inl (hle i j h)
  · exact Or.inr (Or.inl (hle j i h))

lemma bin_supply :
    ∃ K t₁ : ℝ, 0 < K ∧ D.S.t₀ ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ t → ∀ (a : ℝ) (m : ℕ),
      ∃ Z : ℕ → ℤ → AxisZ → ℝ,
        (∀ᵐ ω ∂D.law, ∀ j < m, ∀ i : ℤ, 0 ≤ Z j i (D.read ω) ∧
          ∀ p, panel (a+j*t) t (D.read ω) p →
          (p.start:ℝ) ∈ Ico (i*D.W t) (i*D.W t+D.W t) →
          |(p.displacement:ℝ)|/(2*D.W t) - Z j i (D.read ω) ≤ p.cost D.v/D.B t) ∧
        ∀ i : ℤ, D.μ.real {X | ∃ b : ℕ → ℤ, b 0 = i ∧
          K*m + (1/8)*∑ j ∈ Finset.range m, |(b (j+1):ℝ)-b j| <
          ∑ j ∈ Finset.range m, Z j (b j) X} ≤ Real.exp (-(m:ℝ)) := by
  obtain ⟨τ,C,t₁,hτ,hC,ht₁,hb⟩ := D.bins
  obtain ⟨K,hK,hs⟩ := bin_lists.{0} hτ hC
  refine ⟨K,t₁,hK,ht₁,?_⟩
  intro t ht a m
  have ht₀ := zero_lt_one.trans_le (D.physical.t₀_ge.trans (ht₁.trans ht))
  choose Z hZ using fun (j : ℕ) (i : ℤ) => hb t ht (a+j*t) (i*D.W t)
  refine ⟨Z,?_,?_⟩
  · have ha := ae_all_iff.mpr fun j => ae_all_iff.mpr fun b => (hZ j b).2.2.2.2
    filter_upwards [ha] with ω hω j _ b using hω j b
  intro i
  exact hs m i Z (fun j _ b => ⟨(hZ j b).2.2.1,(hZ j b).2.2.2.1⟩)
    (D.bin_separate ht₀ a m Z (fun j b => (hZ j b).1) (fun j b => (hZ j b).2.1))

end TetrominoDeposition.Shells.Diameter.Data
