/-
Le Chen. One-sided concentration for a coloured family of clock tests. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.ConcentrationClass
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

lemma concentration {μ : Measure AxisZ} [IsProbabilityMeasure μ] (hμ : ClockLaw μ)
    {ι : Type} (I : Finset ι) (R : ι → Region) (E : ι → Set AxisZ)
    (N : ℕ) (colour : ι → Fin N) (hN : 0 < N)
    (hR : ∀ i ∈ I, (R i).lo < (R i).hi) (he : ∀ i ∈ I, MeasurableSet (E i))
    (hl : ∀ i ∈ I, (R i).Local (fun X => X ∈ E i))
    (ha : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → colour i = colour j → (R i).apart (R j))
    {t B : ℝ} (ht : 0 < t) (hb : 0 < B) (hI : (I.card : ℝ) ≤ B) :
    μ.real {X | t ≤ ∑ i ∈ I, centered μ (E i) X} ≤
      N * Real.exp (-(t^2 / (2 * N^2 * B))) := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hN
  let J (k : Fin N) := I.filter (fun i => colour i = k)
  let F (k : Fin N) := {X | t/N ≤ ∑ i ∈ J k, centered μ (E i) X}
  have hcover : {X | t ≤ ∑ i ∈ I, centered μ (E i) X} ⊆ ⋃ k ∈ Finset.univ, F k := by
    intro X hX
    have htotal : (Finset.univ : Finset (Fin N)).card • (t/N) ≤
        ∑ i ∈ I, centered μ (E i) X := by
      rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']
      exact hX
    obtain ⟨k,hk,h⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum (s := I)
      (t := Finset.univ) (f := colour) (b := t/N) (w := fun i => centered μ (E i) X)
      (fun _ _ => Finset.mem_univ _) ⟨⟨0,hN⟩,Finset.mem_univ _⟩ htotal
    exact mem_iUnion₂.mpr ⟨k,hk,h⟩
  have heq : (t/N)^2 / (2*B) = t^2 / (2*N^2*B) := by
    rw [div_pow,show 2*(N:ℝ)^2*B = (N:ℝ)^2*(2*B) by ring]
    have hpos := mul_pos two_pos hb
    apply (div_eq_div_iff hpos.ne' (mul_pos (pow_pos hp _) hpos).ne').mpr
    rw [← mul_assoc,div_mul_cancel₀ _ (pow_pos hp _).ne']
  have hclass (k : Fin N) (_ : k ∈ Finset.univ) :
      μ.real (F k) ≤ Real.exp (-(t^2 / (2 * N^2 * B))) := by
    have hs : J k ⊆ I := Finset.filter_subset _ _
    rw [← heq]
    exact class_concentration hμ (J k) R E
      (fun i hi => hR _ (hs hi)) (fun i hi => he _ (hs hi)) (fun i hi => hl _ (hs hi))
      (fun i hi j hj hij => ha i (hs hi) j (hs hj) hij
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
      (div_pos ht hp) ((Nat.cast_le.mpr (Finset.card_le_card hs)).trans hI)
  refine (measureReal_mono hcover (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le Finset.univ F).trans ((Finset.sum_le_sum hclass).trans_eq ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end TetrominoDeposition.Shells.Diameter
