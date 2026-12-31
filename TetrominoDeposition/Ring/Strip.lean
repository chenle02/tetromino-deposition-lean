/-
Le Chen. Independence at deterministic cuts and testing the first hit. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.Miss

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {E : Type} [MeasurableSpace E] [MeasurableSingletonClass E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure E} [IsProbabilityMeasure ν] {Z : Ω → ℕ → E} {c : E}

omit [MeasurableSingletonClass E] [IsProbabilityMeasure ν] [IsProbabilityMeasure P] in
lemma IID.strip (h : IID P ν Z) (n : ℕ) :
    IndepFun (fun ω (i : Fin n) => Z ω i.val) (Ring.later n ∘ Z) P := by
  have hd : Disjoint (Iio n) (Ici n) :=
    disjoint_left.mpr fun x hl hr => not_lt_of_ge (show n ≤ x from hr) (show x < n from hl)
  let f := fun x : Iio n → E => fun i : Fin n => x ⟨i.val,i.isLt⟩
  let g := fun x : Ici n → E => fun i : ℕ => x ⟨n+i,Nat.le_add_right _ _⟩
  have mf : Measurable f := Measurable.of_eval fun i =>
    measurable_pi_apply (⟨i.val,i.isLt⟩ : Iio n)
  have mg : Measurable g := Measurable.of_eval fun i =>
    measurable_pi_apply (⟨n+i,Nat.le_add_right _ _⟩ : Ici n)
  exact (h.2.1.indepFun_set _ _ hd (fun _ => h.1.eval)).comp mf mg

lemma first_tail [Countable E] (h : IID P ν Z) (hc : 0 < ν.real {c})
    (n : ℕ) (D : Set (ℕ → E)) (hd : MeasurableSet D) :
    P.real {ω | failures c (Z ω) = n ∧ afterHit c (Z ω) ∈ D} =
      (1-ν.real {c})^n * ν.real {c} * P.real ((later (n+1) ∘ Z) ⁻¹' D) := by
  let V := fun ω (i : Fin (n+1)) => Z ω i.val
  let A := {v : Fin (n+1) → E | (∀ i : Fin n, v i.castSucc ≠ c) ∧ v (Fin.last n) = c}
  have eq : {ω | failures c (Z ω) = n} =ᵐ[P] V ⁻¹' A := by
    filter_upwards [h.hit_ae hc] with ω hω
    change failures c (Z ω) = n ↔ (∀ i : Fin n, Z ω i.val ≠ c) ∧ Z ω n = c
    rw [first_eq hω]
    exact and_congr_left' ⟨fun hv i => hv _ i.isLt,fun hv i hi => hv ⟨i,hi⟩⟩
  have eq' : {ω | failures c (Z ω) = n ∧ afterHit c (Z ω) ∈ D} =ᵐ[P]
      V ⁻¹' A ∩ (later (n+1) ∘ Z) ⁻¹' D := by
    filter_upwards [eq] with ω hω
    change (failures c (Z ω) = n ∧ afterHit c (Z ω) ∈ D) ↔
      (V ω ∈ A ∧ later (n+1) (Z ω) ∈ D)
    change (failures c (Z ω) = n) ↔ (V ω ∈ A) at hω
    rw [← hω]
    exact and_congr_right fun e => by rw [afterHit,e]
  rw [measureReal_congr eq',← h.first_mass hc n, measureReal_congr eq]
  have hm := (h.strip (n+1)).measure_inter_preimage_eq_mul A D (to_countable A).measurableSet hd
  simp only [V,measureReal_def,hm,ENNReal.toReal_mul]

end TetrominoDeposition.Ring
