/-
Le Chen. T:sh-order. Dyadic tests for the adjacent continuation values in the switch
calculation. Book, Chapter 20. Uses the dyadic grouping of Cell.RangeCoverClosure with just
one pair.
-/
module

public import TetrominoDeposition.Sh.AnchorTestsTarget
public import TetrominoDeposition.Sh.Contacts.Prefix
public import TetrominoDeposition.Cell.RangeCoverClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Lower

open Graphical Cell.SpatialTest Cell.RangeNumbers
open Cell (ClockField fieldOf)

universe u

/-- Q6 at distance one, with a box large enough for the temporal and
spatial coefficients in AnchorSpatial. Group tests of comparable sizes. -/
lemma local_pair (hL : AnchorSpatial.{u}) {om : ℝ} (hom : 0 < om) (hom1 : om < 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ (s : Time) (i : ℤ) (ρ : ℕ), 1 ≤ ρ →
        ∃ Ψ : ℕ → Set ClockField,
          (∀ e, IsLocal (box s ((2:ℝ)^e * ρ).toNNReal i ((2:ℝ)^e * ρ)) (Ψ e)) ∧
          (∀ e, P.real {ω | fieldOf (N ω) full ∈ Ψ e} ≤
            C * Real.exp (-(c * ((2:ℝ)^e * ρ)^(1-om)))) ∧
          ∀ᵐ ω ∂P, 2 * (ρ:ℝ) <
            |Contacts.continuation (N ω) s (i+1) - Contacts.continuation (N ω) s i| →
            ∃ e, fieldOf (N ω) full ∈ Ψ e := by
  classical
  obtain ⟨D,_,hcov,_⟩ := hL
  obtain ⟨A,C,c,hA,hC,hc,H⟩ := hcov om hom hom1
  have hA0 : 0 < A := by linarith
  let K := 2 * (A+C) + 1
  have hK : 1 < K := by unfold K; linarith
  obtain ⟨lev,hlev⟩ := exists_level hK hA
  obtain ⟨C',c',hC',hc',htot⟩ := total (om := om) hA hC hc hK.le hom1
  refine ⟨C',c',hC',hc',?_⟩
  intro Ω _ P _ N hN s i ρ hρ
  have hr : (1:ℝ) ≤ ρ := by exact_mod_cast hρ
  obtain ⟨F,hF,hP⟩ := H s i 1 le_rfl 1 ρ one_pos le_rfl (by linarith)
  obtain ⟨hbad,hpr⟩ := hP Ω P N hN
  let J : ℕ → Finset ℕ := fun e =>
    (Finset.range (⌊(2:ℝ)^e / (A-1)⌋₊ + 1)).filter fun j => lev j = e
  have hJ : ∀ j, j ∈ J (lev j) := by
    intro j
    have hj : A^j ≤ (2:ℝ)^(lev j) :=
      (le_mul_of_one_le_left (by positivity) hK.le).trans (hlev j).1
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (level_lt hA hj),rfl⟩
  refine ⟨fun e => ⋃ j ∈ J e, F j,?_,?_,?_⟩
  · intro e
    refine Cell.isLocal_biUnion _ fun j hj => ?_
    obtain ⟨-,rfl⟩ := Finset.mem_filter.1 hj
    have hbox : ∀ d : ℝ, 0 ≤ d → 2 * d ≤ K →
        d * scaleAt (((1:ℕ):ℝ)+ρ) A j ≤ (2:ℝ)^(lev j) * ρ := by
      intro d hd hdK
      unfold scaleAt
      calc
        _ ≤ d * ((2 * (ρ:ℝ)) * A^j) := by gcongr; push_cast; linarith
        _ = 2 * d * A^j * ρ := by ring
        _ ≤ K * A^j * ρ := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (hlev j).1 (by positivity)
    refine (hF j).mono (box_mono (Real.toNNReal_le_toNNReal
      (hbox A hA0.le (by unfold K; linarith))) ?_)
    rw [sub_self,abs_zero,zero_add]
    exact hbox C hC.le (by unfold K; linarith)
  · intro e
    refine le_trans ?_ (htot ρ e hρ)
    let T := C * (1 + 2 * ((2:ℝ)^e * ρ))^C *
      Real.exp (-(c/(2*K) * ((2:ℝ)^e * ρ)^(1-om)))
    have hT : 0 ≤ T := by unfold T; positivity
    have one : ∀ j ∈ J e, P.real {ω | fieldOf (N ω) full ∈ F j} ≤ T := by
      intro j hj
      have hl := (Finset.mem_filter.1 hj).2
      exact (hpr j).trans (term_le (D:=D) (n:=1) (e:=e) (j:=j) hA hC hc hK.le hom hρ hρ
        (hl ▸ (hlev j).1) (hl ▸ (hlev j).2))
    have es : {ω | fieldOf (N ω) full ∈ ⋃ j ∈ J e, F j} =
        ⋃ j ∈ J e, {ω | fieldOf (N ω) full ∈ F j} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
    rw [es]
    calc
      _ ≤ ∑ j ∈ J e, 2 * T := (measureReal_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun j hj => by linarith [one j hj])
      _ = ((J e).card:ℝ) * (2 * T) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (ρ:ℝ) * (((J e).card:ℝ) * (2 * T)) :=
        le_mul_of_one_le_left (by positivity) hr
      _ ≤ _ := by
        have : ((J e).card:ℝ) ≤ ((⌊(2:ℝ)^e / (A-1)⌋₊ + 1 : ℕ) : ℝ) :=
          Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 2 * T)) (by positivity)
  · filter_upwards [hbad] with ω hw hd
    have h : AnchorTest.spatialFailure (N ω) s i 1 1 ρ := by
      unfold AnchorTest.spatialFailure
      simp only [Nat.cast_one,one_mul]
      exact (show 1 + (ρ:ℝ) ≤ 2 * ρ by linarith).trans_lt hd
    obtain ⟨j,hj⟩ := hw h
    exact ⟨lev j,mem_iUnion₂.2 ⟨j,hJ j,hj⟩⟩

end TetrominoDeposition.Sh.Lower
