/-
Le Chen. I4b, following SQ1 Q5d(c). From the deterministic fit to a finite mesh. Adapted
from this project’s Ages modules, GapSlopeTimePoint, GapRowEvents, GapNet, GapMarkov,
GapJensenEnergy. Adapted from Sh/Decay/NoRow/Net.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Setup
public import TetrominoDeposition.Ages.GapMeshGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof

open Graphical Cell
open Ages (repin)
open Speed (grad)

universe v

namespace Diagram

open Ages.Diagram (mesh_site mesh_size)

namespace GapRow

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap ε A : ℝ} (Y : X.GapRow ν cap)

lemma dev_measurable (n : ℕ) (i : ℤ) :
    Measurable (fun P => Y.dev n P i) := by
  have hs : Measurable (Y.S n) := (measurable_pi_apply _).div_const _
  exact (measurable_pi_apply i).sub ((hs.mul_const _).mul_const _)

lemma point_law (hA : 1 ≤ A) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n →
      ∀ F : Profile ℝ × Ω → Profile ℝ, HasLaw F ν (ν.prod X.law) →
      (ν.prod X.law).real {z | ε*Y.B n < |Y.dev n (F z) i|} ≤ ε := by
  filter_upwards [Y.point A hA ε he] with n h
  intro i hi F hF
  have hm : MeasurableSet {P | ε*Y.B n < |Y.dev n P i|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (Y.dev_measurable n i))
  exact (hF.measureReal_eq hm).trans_le (h i hi)

lemma time_site (G : X.GapSetup ν cap) {k : ℕ} (hk : 1 ≤ (k:ℝ)) (n : ℕ) :
    ∃ i : ℤ, |(i:ℝ)| ≤ k*Y.W n ∧ (k:ℝ)/2 * Y.B n ≤ (i:ℝ)*Y.H n := by
  refine ⟨(k:ℤ)*2^(Y.level n),?_,?_⟩
  · push_cast
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Y.lower n) (Nat.cast_nonneg k)
  · push_cast
    rw [← Y.WH G n,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (G.H_pos (Y.one n)).le
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((Y.upper n).le.trans_eq (mul_comm _ _)) (zero_le_one.trans hk)

end GapRow

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

def high (n : ℕ) (A ε : ℝ) : Set (Profile ℝ) :=
  {P | ∃ i : ℤ, |(i:ℝ)| ≤ A*Y.W n ∧ ε*Y.B n < Y.dev n P i}

lemma S_measurable (n : ℕ) : Measurable (Y.S n) :=
  (measurable_pi_apply _).div_const _

lemma high_measurable (n : ℕ) (A ε : ℝ) : MeasurableSet (Y.high n A ε) := by
  simp only [high,ofPred_exists,ofPred_and]
  exact MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter
    (measurableSet_lt measurable_const (Y.dev_measurable n i))

def after (X : Diagram Ω) (t : ℝ) (z : Profile ℝ × Ω) := repin (X.evolve t z.1 z.2)

lemma point_small (hA : 1 ≤ A) (he : 0 < ε) (hd : 0 < δ) (G : X.GapSetup ν cap) :
    ∀ᶠ n in atTop, ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n →
      ν.real {P | ε*Y.B n < |Y.dev n P i|} ≤ δ := by
  have hν := G.limit.1
  filter_upwards [Y.point A hA (min ε δ) (lt_min he hd)] with n hn
  intro i hi
  refine le_trans ?_ ((hn i hi).trans (min_le_right _ _))
  exact measureReal_mono fun _ hx => lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (min_le_left ε δ) (G.B_pos (Y.one n)).le) hx

include G in
lemma level_large (J : ℕ) : ∀ᶠ n in atTop, J ≤ Y.level n := by
  filter_upwards [(Y.W_grow G).eventually (eventually_ge_atTop (2*2^J))] with n hn
  have ht := lt_of_le_of_lt hn (Y.upper n)
  exact le_of_not_gt fun h => ht.not_ge
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two h.le) zero_le_two)

end GapRow

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include G in
/-- The integer index set is fixed before taking the record limit. -/
lemma window_net {ρ : ℝ} (hρ : 0 < ρ) (hA : 1 ≤ A) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∃ F : Finset ℤ,
      (∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n → ∃ j ∈ F, |(j:ℝ)| ≤ (A+1)*Y.W n ∧
        |(i:ℝ)-j| ≤ ρ*Y.W n) ∧
      ∀ t : ℝ, 0 ≤ t → (ν.prod X.law).real
        {z | ∃ j ∈ F, |(j:ℝ)| ≤ (A+1)*Y.W n ∧ ε*Y.B n < |Y.dev n (after X t z) j|} ≤ δ := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (1/ρ) (show (1:ℝ) < 2 from one_lt_two)
  have hJ' : 1 ≤ ρ*(2:ℝ)^J := (div_le_iff₀' hρ).mp hJ.le
  let L := 2*A*(2:ℝ)^J+1
  let I := Finset.Icc ⌈-L⌉ ⌊L⌋
  let η := δ/((I.card:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  have hν := G.limit.1
  have ha : 1 ≤ A+1 := hA.trans (le_add_of_nonneg_right zero_le_one)
  filter_upwards [Y.level_large G J,Y.point_small ha he hη G] with n hn hp
  let f := fun j : ℤ => j*2^(Y.level n-J)
  let F := I.image f
  refine ⟨F,?_,?_⟩
  · intro i hi
    obtain ⟨q,hq,hg⟩ := mesh_site hn (Y.upper n) hA i hi
    have hmem : q ∈ I := by
      rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor]
      exact abs_le.mp hq
    obtain ⟨hu,hw⟩ := mesh_size hρ hn hJ' (Y.lower n)
    refine ⟨f q,Finset.mem_image_of_mem f hmem,?_,hg.trans hu⟩
    have h₁ := abs_sub_le (f q:ℝ) (i:ℝ) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at h₁
    exact h₁.trans ((add_le_add (hg.trans hw) hi).trans_eq (by ring))
  intro t ht
  let E := fun j : ℤ => {z | |(j:ℝ)| ≤ (A+1)*Y.W n ∧ ε*Y.B n < |Y.dev n (after X t z) j|}
  have h₁ (j : ℤ) : (ν.prod X.law).real (E j) ≤ η := by
    by_cases hj : |(j:ℝ)| ≤ (A+1)*Y.W n
    · have hm : MeasurableSet {P | ε*Y.B n < |Y.dev n P j|} :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp (Y.dev_measurable n j))
      refine le_trans ?_ (((G.inv.2 t ht).1.measureReal_eq hm).trans_le (hp j hj))
      exact measureReal_mono fun _ hu => hu.2
    simp only [E,hj,false_and,ofPred_false,measureReal_empty,hη.le]
  refine le_trans ?_ ((measureReal_biUnion_finset_le F E).trans
    ((Finset.sum_le_sum fun j _ => h₁ j).trans ?_))
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro _ ⟨j,hj,hj'⟩
    exact mem_iUnion₂.mpr ⟨j,hj,hj'⟩
  rw [Finset.sum_const,nsmul_eq_mul]
  have hcard : (F.card:ℝ) ≤ I.card := by exact_mod_cast (Finset.card_image_le (f := f) (s := I))
  exact (mul_le_mul_of_nonneg_right (hcard.trans (le_add_of_nonneg_right zero_le_one))
    hη.le).trans_eq (mul_div_cancel₀ _ (by positivity))

end GapRow

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

lemma gap_slope_integrable (hv : X.Invariant ν) (b : ℝ) (n : ℕ) :
    Integrable (rowSlope b n) ν := (hv.1 (2^n)).1.div_const _

lemma gap_markov {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {F : S → ℝ} (hi : Integrable F μ) (he : 0 < ε)
    (hm : (∫ z, |F z| ∂μ) ≤ ε*δ) :
    μ.real {z | ε < |F z|} ≤ δ := by
  refine le_of_mul_le_mul_left ?_ he
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) hi.abs ε).trans hm)
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun z hx => (show ε < |F z| from hx).le) he.le

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include G in
lemma slope_tight (hd : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, ν.real {P | M < |Y.S n P|} ≤ δ := by
  have hν := G.limit.1
  have hD := G.hD
  refine ⟨3*G.D/δ,by positivity,?_⟩
  intro n
  refine gap_markov (gap_slope_integrable G.inv _ _) (by positivity) ?_
  rw [div_mul_cancel₀ _ hd.ne']
  exact Y.mean_slope G n

end GapRow

end

end Diagram

end TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof
