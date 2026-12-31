/-
Le Chen. L:mix-double: spatial maxima of the pinned profile at the middle
age are close to those of the walk. The flat limit is invariant, so each restricted maximum
over the first interval is compared for the two inputs, for fixed clocks. Then the three
offers of the second interval are compared in the same way. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Double.Restart
public import TetrominoDeposition.Endgame.TripleOffersIntegrals
public import TetrominoDeposition.Endgame.DoubleMomentsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix.Double

open Graphical Cell
open Ages (Diagram repin)
open Endgame (Cut height limited)
open Endgame.Offers (IsOffer Gap AtWindow Pinned)
open Gaussian (offered)

section Finite

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Measure Ω} {I : Finset ℤ} {m : ℕ}

lemma sup_integrable [IsFiniteMeasure κ] (hI : I.Nonempty) (f : ℤ → ℝ) {g : ℤ → Ω → ℝ}
    (hg : ∀ i, Integrable (g i) κ) :
    Integrable (fun w => offered I hI f (fun i => g i w)) κ := by
  have he : (fun w => offered I hI f fun i => g i w) =
      I.sup' hI fun i w => g i w + f i := by
    funext w
    rw [Finset.sup'_apply]
    rfl
  rw [he]
  exact Finset.sup'_induction hI _ (p := fun F => Integrable F κ) (fun _ ha _ hb => ha.sup hb)
    fun i _ => (hg i).add (integrable_const _)

lemma sup_close (hI : I.Nonempty) (f : ℤ → ℝ) {P Q : Profile ℝ} {c : ℝ}
    (h : ∀ i ∈ I, |P i - Q i| ≤ c) : |offered I hI f P - offered I hI f Q| ≤ c := by
  have one {P Q : Profile ℝ} (h : ∀ i ∈ I, |P i - Q i| ≤ c) :
      offered I hI f P ≤ offered I hI f Q + c := by
    refine Finset.sup'_le hI _ fun i hi => ?_
    have h₁ := (abs_le.1 (h i hi)).2
    have h₂ := Finset.le_sup' (fun i => Q i + f i) hi
    change Q i + f i ≤ offered I hI f Q at h₂
    linarith
  have h₁ := one h
  have h₂ := one (P := Q) (Q := P) fun i hi => by rw [abs_sub_comm]; exact h i hi
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma sup_shift (hI : I.Nonempty) (f : ℤ → ℝ) (P : Profile ℝ) (c : ℝ) :
    offered I hI f (fun i => P i - c) = offered I hI f P - c := by
  have one (P : Profile ℝ) (c : ℝ) :
      offered I hI f (fun i => P i - c) ≤ offered I hI f P - c := by
    refine Finset.sup'_le hI _ fun i hi => ?_
    have h := Finset.le_sup' (fun i => P i + f i) hi
    change P i + f i ≤ offered I hI f P at h
    linarith
  refine (one P c).antisymm ?_
  have h := one (fun i => P i - c) (-c)
  simp only [sub_neg_eq_add, sub_add_cancel] at h
  linarith

lemma offer_meas (hI : I.Nonempty) (f : ℤ → ℝ) : Measurable (offered I hI f) :=
  Endgame.Offers.measurable_offered hI f

end Finite

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {s : ℝ} {m k r : ℕ}

/-- What is used of one input law of the first interval: the gains are integrable, and the losses
of the restriction to starts within k have the first absolute moment at most κ. -/
structure Local (X : Diagram S) (s : ℝ) (k : ℕ) (κ : ℝ) (σ : Gaussian.Law) : Prop where
  sites : ∀ j : ℤ, Integrable (fun P : Profile ℝ => P j) σ
  gains : ∀ j : ℤ, Integrable (X.current s j) (σ.prod X.law)
  loss : ∀ j : ℤ, Integrable (restrictLoss X .start s j k) (σ.prod X.law)
  small : ∀ j : ℤ, ∫ z, |restrictLoss X .start s j k z| ∂σ.prod X.law ≤ κ

/-- The restricted output, with the drift removed. -/
def outNear (X : Diagram S) (s : ℝ) (k : ℕ) (z : Profile ℝ × S) (j : ℤ) : ℝ :=
  X.evolve s z.1 z.2 j - restrictLoss X .start s j k z

def cutOffer (X : Diagram S) (s : ℝ) (k : ℕ) (I : Finset ℤ) (hI : I.Nonempty) (f : ℤ → ℝ)
    (z : Profile ℝ × S) : ℝ :=
  offered I hI f (outNear X s k z) - outNear X s k z 0

lemma radius_card (m : ℕ) : (Gaussian.radius m).card = 2 * m + 1 := by
  rw [Gaussian.radius, Int.card_Icc]
  omega

variable {I : Finset ℤ} {κ C : ℝ} {σ ν ξ : Gaussian.Law}

section OneLaw

variable [IsProbabilityMeasure σ]

lemma Local.out (h : Local X s k κ σ) (j : ℤ) :
    Integrable (fun z => X.evolve s z.1 z.2 j) (σ.prod X.law) := by
  have hj : Integrable (fun z : Profile ℝ × S => z.1 j) (σ.prod X.law) := (h.sites j).comp_fst _
  refine (((h.gains j).add hj).add (integrable_const (s * X.speed 0))).congr
    (Eventually.of_forall fun z => ?_)
  change X.evolve s z.1 z.2 j - z.1 j - s * X.speed 0 + z.1 j + s * X.speed 0 = _
  ring

lemma Local.near (h : Local X s k κ σ) (j : ℤ) :
    Integrable (fun z => outNear X s k z j) (σ.prod X.law) := (h.out j).sub (h.loss j)

lemma Local.cut (h : Local X s k κ σ) (hI : I.Nonempty) (f : ℤ → ℝ) :
    Integrable (cutOffer X s k I hI f) (σ.prod X.law) :=
  (sup_integrable hI f h.near).sub (h.near 0)

/-- The output offers and the restricted output offers have close means. -/
lemma Local.compare (h : Local X s k κ σ) (hI : I.Nonempty) (hm : I ⊆ Gaussian.radius m)
    (f : ℤ → ℝ) : Integrable (fun z => offered I hI f (mid X s z)) (σ.prod X.law) ∧
      |(∫ z, offered I hI f (mid X s z) ∂σ.prod X.law) -
        ∫ z, cutOffer X s k I hI f z ∂σ.prod X.law| ≤ 2 * ((2 * m + 1) * κ) := by
  have e (z : Profile ℝ × S) : offered I hI f (mid X s z) =
      offered I hI f (fun i => X.evolve s z.1 z.2 i) - X.evolve s z.1 z.2 0 :=
    sup_shift hI f (fun i => X.evolve s z.1 z.2 i) _
  have hi : Integrable (fun z => offered I hI f (mid X s z)) (σ.prod X.law) := by
    simp only [e]
    exact (sup_integrable hI f h.out).sub (h.out 0)
  refine ⟨hi, ?_⟩
  let L := fun z => ∑ j ∈ Gaussian.radius m, |restrictLoss X .start s j k z|
  have hL : Integrable L (σ.prod X.law) := integrable_finsetSum _ fun j _ => (h.loss j).abs
  have h0 : (0 : ℤ) ∈ Gaussian.radius m := Endgame.Offers.zero_in m
  have hle (z : Profile ℝ × S) :
      |offered I hI f (mid X s z) - cutOffer X s k I hI f z| ≤ 2 * L z := by
    have one (j : ℤ) (hj : j ∈ Gaussian.radius m) :
        |X.evolve s z.1 z.2 j - outNear X s k z j| ≤ L z := by
      rw [outNear, sub_sub_cancel]
      exact Finset.single_le_sum (f := fun j => |restrictLoss X .start s j k z|)
        (fun _ _ => abs_nonneg _) hj
    have h₁ := sup_close hI f (P := fun i => X.evolve s z.1 z.2 i) (Q := outNear X s k z)
      fun j hj => one j (hm hj)
    have h₂ := one 0 h0
    rw [e, cutOffer]
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  rw [← integral_sub hi (h.cut hI f)]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hi.sub (h.cut hI f)).abs
    (hL.const_mul 2) hle).trans ?_)
  rw [integral_const_mul, integral_finsetSum _ fun j _ => (h.loss j).abs]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_card_nsmul _ _ _ fun j _ => h.small j).trans ?_)
    zero_le_two
  rw [radius_card, nsmul_eq_mul]
  push_cast
  exact le_rfl

end OneLaw

/-- For fixed clocks the restricted output offers are differences of two spatial maxima. -/
lemma cut_gap (hw : AtWindow (Gaussian.radius (m + k)) ν ξ C) {ω : S} (hn : good (X.N ω))
    (hI : I.Nonempty) (hm : I ⊆ Gaussian.radius m) (f : ℤ → ℝ) :
    Gap ν ξ (C + C) (fun P => cutOffer X s k I hI f (P, ω)) := by
  have he (P : Profile ℝ) (j : ℤ) : outNear X s k (P, ω) j =
      X.d * limited .start j k (X.N ω) (X.B ω) (X.physical s) (fun i => P i / X.d) -
        X.drift * s := by
    change X.d * height (X.N ω) (X.B ω) (X.physical s) j (fun i => P i / X.d) - X.drift * s -
      (X.d * height (X.N ω) (X.B ω) (X.physical s) j (fun i => P i / X.d) - X.d * _) = _
    ring
  have hj (j : ℤ) (h : j ∈ Gaussian.radius m) :
      IsOffer (Gaussian.radius (m + k)) (fun P => outNear X s k (P, ω) j) := by
    simp only [he]
    obtain ⟨J, hJ, g, hs, e⟩ := limited_offer hn (X.B ω) (X.physical s) j k X.d_pos (X.drift * s)
    refine ⟨J, hJ, g, hs.trans fun i hi => ?_, e⟩
    simp only [Gaussian.radius, Finset.mem_Icc] at h hi ⊢
    push_cast
    omega
  have hs : IsOffer (Gaussian.radius (m + k))
      (fun P => offered I hI f (outNear X s k (P, ω))) := by
    have e : (fun P => offered I hI f (outNear X s k (P, ω))) =
        I.sup' hI fun i P => outNear X s k (P, ω) i + f i := by
      funext P
      rw [Finset.sup'_apply]
      rfl
    rw [e]
    exact Finset.sup'_induction hI _ (p := IsOffer (Gaussian.radius (m + k)))
      (fun _ ha _ hb => ha.sup hb) fun i hi => (hj i (hm hi)).add_const (f i)
  exact (hw.apply hs).sub (hw.apply (hj 0 (Endgame.Offers.zero_in m)))

/-- Average a comparison over the clocks. -/
lemma average_right [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] {E : Type*}
    [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ] {H : Profile ℝ × E → ℝ}
    (hν : Integrable H (ν.prod ρ)) (hξ : Integrable H (ξ.prod ρ))
    (h : ∀ᵐ a ∂ρ, |(∫ P, H (P, a) ∂ν) - ∫ P, H (P, a) ∂ξ| ≤ C) :
    |(∫ w, H w ∂ν.prod ρ) - ∫ w, H w ∂ξ.prod ρ| ≤ C := by
  have hi := hν.integral_prod_right
  have hj := hξ.integral_prod_right
  rw [integral_prod_symm _ hν, integral_prod_symm _ hξ, ← integral_sub hi hj]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_ae (hi.sub hj).abs (integrable_const C) h).trans_eq ?_
  simp

/-- E:mix-35 at the middle age, for the actual output of the walk. -/
theorem middle_close [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (hv : HasLaw (fun z : Profile ℝ × S => repin (X.evolve s z.1 z.2)) ν (ν.prod X.law))
    (hw : AtWindow (Gaussian.radius (m + k)) ν ξ C)
    (h₁ : Local X s k κ ν) (h₂ : Local X s k κ ξ) :
    AtWindow (Gaussian.radius m) ((ξ.prod X.law).map (mid X s)) ξ
      (3 * C + 4 * ((2 * m + 1) * κ)) := by
  intro I hI hm f
  obtain ⟨i₁, c₁⟩ := h₁.compare hI hm f
  obtain ⟨i₂, c₂⟩ := h₂.compare hI hm f
  have hf := (offer_meas hI f).aestronglyMeasurable (μ := (ξ.prod X.law).map (mid X s))
  have hc := average_right (h₁.cut hI f) (h₂.cut hI f)
    ((Displace.good_ae X).mono fun ω hω => (cut_gap (s := s) hw hω.1 hI hm f).2.2)
  have hsub : I ⊆ Gaussian.radius (m + k) :=
    hm.trans (Endgame.Offers.radius_mono (Nat.le_add_right m k))
  obtain ⟨-, j₂, c₃⟩ := hw I hI hsub f
  have e₁ : (∫ z, offered I hI f (mid X s z) ∂ν.prod X.law) = ∫ P, offered I hI f P ∂ν :=
    hv.integral_comp (offer_meas hI f).aestronglyMeasurable
  have e₂ : (∫ P, offered I hI f P ∂(ξ.prod X.law).map (mid X s)) =
      ∫ z, offered I hI f (mid X s z) ∂ξ.prod X.law :=
    integral_map (mid_meas X s).aemeasurable hf
  refine ⟨(integrable_map_measure hf (mid_meas X s).aemeasurable).2 i₂, j₂, ?_⟩
  rw [e₂]
  rw [e₁] at c₁
  rw [abs_le] at c₁ c₂ c₃ hc ⊢
  constructor <;> linarith

section Three

open Endgame.Three (Point)

/-- The restricted gain on one interval and the two endpoints, over the scale A. -/
def triple (X : Diagram S) (s A : ℝ) (r : ℕ) (p : Profile ℝ × Record) : Point :=
  ![nearGain X s r p / A, p.1 r / A, p.1 (-(r : ℤ)) / A]

lemma triple_meas (X : Diagram S) (s A : ℝ) (r : ℕ) : Measurable (triple X s A r) := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact (nearGain_meas X s r).div_const _
  · exact ((measurable_pi_apply (r : ℤ)).comp measurable_fst).div_const _
  · exact ((measurable_pi_apply (-(r : ℤ))).comp measurable_fst).div_const _

/-- The zero option is an offer at the pinned origin. -/
lemma triple_offer {A : ℝ} (hA : 0 < A) {ρ : Record} (hn : good ρ.1) (z : Point) :
    ∃ F, IsOffer (Gaussian.radius r) F ∧ ∀ Q : Profile ℝ, Q 0 = 0 →
      A * Endgame.Three.offer z (triple X s A r (Q, ρ)) = F Q := by
  have hp : (r : ℤ) ∈ Gaussian.radius r := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hm : -(r : ℤ) ∈ Gaussian.radius r := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hb : IsOffer (Gaussian.radius r) (fun Q => nearGain X s r (Q, ρ)) := by
    simp only [nearGain_eq hn]
    have h := limited_offer hn ρ.2 (X.physical s) 0 r X.d_pos (X.drift * s + s * X.speed 0)
    simpa only [zero_sub, zero_add, Gaussian.radius] using h
  have hbest := hb.add_const (-(A * z 0))
  have hends := (IsOffer.site hp (-(A * z 1))).sup (IsOffer.site hm (-(A * z 2)))
  refine ⟨_, (IsOffer.site (Endgame.Offers.zero_in r) 0).sup (hbest.sup hends), ?_⟩
  intro Q hQ
  have hc (v : ℝ) : A * (v / A) = v := by field_simp
  change A * max 0 (max (nearGain X s r (Q, ρ) / A - z 0)
    (max (Q r / A - z 1) (Q (-(r : ℤ)) / A - z 2))) = _
  simp only [mul_max_of_nonneg _ _ hA.le, mul_zero, mul_sub, hc, Pi.sup_apply, hQ, add_zero]
  simp only [sub_eq_add_neg]

/-- The three offers of one interval, for two pinned inputs independent of the clocks. -/
theorem three_close {μ : Gaussian.Law} [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ] {A : ℝ}
    (hA : 0 < A) (hw : AtWindow (Gaussian.radius r) μ ξ C) (hμ : Pinned μ) (hξ : Pinned ξ)
    (z : Point)
    (i₁ : Integrable (fun p : Profile ℝ × S =>
      Endgame.Three.offer z (triple X s A r (p.1, record X p.2))) (μ.prod X.law))
    (i₂ : Integrable (fun p : Profile ℝ × S =>
      Endgame.Three.offer z (triple X s A r (p.1, record X p.2))) (ξ.prod X.law)) :
    |(∫ p : Profile ℝ × S, Endgame.Three.offer z (triple X s A r (p.1, record X p.2))
        ∂μ.prod X.law) -
      ∫ p : Profile ℝ × S, Endgame.Three.offer z (triple X s A r (p.1, record X p.2))
        ∂ξ.prod X.law| ≤ C / A := by
  have h := average_right (C := C) (i₁.const_mul A) (i₂.const_mul A)
    ((Displace.good_ae X).mono fun ω hω => by
      obtain ⟨F, hF, he⟩ := triple_offer (X := X) (s := s) (r := r) hA (ρ := record X ω) hω.1 z
      have eq {σ : Gaussian.Law} (hp : Pinned σ) :
          (∫ Q, A * Endgame.Three.offer z (triple X s A r (Q, record X ω)) ∂σ) = ∫ Q, F Q ∂σ :=
        integral_congr_ae (hp.mono fun Q hQ => he Q hQ)
      change |(∫ Q, A * Endgame.Three.offer z (triple X s A r (Q, record X ω)) ∂μ) -
        ∫ Q, A * Endgame.Three.offer z (triple X s A r (Q, record X ω)) ∂ξ| ≤ C
      rw [eq hμ, eq hξ]
      exact (hw.apply hF).2.2)
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos hA] at h
  rw [le_div_iff₀ hA, mul_comm]
  exact h

end Three

end TetrominoDeposition.Mix.Double
