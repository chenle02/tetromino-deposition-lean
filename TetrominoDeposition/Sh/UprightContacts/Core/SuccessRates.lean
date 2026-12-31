/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ SuccessRates, Suitable,
FieldChange, Available, PerSite.
-/
module

public import TetrominoDeposition.Cell.SlabTarget
public import Mathlib.Tactic.Linarith
public import TetrominoDeposition.Sh.UprightContacts.Core.ExclusionHull
public import TetrominoDeposition.Cell.SlabFresh
public import TetrominoDeposition.Sh.UprightContacts.Core.Redraw
public import TetrominoDeposition.Sh.UprightContacts.Core.Affected
public import TetrominoDeposition.Cell.LocalTests

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
namespace TetrominoDeposition.Sh.Upright.IntegerContacts.SuccessRates

/-- One threshold, independent of the duration, lists and clock space. -/
def threshold (C lam : ℝ) : ℝ := max 100 ((4 * C) ^ (1 / lam))

lemma threshold_one (C lam : ℝ) : 1 ≤ threshold C lam :=
  (by norm_num : (1 : ℝ) ≤ 100).trans (le_max_left _ _)

/-- The local exclusion after a redraw can consume exp(−1.3z) of the gain. -/
lemma room {z : ℝ} (hz : 10 ≤ z) :
    Real.exp (-(1.2 * z)) + Real.exp (-(1.3 * z)) ≤ Real.exp (-(1.1 * z)) := by
  have he : 2 ≤ Real.exp (0.1 * z) := by linarith [Real.add_one_le_exp (0.1 * z)]
  have hu := mul_le_mul_of_nonneg_right he (Real.exp_nonneg (-(1.2 * z)))
  rw [← Real.exp_add, show 0.1 * z + -(1.2 * z) = -(1.1 * z) by ring] at hu
  have hd : Real.exp (-(1.3 * z)) ≤ Real.exp (-(1.2 * z)) := Real.exp_le_exp.mpr (by linarith)
  linarith only [hu, hd]

/-- The power saving ensures 4z ≤ ℓ and the lower power gives z ≥ 10. -/
lemma sizes {h z ℓ C lam : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam)
    (hh : threshold C lam ≤ h) (hlo : h^(1/2 : ℝ) ≤ z)
    (hhi : z ≤ C * h^(1-lam)) (hℓ : h ≤ ℓ) :
    100 ≤ h ∧ 10 ≤ z ∧ 4 * z ≤ ℓ := by
  obtain ⟨hh',hc⟩ := max_le_iff.mp hh
  have hp : 0 < h := by linarith only [hh']
  have hbase : 0 ≤ 4 * C := by positivity
  have hc' := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hc hlam.le
  rw [← Real.rpow_mul hbase, one_div, inv_mul_cancel₀ hlam.ne', Real.rpow_one] at hc'
  refine ⟨hh',?_,?_⟩
  · rw [← Real.sqrt_eq_rpow] at hlo
    have hs : Real.sqrt 100 = 10 := by
      rw [show (100 : ℝ) = 10^2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact hs.ge.trans ((Real.sqrt_le_sqrt hh').trans hlo)
  · calc
      4 * z ≤ 4 * (C * h^(1-lam)) := mul_le_mul_of_nonneg_left hhi (by norm_num)
      _ = 4 * C * h^(1-lam) := (mul_assoc _ _ _).symm
      _ ≤ h^lam * h^(1-lam) := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = h := by rw [← Real.rpow_add hp, show lam + (1-lam) = 1 by ring, Real.rpow_one]
      _ ≤ ℓ := hℓ

/-- The possible exits together cost at most one additional exclusion. -/
lemma exits {h z ℓ w : ℝ} (hh : 100 ≤ h) (hℓ : h ≤ ℓ)
    (hw : 2 * w + 1 ≤ 3 * h) (hz : 4 * z ≤ ℓ) :
    (2 * w + 1) * Real.exp (-ℓ) ≤ Real.exp (-(1.75 * z)) := by
  have hl := hh.trans hℓ
  have hq := Real.quadratic_le_exp_of_nonneg (x := ℓ/2) (by linarith)
  have he : 2 * w + 1 ≤ Real.exp (ℓ/2) := by
    nlinarith only [hw, hℓ, hq, hl, mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ ℓ by linarith)]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [hz,hl])

lemma failure {h z ℓ w : ℝ} (hh : 100 ≤ h) (hℓ : h ≤ ℓ)
    (hw : 2 * w + 1 ≤ 3 * h) (hz : 10 ≤ z) (hzℓ : 4 * z ≤ ℓ) :
    (2 * Real.exp (-(1.75 * z)) + (2 * w + 1) * Real.exp (-ℓ)) * Real.exp (1.3 * z) ≤
      Real.exp (-(1/4 * z)) := by
  have he : 3 ≤ Real.exp (0.2 * z) := by linarith [Real.add_one_le_exp (0.2 * z)]
  have hcost : 2 * Real.exp (-(1.75 * z)) + (2 * w + 1) * Real.exp (-ℓ) ≤
      3 * Real.exp (-(1.75 * z)) := by linarith only [exits hh hℓ hw hzℓ]
  refine (mul_le_mul_of_nonneg_right hcost (Real.exp_nonneg _)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Both estimates at the actual rate ℓ I(b), with the caller's association
of the products. -/
lemma of_lengths {I : ℝ → ℝ} {ρ lam A C h b : ℝ} {w ℓ : ℕ}
    (hl : Cell.Slab.Lengths I ρ lam A C h b w ℓ) (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hlam : 0 < lam) (hh : threshold C lam ≤ h) :
    Real.exp (-(1.2 * ℓ * I b)) + Real.exp (-(1.3 * ℓ * I b)) ≤
      Real.exp (-(1.1 * ℓ * I b)) ∧
    (2 * Real.exp (-(1.75 * ℓ * I b)) + (2 * (w : ℝ) + 1) * Real.exp (-(ℓ : ℝ))) *
      Real.exp (1.3 * ℓ * I b) ≤ Real.exp (-(1/4 * ℓ * I b)) := by
  obtain ⟨_, hb, _, _, hw, _, hlo, _, hmin, hmax⟩ := hl
  have hh₀ := zero_le_one.trans ((threshold_one C lam).trans hh)
  have hℓ : h ≤ (ℓ : ℝ) := (le_mul_of_one_le_left hh₀ hA).trans
    (hlo.trans (mul_le_of_le_one_left (by positivity) (by linarith only [hb])))
  obtain ⟨hh',hz,hzℓ⟩ := sizes hC hlam hh hmin hmax hℓ
  have hcard : 2 * (w : ℝ) + 1 ≤ 3 * h := by linarith only [hw,hh']
  simpa only [mul_assoc] using And.intro (room hz) (failure hh' hℓ hcard hz hzℓ)

end TetrominoDeposition.Sh.Upright.IntegerContacts.SuccessRates

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

open BarTest (returns fast twoFast band)
open Cell (ClockField fieldOf)
open Cell.SpatialTest (IsLocal box)
open Cell.BoxRedraw (redraw)
open Cell.Slab (Lengths box_strip fresh_bound)

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {s : Time} {i : ℤ} {w ℓ : ℕ} {b v : ℝ}

/-- A positive test on the band has conditional probability at least
exp(−1.2 ℓ I) after deleting a bad event whose conditional probability
is below exp(−1.3 ℓ I). Suitability is local on the *old* slab. -/
lemma suitable (hc : MarkedClocks 1 P N (fun _ => full)) {I : ℝ → ℝ}
    {ρ lam A C h : ℝ} (hl : Lengths I ρ lam A C h b w ℓ)
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hlam : 0 < lam) (hh : SuccessRates.threshold C lam ≤ h)
    (hv : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts), Clocks P' N' → Growth.speed P' N' 0 = v)
    {F : Set ClockField} (loc : IsLocal (box (s+ℓ) ℓ i w) F)
    (hF : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts), Clocks P' N' →
      let v' := Growth.speed P' N' 0
      Real.exp (-(1.1 * ℓ * I b)) ≤ P'.real {x | fieldOf (N' x) full ∈ F} ∧
      (∀ᵐ x ∂P', fieldOf (N' x) full ∈ F → returns (N' x) s ℓ i w ((v'+b) * ℓ)) ∧
      P'.real {x | twoFast (N' x) v' s ℓ i w (0.995 * b * ℓ)} ≤ Real.exp (-(1.75 * ℓ * I b)) ∧
      P'.real {x | ∃ p, fast (N' x) v' s ℓ i w (3 * b * ℓ) p} ≤ Real.exp (-(1.75 * ℓ * I b))) :
    ∃ U V : Set ClockField,
      IsLocal (box (s+ℓ) ℓ i ((w : ℝ) + 4 * (73 * (ℓ : ℝ)))) U ∧
      P {x | fieldOf (N x) full ∈ U} ≤ ENNReal.ofReal (Real.exp (-(1/4 * ℓ * I b))) ∧
      (∀ᵐ x ∂P, fieldOf (N x) full ∉ U → ENNReal.ofReal (Real.exp (-(1.2 * ℓ * I b))) ≤
        P {y | redraw (band i w) s (s+ℓ) (fieldOf (N x) full) (fieldOf (N y) full) ∈ F \ V}) ∧
      ∀ (n : Counts) (M : Cell.Bits), good n → (∀ j, ¬ ring n j s) → fieldOf n M ∈ F \ V →
        returns n s ℓ i w ((v+b) * ℓ) ∧
        (¬ twoFast n v s ℓ i w (0.995 * b * ℓ)) ∧
        ¬ ∃ p, fast n v s ℓ i w (3 * b * ℓ) p := by
  have hℓ : 0 < (ℓ : Time) := by
    have h₁ : 1 ≤ ℓ := hl.2.2.2.2.2.1
    exact_mod_cast (show 0 < ℓ from h₁)
  let e := Real.exp (-(1.75 * ℓ * I b))
  have he : 0 < e := Real.exp_pos _
  obtain ⟨V,hV,hP,hwin⟩ := win_set hc hℓ (v := v) (b := b) (e := ENNReal.ofReal e)
    (k := 73 * ℓ) (by simp) loc (by
      intro Ω' _ P' _ N' h'
      have r := hF Ω' P' N' h'
      dsimp only at r
      rw [hv Ω' P' N' h'] at r
      refine ⟨r.2.1,?_,?_⟩
      · exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal r.2.2.1)
      · exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal r.2.2.2))
  obtain ⟨hg,hbad⟩ := SuccessRates.of_lengths hl hA hC hlam hh
  have hpos := ENNReal.ofReal_le_of_le_toReal (hg.trans (hF Ω P N hc.1).1)
  have hsmall : P {x | fieldOf (N x) full ∈ V} ≤
      ENNReal.ofReal (2 * e + (2 * (w : ℝ) + 1) * Real.exp (-(ℓ : ℝ))) := by
    refine hP.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add he.le he.le,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul
      (Nat.cast_nonneg _),← ENNReal.ofReal_add (by positivity) (by positivity)]
    push_cast
    rw [two_mul e]
  simp only [box_strip] at hV loc ⊢
  obtain ⟨U,hU,hprob,hgood⟩ := fresh_bound hc (show s ≤ s+(ℓ : Time) from le_self_add)
    loc hV (Real.exp_pos _).le (Real.exp_pos _) hpos hsmall
  refine ⟨U,V,by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hU,
    hprob.trans (ENNReal.ofReal_le_ofReal ?_),hgood,hwin⟩
  rw [div_eq_mul_inv,← Real.exp_neg,neg_neg]
  exact hbad

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set Function

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical
open BarTest (band)
open Cell (Bits ClockField SitePaths fieldOf field_sites counts_mono left_near)
open Cell.Competition (countsOf countsOf_field)
open Cell.BoxRedraw (redraw redraw_off)

/-- Agreement of the old counts through u also preserves the left limit
at u. No deterministic quietness assumption is needed. -/
private lemma ring_before_redraw {x y : ClockField} {u v : Time} (hx : SitePaths x)
    (hy : SitePaths y) (S : Set ℤ) (huv : u ≤ v) (j : ℤ) {r : Time} (hr : r ≤ u) :
    ring (countsOf (redraw S u v x y)) j r ↔ ring (countsOf x) j r := by
  have hz : SitePaths (redraw S u v x y) := Cell.Slab.redraw_sites huv hx hy
  have eq : ∀ t ≤ u, countsOf (redraw S u v x y) j t = countsOf x j t := fun t ht =>
    congrArg₂ (· + ·) (Cell.Slab.redraw_before huv hx _ ht) (Cell.Slab.redraw_before huv hx _ ht)
  refine and_congr_right fun hr0 => ?_
  obtain ⟨q₁,h₁,g₁⟩ := left_near (counts_mono hz j) hr0
  obtain ⟨q₂,h₂,g₂⟩ := left_near (counts_mono hx j) hr0
  have hq : max q₁ q₂ < r := max_lt h₁ h₂
  rw [← g₁ _ (le_max_left _ _) hq, ← g₂ _ (le_max_right _ _) hq,
    eq _ (hq.le.trans hr), eq r hr]

/-- Below and at u compare the counts directly. Above u+ℓ the counts
may have acquired an offset, so use equality of the restarted fields.
At sites outside the band the entire count functions agree. -/
lemma field_change {n m : Counts} (hn : regular n) (hm : regular m) (B M : Bits)
    (u ℓ : Time) (i : ℤ) (w : ℝ) :
    Change (countsOf (redraw (band i w) u (u + ℓ) (fieldOf n B) (fieldOf m M)))
      n u (u + ℓ) i w := by
  let x := fieldOf n B
  let y := fieldOf m M
  let z := redraw (band i w) u (u + ℓ) x y
  have hx : SitePaths x := field_sites hn B
  have hy : SitePaths y := field_sites hm M
  have hu : u ≤ u + ℓ := le_self_add
  have hz : SitePaths z := Cell.Slab.redraw_sites hu hx hy
  have ex : countsOf x = n := countsOf_field hn B
  intro r j hne
  have bad : ¬ (ring (countsOf z) j r ↔ ring (countsOf x) j r) := by
    rw [ex]
    exact hne
  refine ⟨⟨lt_of_not_ge (fun hr => bad (ring_before_redraw hx hy (band i w) hu j hr)),?_⟩,?_⟩
  · refine le_of_not_gt fun hr => bad ?_
    have he := Cell.Slab.redraw_prefix (S := band i w) hu le_rfl hx y
    exact samePrefix_of_restart hz hx he r r ⟨hr,le_rfl⟩ j
  · by_contra hj
    have ej : countsOf z j = countsOf x j := by
      funext t
      exact congrArg₂ (· + ·)
        (redraw_off (a := u) (s := u + ℓ) (hx (j,true)).1 hj y t)
        (redraw_off (a := u) (s := u + ℓ) (hx (j,false)).1 hj y t)
    apply bad
    unfold ring
    rw [ej]

/-- Work on the original product probability space, first fixing the old
record and then drawing the fresh slab. The reconstructed colours are
kept as a witness for measurable tests of the resulting field. -/
lemma field_change_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (h : MarkedClocks 1 P N (fun _ => full))
    (u ℓ : Time) (i : ℤ) (w : ℝ) :
    ∀ᵐ x ∂P, ∀ᵐ y ∂P,
      let z := redraw (band i w) u (u + ℓ) (fieldOf (N x) full) (fieldOf (N y) full)
      let m := countsOf z
      good m ∧ Change m (N x) u (u + ℓ) i w ∧
        ∃ M : Bits, (∀ j, ¬ ring m j u) ∧ fieldOf m M = z := by
  have hu : u ≤ u + ℓ := le_self_add
  filter_upwards [regular_ae h.1,
    Measure.ae_ae_of_ae_prod (Cell.Slab.redraw_real h (band i w) hu u)] with x hx hr
  filter_upwards [regular_ae h.1,hr] with y hy hz
  obtain ⟨n,B,hn,hquiet,he⟩ := hz
  let z := redraw (band i w) u (u + ℓ) (fieldOf (N x) full) (fieldOf (N y) full)
  change z = fieldOf n B at he
  have eq : countsOf z = n := by rw [he,countsOf_field hn.1]
  refine ⟨?_,field_change hx hy full full u ℓ i w,B,?_,?_⟩
  · change good (countsOf z)
    rw [eq]
    exact hn
  · change ∀ j, ¬ ring (countsOf z) j u
    rw [eq]
    exact Cell.Slab.quiet_ring hquiet
  · change fieldOf (countsOf z) B = z
    rw [eq]
    exact he.symm

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

open BarTest (returns fast twoFast band)
open Cell (ClockField fieldOf)
open Cell.SpatialTest (IsLocal box)
open Cell.BoxRedraw (redraw)
open Cell.Competition (countsOf)
open Cell.Slab (Lengths)

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {s : Time} {i : ℤ} {w ℓ : ℕ} {b v : ℝ}

/-- A successful new field earns the demanded charge. The event in the
conclusion can be chosen after the old sample and its winner are known. -/
def Available (P : Measure Ω) (N : Ω → Counts) (x : Ω) (s l : Time) (i : ℤ)
    (w v b r : ℝ) : Prop :=
  ∀ E : Counts → Prop, (∀ n : Counts, good n → Change n (N x) s (s+l) i w →
    returns n s l i w ((v+b) * l) →
    (¬ twoFast n v s l i w (0.995 * b * l)) →
    (¬ ∃ p, fast n v s l i w (3 * b * l) p) → E n) →
    ENNReal.ofReal (Real.exp (-(1.2 * l * r))) ≤
      P {y | E (countsOf (redraw (band i w) s (s+l) (fieldOf (N x) full) (fieldOf (N y) full)))}

lemma available_test (hc : MarkedClocks 1 P N (fun _ => full)) {I : ℝ → ℝ}
    {ρ lam A C h : ℝ} (hl : Lengths I ρ lam A C h b w ℓ)
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hlam : 0 < lam) (hh : SuccessRates.threshold C lam ≤ h)
    (hv : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts), Clocks P' N' → Growth.speed P' N' 0 = v)
    {F : Set ClockField} (loc : IsLocal (box (s+ℓ) ℓ i w) F)
    (hF : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts), Clocks P' N' →
      let v' := Growth.speed P' N' 0
      Real.exp (-(1.1 * ℓ * I b)) ≤ P'.real {x | fieldOf (N' x) full ∈ F} ∧
      (∀ᵐ x ∂P', fieldOf (N' x) full ∈ F → returns (N' x) s ℓ i w ((v'+b) * ℓ)) ∧
      P'.real {x | twoFast (N' x) v' s ℓ i w (0.995 * b * ℓ)} ≤ Real.exp (-(1.75 * ℓ * I b)) ∧
      P'.real {x | ∃ p, fast (N' x) v' s ℓ i w (3 * b * ℓ) p} ≤ Real.exp (-(1.75 * ℓ * I b))) :
    ∃ U : Set ClockField,
      IsLocal (box (s+ℓ) ℓ i ((w : ℝ) + 4 * (73 * (ℓ : ℝ)))) U ∧
      P {x | fieldOf (N x) full ∈ U} ≤ ENNReal.ofReal (Real.exp (-(1/4 * ℓ * I b))) ∧
      ∀ᵐ x ∂P, fieldOf (N x) full ∉ U → Available P N x s ℓ i w v b (I b) := by
  obtain ⟨U,V,hU,hP,hQ,hG⟩ := suitable hc hl hA hC hlam hh hv loc hF
  refine ⟨U,hU,hP,?_⟩
  filter_upwards [hQ, field_change_ae hc s ℓ i w] with x hq hch
  intro hx E hE
  simp only [NNReal.coe_natCast]
  apply (hq hx).trans
  apply measure_mono_ae
  filter_upwards [hch] with y hy
  intro hey
  obtain ⟨hg,hchange,M,hquiet,he⟩ := hy
  rw [← he] at hey
  obtain ⟨h₁,h₂,h₃⟩ := hG _ M hg hquiet hey
  exact hE _ hg hchange (by simpa only [NNReal.coe_natCast] using h₁)
    (by simpa only [NNReal.coe_natCast] using h₂) (by simpa only [NNReal.coe_natCast] using h₃)

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

open BarTest (connected segmentFailure)
open Cell (ClockField fieldOf)
open Cell.SpatialTest (IsLocal box)
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {s l : Time} {i : ℤ} {h w v b r om K c C : ℝ}

def Ready (P : Measure Ω) (N : Ω → Counts) (x : Ω) (s l : Time) (i : ℤ)
    (w v b r C : ℝ) : Prop :=
  Available P N x s l i w v b r ∧
  connected (N x) v s l i (w+1) (b/10^5/(1+v)) C ∧
  ¬ segmentFailure (N x) v (s+l) l i (b/10^5)

def price (K c h om Y y : ℝ) : ℝ :=
  K * (1+Y)^K * Real.exp (-(c*h^(1/4:ℝ)*y^(1-om/4)))

def SiteTests (P : Measure Ω) (N : Ω → Counts) (s l : Time) (i : ℤ)
    (h w v b r C om K c : ℝ) : Prop :=
  ∃ F : ℕ → Set ClockField,
    (∀ j : ℕ, let Y := (2:ℝ)^j * l
      IsLocal (box (s+l) (K*Y).toNNReal i (K*Y)) (F j) ∧
      P {x | fieldOf (N x) full ∈ F j} ≤ ENNReal.ofReal (price K c h om Y (2^j))) ∧
    ∀ᵐ x ∂P, (∀ j, fieldOf (N x) full ∉ F j) → Ready P N x s l i w v b r C

lemma box_widen {d : Time} {R X : ℝ} {U : Set ClockField}
    (hu : IsLocal (box s d i R) U) (hd : (d:ℝ) ≤ X) (hr : R ≤ X) :
    IsLocal (box s X.toNNReal i X) U := by
  have he : d ≤ X.toNNReal := by
    change (d:ℝ) ≤ (X.toNNReal:ℝ)
    exact hd.trans (Real.le_coe_toNNReal _)
  exact hu.mono fun _ _ hz =>
    ⟨hz.1.trans hr, lt_of_le_of_lt (tsub_le_tsub_left he _) hz.2.1, hz.2.2⟩

lemma price_mono {D B z Y y : ℝ} (hB : 0 ≤ B) (hBK : B ≤ K) (hD : D ≤ K)
    (hY : 0 ≤ Y) (hz : c*h^(1/4:ℝ)*y^(1-om/4) ≤ z) :
    B * (1+Y)^D * Real.exp (-z) ≤ price K c h om Y y := by
  unfold price
  have : 1 ≤ 1+Y := by linarith
  have hK := hB.trans hBK
  gcongr

lemma joint_site {B D z e f : ℝ} (hK : 1 ≤ K) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hl : 1 ≤ (l:ℝ)) (hw : w ≤ (l:ℝ)) (hCB : 1+C+B ≤ K)
    (hD : D ≤ K) (hbig : 293 ≤ K)
    (he : c*h^(1/4:ℝ) ≤ e) (hf : c*h^(1/4:ℝ) ≤ f) (hz : c*h^(1/4:ℝ) ≤ z)
    {U V : Set ClockField} {F : ℕ → Set ClockField}
    (hu : IsLocal (box (s+l) l i (w + 4 * (73 * (l:ℝ)))) U)
    (hv : IsLocal (box (s+l) l i (C*l)) V)
    (ha : ∀ j : ℕ, IsLocal (box (s+l) (B * ((2:ℝ)^j*l)).toNNReal i (B * ((2:ℝ)^j*l))) (F j))
    (pu : P {x | fieldOf (N x) full ∈ U} ≤ ENNReal.ofReal (Real.exp (-e)))
    (pv : P {x | fieldOf (N x) full ∈ V} ≤ ENNReal.ofReal (C * Real.exp (-f)))
    (pa : ∀ j : ℕ, P {x | fieldOf (N x) full ∈ F j} ≤ ENNReal.ofReal
      (B * (1+(2:ℝ)^j*l)^D * Real.exp (-(z * ((2:ℝ)^j)^(1-om/4)))))
    (hready : ∀ᵐ x ∂P, fieldOf (N x) full ∉ U → fieldOf (N x) full ∉ V →
      (∀ j, fieldOf (N x) full ∉ F j) → Ready P N x s l i w v b r C) :
    SiteTests P N s l i h w v b r C om K c := by
  refine ⟨fun j => if j = 0 then (U ∪ V) ∪ F 0 else F j, ?_, ?_⟩
  · intro j
    dsimp only
    have hj : B * ((2:ℝ)^j*l) ≤ K * ((2:ℝ)^j*l) := by gcongr; linarith
    have loc := box_widen (ha j) (X := K * ((2:ℝ)^j*l))
      (by rw [Real.coe_toNNReal _ (by positivity)]; exact hj) hj
    split
    · subst j
      simp only [pow_zero,one_mul] at *
      have hd := le_mul_of_one_le_left (NNReal.coe_nonneg l) hK
      refine ⟨((box_widen hu hd (by nlinarith)).union (box_widen hv hd
        (mul_le_mul_of_nonneg_right (by linarith) (NNReal.coe_nonneg l)))).union loc, ?_⟩
      let H (A : Set ClockField) := {x | fieldOf (N x) full ∈ A}
      change P ((H U ∪ H V) ∪ H (F 0)) ≤ _
      apply (measure_union_le _ _).trans
      apply (add_le_add (le_trans (measure_union_le _ _) (add_le_add pu pv)) (pa 0)).trans
      simp only [pow_zero,one_mul,Real.one_rpow,mul_one]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      unfold price
      rw [Real.one_rpow,mul_one]
      have hw' : 1 ≤ (1+(l:ℝ))^K := Real.one_le_rpow (by linarith) (by linarith)
      have hb' : (1+(l:ℝ))^D ≤ (1+(l:ℝ))^K :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hD
      calc
        _ ≤ (1+C+B) * (1+(l:ℝ))^K * Real.exp (-(c*h^(1/4:ℝ))) := by
          rw [add_mul,add_mul,add_mul,one_mul,add_mul]
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact (Real.exp_le_exp.mpr (neg_le_neg he)).trans
              (le_mul_of_one_le_left (by positivity) hw')
          · gcongr
            exact le_mul_of_one_le_right (by positivity) hw'
          · gcongr
        _ ≤ _ := by gcongr
    · exact ⟨loc,(pa j).trans (ENNReal.ofReal_le_ofReal
        (price_mono (by linarith) (by linarith) hD (by positivity)
          (mul_le_mul_of_nonneg_right hz (by positivity))))⟩
  · filter_upwards [hready] with x hx
    intro hF
    have hu' := hF 0
    simp only [ite_true, mem_union, not_or] at hu'
    exact hx hu'.1.1 hu'.1.2 fun j => by
      by_cases hj : j = 0
      · subst j; exact hu'.2
      · simpa only [hj, ↓reduceIte] using hF j

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
