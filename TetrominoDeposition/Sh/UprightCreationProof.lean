/-
Le Chen. T:sh-order, I14e. J2 of L:sh-i14, closed. Many radii are attempts outside a
small mass, and each attempt has a change which gives a first success and keeps the weights
and the larger radii. Book, Chapter 20. Follows Sh/Swap/{Candidate,CreateAt,Creation} of the
square.
-/
module

public import TetrominoDeposition.Sh.UprightCreationProofCandidate
public import TetrominoDeposition.Sh.UprightCreationProofMass

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Upright.Matching

open Shells
open Exchange (Clock Pairs Cut)
open Exchange.Radii (conull_meas)
open Shells.Variables (radius side)
open Swap (Changes ChangesAt)

variable {t : Swap.Trial} {R : Type} [MeasurableSpace R] {κ : Measure R}
  {c : Changes R} {C p : ℝ} {j i b : ℕ} {x y : Pairs} {G : Set Pairs}
  {τ : Measure Cut} {extra : ℕ → Set (Clock × Clock)} {K err : ℝ}

lemma count_attempts (h : x ∉ t.losses κ c extra p b) {bad : Finset ℕ}
    (hbad : 25 * bad.card ≤ t.indices.card)
    (ha : ∀ j ∈ t.indices, j ∉ bad → x ∈ t.shells j → t.lenses x ∈ extra j →
      t.lenses x ∈ t.trust κ c p b j → x ∈ attempt t κ c p b j) :
    9 * t.indices.card ≤ 10 * (t.indices.filter fun j => x ∈ attempt t κ c p b j).card := by
  let missed := fun E : ℕ → Set Pairs => t.indices.filter fun j => x ∈ E j
  have hit (E : ℕ → Set Pairs) (j : ℕ) (hj : j ∈ t.indices) (h : x ∈ E j) :
      j ∈ missed E := Finset.mem_filter.mpr ⟨hj,h⟩
  let L := missed (fun j => (t.shells j)ᶜ)
  let D := t.indices.filter fun j => x ∈ t.unavailable κ c extra p b j
  let A := t.indices.filter fun j => x ∈ attempt t κ c p b j
  have hL : 100 * L.card ≤ t.indices.card := not_lt.mp fun e => h (.inl e)
  have hD : 100 * D.card ≤ t.indices.card := not_lt.mp fun e => h (.inr e)
  have hs : t.indices ⊆ bad ∪ L ∪ D ∪ A := by
    intro j hj
    by_cases hb : j ∈ bad
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hb))
    by_cases hl : x ∈ t.shells j
    · by_cases hd : t.lenses x ∈ extra j ∩ t.trust κ c p b j
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,ha j hj hb hl hd.1 hd.2⟩)
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,hd⟩))
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (hit (fun i => (t.shells i)ᶜ) j hj hl)))
  have h₀ := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have h₁ := Finset.card_union_le (bad ∪ L) D
  have h₂ := Finset.card_union_le bad L
  change _ ≤ 10 * A.card
  omega

/-- A property of almost every pair holds after almost every change. -/
lemma after [IsProbabilityMeasure τ] [IsProbabilityMeasure κ] {P : Pairs → Prop}
    (hM : t.M.Law) (hc : ChangesAt t.B t.M t.n κ c C)
    (h : ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, P x) :
    ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, ∀ j ∈ t.indices, ∀ᵐ a ∂κ, P (t.change c j x a) := by
  have hm := hM.1
  have ha (j : t.indices) : ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, ∀ᵐ a ∂κ, P (t.change c j x a) := by
    obtain ⟨_,H⟩ := (hc j j.2).1
    have hd := Swap.Trial.change_law (j := j) hM hc j.2 (τ.prod τ)
    exact Measure.ae_ae_of_ae_prod (ae_of_ae_map (Swap.Trial.change_meas hM H.meas).aemeasurable
      ((Measure.absolutelyContinuous_of_le_smul hd).ae_le h))
  filter_upwards [ae_all_iff.2 ha] with x hx j hj
  exact hx ⟨j,hj⟩

lemma create_at [IsProbabilityMeasure κ] [IsProbabilityMeasure τ] {g : ℝ → ℝ}
    (hcmp : Windows.Comparison) (hp : t.B.S.Physical g) (hM : t.M.Law)
    (hg : t.B.Geometry) (hU : t.B.ShellInput t.M) (hl : 1 ≤ t.L) (hu : t.L ≤ 3*t.n)
    (hc : ChangesAt t.B t.M t.n κ c C) (hb : 2 / (2:ℝ)^b ≤ t.B.h)
    (hd : ∀ i ∈ t.indices, t.covers i) (hq : 0 < p)
    (hmatch : MatchAt t κ c extra p err) (herr : 0 ≤ err)
    (hn : 1 ≤ t.n) (hz : t.scale ≠ 0) (he : t.volume = t.scale • τ)
    (hs : t.scale ≤ ENNReal.ofReal (3*(t.n:ℝ)^(11/2:ℝ))) (hk : 0 < K)
    (hfail : MeasurableSet (t.losses κ c extra p b) ∧
      (Ordered.jointLaw τ t.M.μ).real (t.losses κ c extra p b) ≤ K * (t.n:ℝ)^(-19:ℝ))
    {err' : ℝ} (he' : err + 12996 * K * (t.n:ℝ)^(-4:ℝ) ≤ err') :
    Creates t κ c p b err' := by
  have hm := hM.1
  obtain ⟨G,op,laws⟩ := hM.2.2.2.2 t.T
  have law := laws τ inferInstance
  have hf (j : ℕ) (o : Cut × Cut) := laws_at hcmp hM hg hU op laws o j
  have hr := regular_ae hM hc (typical_ae hM hg op law hf hc)
  have hi := Swap.Trial.interior_ae hM hn hz he
  obtain ⟨Z,hZ,hz',h₁⟩ := conull_meas (hi.and (hr.and (after hM hc hr)))
  obtain ⟨V,hV,hv,h₂⟩ := hmatch
  let D := Z ∩ (t.losses κ c extra p b)ᶜ
  have hD : MeasurableSet D := hZ.inter hfail.1.compl
  refine ⟨fun j hj => attempt_meas hM hg hU (hf j ((0,0),(0,0))) hc hj b p,
    V ∩ D,hV.inter hD,?_,?_⟩
  · have hle : Ordered.jointLaw τ t.M.μ Dᶜ ≤ Ordered.jointLaw τ t.M.μ (t.losses κ c extra p b) := by
      apply measure_mono_ae
      filter_upwards [hz'] with x hx hx'
      exact not_not.mp fun h => hx' ⟨hx,h⟩
    have hD' := (ENNReal.toReal_mono (measure_ne_top _ _) hle).trans hfail.2
    have hcost := cost hM (by exact_mod_cast hn) hl hu he hs hk hD'
    rw [compl_inter]
    refine (lintegral_union_le _ _ _).trans ((add_le_add hv hcost).trans ?_)
    rw [← ENNReal.ofReal_add herr (by positivity)]
    exact ENNReal.ofReal_le_ofReal he'
  intro x hx
  obtain ⟨hix,hrx,hrx'⟩ := h₁ x hx.2.1
  obtain ⟨hw,bad,_,hbad,hx'⟩ := h₂ x hx.1
  constructor
  · refine count_attempts hx.2.2 hbad ?_
    intro j hj hbad' hsj hX ht
    obtain ⟨H,_,hH,h⟩ := hx' j hj hbad' hsj hX
    exact candidate hg hU op hc hq (hd j hj) hj hrx hsj ht hH h
  intro j hj ha
  exact preserve_set hcmp hp hM hg hU op (hf j ((0,0),(0,0))) hc hb hd hj hix hrx (hrx' j hj)
    (hw j hj ha.1.1) ha

variable {M : Swap.Space} {B : Swap.Setting}

theorem creation {g : ℝ → ℝ} (hcmp : Windows.Comparison) (hp : B.S.Physical g) (hM : M.Law)
    (hg : B.Geometry) (hU : B.ShellInput M) (hb₀ : 0 < B.b₀)
    (hr : B.ρ ∈ Ioo 0 (1/2)) (hζ : B.ζ ∈ Ioc 0 B.ρ)
    (h : MatchingInput B M) : Creation B M := by
  have hlo := Ordered.slope_pos hr.1
  obtain ⟨ε,hε,hε',hsmall⟩ := Ordered.tolerance (half_pos hlo)
  have hη : ε^200/2 ∈ Ioo (0:ℝ) 1 := by
    have he : ε ^ (200:ℕ) ≤ 1 := pow_le_one₀ hε.le hε'.le
    exact ⟨by positivity,by linarith⟩
  obtain ⟨p,C,K,d,hp',hC,hK,hd,hmatch⟩ := h _ hη
  have hq := hp'.1
  obtain ⟨b,hb,hb',hguard⟩ := Swap.Setting.spacing hg hM hU
    (by positivity : 0 < ε^200/2 / (1+C/(p/2)))
  obtain ⟨L,hL,hshell⟩ := hU.2.2.2.2
  refine ⟨p,C,K+12996*(L+2),min d 4,b,hp',hC,by positivity,by positivity,hb,hb',?_⟩
  have hvol := Exchange.Family.bulk_pos (F := Swap.Trial.cutFamily B.ζ)
    (by exact zero_lt_one) hζ.1 hr.1
  have hcount := tendsto_natCast_atTop_atTop.eventually (Ordered.large_count hr.1 hr.2 b)
  filter_upwards [eventually_ge_atTop 1,hmatch,hshell,hvol,hcount,Swap.Trial.cap_range hb₀,
    Swap.Setting.cover_levels hg hr.2] with n hn hm hs hv hcnt hcap hcov
  obtain ⟨R,m,κ,hκ,c,extra,hc,he,H⟩ := hm
  refine ⟨R,m,κ,hκ,c,hc,?_⟩
  intro l t ha
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hsum : K * (n:ℝ)^(-d) + 12996*(L+2) * (n:ℝ)^(-4:ℝ) ≤
      (K+12996*(L+2)) * (n:ℝ)^(-min d 4) := by
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn'
        (neg_le_neg (min_le_left _ _))) hK.le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn'
        (neg_le_neg (min_le_right _ _))) (by positivity))
  have hz : t.scale ≠ 0 := by rw [Swap.Trial.scale_eq]; exact hv
  obtain ⟨τ,hτ,hv',hv''⟩ := Swap.Trial.normalize (t := t) hn (hζ.2.trans_lt hr.2) hz
  have hfail := Swap.Trial.losses_bound (t := t) (τ := τ) (K := L) hM hg hU hc hcov hq hC
    ⟨hε,hε'⟩ (extra := extra) he (hguard t rfl) hs hn' (hsmall n hn' _ hcnt.2.1) hL
  exact ⟨fun o _ _ hj => Swap.Trial.density (t := t) hM hc o hj,
    create_at (t := t) hcmp hp hM hg hU hcap.1 hcap.2 hc hb' hcov hq (H l ha)
      (by positivity) hn hz hv' hv'' (by positivity) hfail hsum⟩

end TetrominoDeposition.Sh.Upright.Matching

namespace TetrominoDeposition.Sh

/-- J2 for the bar. The paths, the units of the price and J1 as a premise
are not needed, since the proof of J1 gives its laws at every pair of cuts. -/
theorem uprightCreation.{u} : UprightCreation.{u} :=
  fun _ _ hc _ _ _ hM hp hg hb hr hζ _ hU _ h =>
    Upright.Matching.creation hc hp hM hg hU hb hr hζ h

end TetrominoDeposition.Sh
