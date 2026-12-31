/-
Le Chen. I5, Chapter 20. Port of SQ1 Q6f, Chapter 20. The bar certificate, with real
thresholds, adapting Cell.PowerDisjointFinite.cert_replay through finite_bound,
PowerDisjointTarget.PowerDisjoint and PowerDisjointClosure.powerDisjoint. Reuse the original
grid, point separation and product bound.
-/
module

public import TetrominoDeposition.Sh.UprightRate.DisjointBasic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Gain

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

open Cell
open Shells CuttingPlanarity BarTest
open Anchor (pre post axis Span span_pre used step_info)
open Function
open scoped Classical

namespace BK

open Cell.Competition Cell.DisjCert
open Cell.MeetBound (Point HasPoint)

/-- Grid replay of one certificate: for all fine enough meshes, a good field whose
bits accept ask P carries a certificate with the same fold letters on (s, t]. -/
lemma sq_cert_replay {s₁ t₁ s₂ t₂ T s t : Time} {y : ℤ} {z : ℝ}
    (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂) (hT₁ : t₁ ≤ T) (hT₂ : t₂ ≤ T) (htT : t ≤ T)
    (hsE : s ∈ endPts s₁ t₁ s₂ t₂ T) (htE : t ∈ endPts s₁ t₁ s₂ t₂ T)
    (hst : s ≤ t) {n : Counts} (hn : good n) {b : Bits} {S : Finset Key}
    (hC : PaidCert n b y s t z S) :
    ∀ᶠ k in atTop, ∀ n' b', good n' →
      Accepts true (ask (pset n b t S) s₁ t₁ s₂ t₂ T k) (gBits s₁ t₁ s₂ t₂ T k n' b') →
        ∃ S' : Finset Key, PaidCert n' b' y s t z S' := by
  obtain ⟨hO, L, hL, hp, hz⟩ := hC
  let P : Set Point := pset n b t S
  have hPfin : P.Finite := Finset.finite_toSet _
  have hP0 : ∀ p ∈ P, p.2 ∈ Ioc 0 T := by
    intro p hp'
    obtain ⟨a, haS, rfl⟩ := mem_pset hp'
    have hk := key_point (b := b) hn (hO a haS)
    exact ⟨lt_of_le_of_lt bot_le hk.1, hk.2.1.trans htT⟩
  by_cases hSe : S = ∅
  · subst hSe
    have hLnil : L = [] := by
      cases L with
      | nil => rfl
      | cons a l => have h1 := hL a; simp_all
    have hz0 : (z : ℝ) ≤ 0 := by
      simpa [hLnil, Competition.letters, initialLine] using hz
    refine Filter.Eventually.of_forall fun k n' b' _ _ =>
      ⟨∅, ?_, [], by simp, by simp, ?_⟩
    · intro a' ha'
      simp at ha'
    · simpa [Competition.letters, initialLine] using hz0
  · classical
    have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hSe
    have hstlt : s < t := by
      rcases lt_or_eq_of_le hst with h | rfl
      · exact h
      · obtain ⟨a₀, ha₀⟩ := hSne
        have ho := hO a₀ ha₀
        simp only [ObsIn] at ho
        omega
    filter_upwards [gFits_eventually h₁ h₂ hT₁ hT₂ hPfin hP0, eventually_gt_atTop 0] with k hf hk0
    intro n' b' hn' ha
    have hc2 : 2 ≤ c s₁ t₁ s₂ t₂ T k :=
      Finset.one_lt_card.mpr ⟨s, mem_S_pts_end hsE k, t, mem_S_pts_end htE k, hstlt.ne⟩
    have : Nonempty (GIndex s₁ t₁ s₂ t₂ T k) :=
      ⟨(⟨(0 : ℤ), Finset.mem_Icc.mpr (by omega)⟩, false, ⟨0, by omega⟩)⟩
    have hidx_ex : ∀ a ∈ S, ∃ i : GIndex s₁ t₁ s₂ t₂ T k,
        (gindex i).1 = (a.1, b a) ∧ (pmap n b t a).2 ∈ gBin i := by
      intro a haS
      exact hf.1 (pmap n b t a) (pmap_mem haS)
    choose! idx hidx using hidx_ex
    have hUsed : ∀ a ∈ S, Used P (idx a) := by
      intro a haS
      refine ⟨(pmap n b t a).2, (hidx a haS).2, ?_⟩
      have heq : ((gindex (idx a)).1, (pmap n b t a).2) = pmap n b t a :=
        Prod.ext (hidx a haS).1 rfl
      rw [heq]
      exact pmap_mem haS
    have hbin_ex : ∀ a ∈ S, ∃ u : Time, u ∈ gBin (idx a) ∧ HasPoint n' b' (a.1, b a) u := by
      intro a haS
      have hbit : gBits s₁ t₁ s₂ t₂ T k n' b' (idx a) = true :=
        (ask_iff _).mp ha (idx a) (hUsed a haS)
      obtain ⟨u, hub, huhas⟩ := (gBits_iff hn' (idx a)).mp hbit
      exact ⟨u, hub, by rw [(hidx a haS).1] at huhas; exact huhas⟩
    choose! u hu using hbin_ex
    have hu_win : ∀ a ∈ S, u a ∈ Ioc s t := by
      intro a haS
      have hkp := key_point (b := b) hn (hO a haS)
      have hsub := gBin_subset_Ioc hsE htE (show (pmap n b t a).2 ∈ Ioc s t from ⟨hkp.1, hkp.2.1⟩)
        (hidx a haS).2
      exact hsub (hu a haS).1
    let φ : Key → Key := fun a => (a.1, leftLim (n' a.1) (u a))
    have hφstamp : ∀ a ∈ S, stamp n' t (φ a) = u a ∧
        leftLim (n' a.1) (u a) < n' a.1 t := by
      intro a haS
      have hr : ring n' a.1 (u a) := (hu a haS).2.1
      have har := arrival_of_ring hn'.1 hr (hu_win a haS).2
      exact ⟨har.2, har.1⟩
    refine ⟨(L.map φ).toFinset, ?_, L.map φ, fun a => List.mem_toFinset.symm, ?_, ?_⟩
    · intro a' ha'
      obtain ⟨a, haL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha')
      have haS := (hL a).mp haL
      refine ⟨(hn'.1 a.1).2.1.le_leftLim (hu_win a haS).1, ?_⟩
      exact (hφstamp a haS).2
    · apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ hp
      intro a a' _haL _haL' hlt
      have haS := (hL a).mp _haL
      have haS' := (hL a').mp _haL'
      have hpt : (pmap n b t a').2 < (pmap n b t a).2 := hlt
      have hsep := hf.2 (pmap n b t a') (pmap_mem haS') (pmap n b t a) (pmap_mem haS) hpt
      have e1 : u a' ≤ (pmap n b t a').2 + mesh 0 T k :=
        gnear hk0 h₁ h₂ hT₁ hT₂ (hidx a' haS').2 (hu a' haS').1
      have e3 : (pmap n b t a).2 ≤ u a + mesh 0 T k :=
        gnear hk0 h₁ h₂ hT₁ hT₂ (hu a haS).1 (hidx a haS).2
      have hA : u a' + mesh 0 T k < (pmap n b t a).2 :=
        (add_le_add e1 le_rfl).trans_lt hsep
      have hB : u a' + mesh 0 T k < u a + mesh 0 T k := hA.trans_le e3
      have hua : u a' < u a := lt_of_add_lt_add_right hB
      change stamp n' t (φ a') < stamp n' t (φ a)
      rw [(hφstamp a' haS').1, (hφstamp a haS).1]
      exact hua
    · simpa [Competition.letters,φ,full,Function.comp_def] using hz

/-- Bit vectors forcing the flat-height threshold at every good realization of the bits. -/
def sq_Marginal (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) (y : ℤ) (s t : Time) (z : ℝ) :
    Set (GIndex s₁ t₁ s₂ t₂ T k → Bool) :=
  {x | ∀ n b, good n → gBits s₁ t₁ s₂ t₂ T k n b = x → (z : ℝ) ≤ PaidScore n b s t y}

def sq_posMarg (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) (y₁ : ℤ) (z₁ : ℝ) (y₂ : ℤ) (z₂ : ℝ) (j : Bool) :
    Set (GIndex s₁ t₁ s₂ t₂ T k → Bool) :=
  if j then sq_Marginal s₁ t₁ s₂ t₂ T k y₁ s₁ t₁ z₁ else sq_Marginal s₁ t₁ s₂ t₂ T k y₂ s₂ t₂ z₂

def sq_family (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) (y₁ : ℤ) (z₁ : ℝ) (y₂ : ℤ) (z₂ : ℝ) :
    Set (Bool → GTest s₁ t₁ s₂ t₂ T k) :=
  {c | Separate c ∧ ∀ j x, Accepts true (c j) x → x ∈ sq_posMarg s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂ j}

def sq_joint (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) (y₁ : ℤ) (z₁ : ℝ) (y₂ : ℤ) (z₂ : ℝ) :
    Set (GIndex s₁ t₁ s₂ t₂ T k → Bool) :=
  {x | Succeeds true (sq_family s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂) (fun _ => x)}

/-- On good clocks a pair of disjoint certificates eventually lands in sq_joint k. -/
lemma sq_eventually_joint {s₁ t₁ s₂ t₂ T : Time} (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂)
    (hT₁ : t₁ ≤ T) (hT₂ : t₂ ≤ T) (y₁ : ℤ) (z₁ : ℝ) (y₂ : ℤ) (z₂ : ℝ)
    {n : Counts} (hn : good n) {b : Bits}
    {S₁ S₂ : Finset Key} (hC₁ : PaidCert n b y₁ s₁ t₁ z₁ S₁) (hC₂ : PaidCert n b y₂ s₂ t₂ z₂ S₂)
    (hdS : Disjoint S₁ S₂) :
    ∀ᶠ k in atTop, gBits s₁ t₁ s₂ t₂ T k n b ∈ sq_joint s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂ := by
  let P₁ : Set Point := pset n b t₁ S₁
  let P₂ : Set Point := pset n b t₂ S₂
  have hP₁fin : P₁.Finite := Finset.finite_toSet _
  have hP₂fin : P₂.Finite := Finset.finite_toSet _
  have hP₁0 : ∀ p ∈ P₁, p.2 ∈ Ioc 0 T := by
    intro p hp'
    obtain ⟨a, haS, rfl⟩ := mem_pset hp'
    have hk := key_point (b := b) hn (hC₁.1 a haS)
    exact ⟨lt_of_le_of_lt bot_le hk.1, hk.2.1.trans hT₁⟩
  have hP₂0 : ∀ p ∈ P₂, p.2 ∈ Ioc 0 T := by
    intro p hp'
    obtain ⟨a, haS, rfl⟩ := mem_pset hp'
    have hk := key_point (b := b) hn (hC₂.1 a haS)
    exact ⟨lt_of_le_of_lt bot_le hk.1, hk.2.1.trans hT₂⟩
  have hdisjP : Disjoint P₁ P₂ := pset_disjoint hn hC₁.1 hC₂.1 hdS
  have hr₁ := sq_cert_replay h₁ h₂ hT₁ hT₂ hT₁ (by simp [endPts]) (by simp [endPts]) h₁ hn hC₁
  have hr₂ := sq_cert_replay h₁ h₂ hT₁ hT₂ hT₂ (by simp [endPts]) (by simp [endPts]) h₂ hn hC₂
  filter_upwards [gFits_eventually h₁ h₂ hT₁ hT₂ hP₁fin hP₁0,
    gFits_eventually h₁ h₂ hT₁ hT₂ hP₂fin hP₂0,
    gFits_eventually h₁ h₂ hT₁ hT₂ (hP₁fin.union hP₂fin)
      (fun p hp => hp.elim (hP₁0 p) (hP₂0 p)),
    eventually_gt_atTop 0, hr₁, hr₂] with k hf₁ hf₂ hfB hk0 hk_replay₁ hk_replay₂
  let c : Bool → GTest s₁ t₁ s₂ t₂ T k := fun j =>
    if j then ask P₁ s₁ t₁ s₂ t₂ T k else ask P₂ s₁ t₁ s₂ t₂ T k
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · exact separate_ask hk0 h₁ h₂ hT₁ hT₂ hfB hdisjP
  · intro j x hax
    cases j
    · show x ∈ sq_Marginal s₁ t₁ s₂ t₂ T k y₂ s₂ t₂ z₂
      intro n' b' hn' hxbits
      have hax' : Accepts true (ask P₂ s₁ t₁ s₂ t₂ T k) (gBits s₁ t₁ s₂ t₂ T k n' b') := by
        rw [hxbits]
        exact hax
      obtain ⟨S', hS'⟩ := hk_replay₂ n' b' hn' hax'
      exact cert_paid hn' h₂ hS'
    · show x ∈ sq_Marginal s₁ t₁ s₂ t₂ T k y₁ s₁ t₁ z₁
      intro n' b' hn' hxbits
      have hax' : Accepts true (ask P₁ s₁ t₁ s₂ t₂ T k) (gBits s₁ t₁ s₂ t₂ T k n' b') := by
        rw [hxbits]
        exact hax
      obtain ⟨S', hS'⟩ := hk_replay₁ n' b' hn' hax'
      exact cert_paid hn' h₁ hS'
  · intro j
    cases j
    · exact accepts_of_points hn (fun p hp' => by
        obtain ⟨a, haS, rfl⟩ := mem_pset hp'
        exact (key_point (b := b) hn (hC₂.1 a haS)).2.2)
    · exact accepts_of_points hn (fun p hp' => by
        obtain ⟨a, haS, rfl⟩ := mem_pset hp'
        exact (key_point (b := b) hn (hC₁.1 a haS)).2.2)

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- Finite outer-measure product bound at each grid level k (every subset of a
finite bit cube is measurable). -/
lemma sq_finite_bound (hc : MarkedClocks α P N B) (s₁ t₁ s₂ t₂ T : Time) (k : ℕ)
    (y₁ : ℤ) (z₁ : ℝ) (y₂ : ℤ) (z₂ : ℝ) :
    P (gSample s₁ t₁ s₂ t₂ T k N B ⁻¹' sq_joint s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂) ≤
      P {ω : Ω | (z₁ : ℝ) ≤ PaidScore (N ω) (B ω) s₁ t₁ y₁} *
      P {ω : Ω | (z₂ : ℝ) ≤ PaidScore (N ω) (B ω) s₂ t₂ y₂} := by
  let X := gSample s₁ t₁ s₂ t₂ T k N B
  have hm : Measurable X := gSample_meas hc s₁ t₁ s₂ t₂ T k
  let μ := fun i => P.map (fun ω => X ω i)
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff ((measurable_pi_apply i).comp hm).aemeasurable).mpr
      inferInstance
  have he : P.map X = Measure.pi μ :=
    (gSample_indep hc s₁ t₁ s₂ t₂ T k).map_fun_eq_pi_map (fun _ => hm.eval.aemeasurable)
  have law (D : Set (GIndex s₁ t₁ s₂ t₂ T k → Bool)) :
      P (X ⁻¹' D) = (Measure.pi μ) D := by
    rw [← he, Measure.map_apply hm (to_countable _).measurableSet]
  have hnull : P {ω : Ω | ¬ good (N ω)} = 0 := ae_iff.mp (depth_and_good hc.1).2
  have boundM (y : ℤ) (s t : Time) (z : ℝ) :
      (Measure.pi μ) (sq_Marginal s₁ t₁ s₂ t₂ T k y s t z) ≤
        P {ω : Ω | (z : ℝ) ≤ PaidScore (N ω) (B ω) s t y} := by
    rw [← law]
    have hsub : X ⁻¹' sq_Marginal s₁ t₁ s₂ t₂ T k y s t z ⊆
        {ω : Ω | (z : ℝ) ≤ PaidScore (N ω) (B ω) s t y} ∪ {ω : Ω | ¬ good (N ω)} := by
      intro ω hω
      by_cases hn : good (N ω)
      · left
        exact hω (N ω) (B ω) hn rfl
      · exact .inr hn
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
    rw [hnull, add_zero]
  have hb := (certificateComparison (GIndex s₁ t₁ s₂ t₂ T k) Bool (fun _ => Bool) μ true
    (sq_family s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂) (fun _ h => h.1)).2.1
    (fun j => sq_posMarg s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂ j) (fun c h j x hx => h.2 j x hx)
  rw [Fintype.prod_bool] at hb
  change P (X ⁻¹' sq_joint s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂) ≤ _
  rw [law]
  refine hb.trans ?_
  change (Measure.pi μ) (sq_posMarg s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂ true) *
      (Measure.pi μ) (sq_posMarg s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂ false) ≤ _
  exact mul_le_mul' (boundM y₁ s₁ t₁ z₁) (boundM y₂ s₂ t₂ z₂)

def PaidDisjoint : Prop :=
  ∀ (α : unitInterval), 0 < (α : ℝ) →
    ∀ (y₁ y₂ : ℤ) (s₁ t₁ s₂ t₂ : Time), s₁ ≤ t₁ → s₂ ≤ t₂ →
    ∀ (z₁ z₂ : ℝ),
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        P {ω : Ω | ∃ (S₁ S₂ : Finset Key),
            Disjoint S₁ S₂ ∧
            PaidCert (N ω) (B ω) y₁ s₁ t₁ z₁ S₁ ∧
            PaidCert (N ω) (B ω) y₂ s₂ t₂ z₂ S₂} ≤
          P {ω : Ω | (z₁ : ℝ) ≤ PaidScore (N ω) (B ω) s₁ t₁ y₁} *
          P {ω : Ω | (z₂ : ℝ) ≤ PaidScore (N ω) (B ω) s₂ t₂ y₂}

theorem paidDisjoint : PaidDisjoint := by
  intro α _ y₁ y₂ s₁ t₁ s₂ t₂ hs₁ hs₂ z₁ z₂ Ω _ P _ N B hc
  let T : Time := max t₁ t₂
  let D : ℕ → Set Ω := fun k =>
    gSample s₁ t₁ s₂ t₂ T k N B ⁻¹' sq_joint s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂
  have hDmeas : ∀ m, MeasurableSet (D m) := fun m =>
    (gSample_meas hc s₁ t₁ s₂ t₂ T m) (to_countable _).measurableSet
  have hbound : ∀ m, P (D m) ≤
      P {ω : Ω | (z₁ : ℝ) ≤ PaidScore (N ω) (B ω) s₁ t₁ y₁} *
      P {ω : Ω | (z₂ : ℝ) ≤ PaidScore (N ω) (B ω) s₂ t₂ y₂} :=
    fun m => sq_finite_bound hc s₁ t₁ s₂ t₂ T m y₁ z₁ y₂ z₂
  let Lset : Set Ω := {ω : Ω | ∃ (S₁ S₂ : Finset Key),
    Disjoint S₁ S₂ ∧ PaidCert (N ω) (B ω) y₁ s₁ t₁ z₁ S₁ ∧
      PaidCert (N ω) (B ω) y₂ s₂ t₂ z₂ S₂}
  let N₀ : Set Ω := {ω : Ω | ¬ good (N ω)}
  have hN₀ : P N₀ = 0 := ae_iff.mp (depth_and_good hc.1).2
  have hsub : Lset ⊆ {ω : Ω | ∀ᶠ k in atTop, ω ∈ D k} ∪ N₀ := by
    intro ω hω
    by_cases hn : good (N ω)
    · left
      obtain ⟨S₁, S₂, hd, hC₁, hC₂⟩ := hω
      have hev := sq_eventually_joint hs₁ hs₂ (le_max_left t₁ t₂) (le_max_right t₁ t₂)
        y₁ z₁ y₂ z₂ hn hC₁ hC₂ hd
      filter_upwards [hev] with k hk
      exact hk
    · exact .inr hn
  have hE : P {ω : Ω | ∀ᶠ k in atTop, ω ∈ D k} ≤ _ :=
    outer_le_of_eventually P _ D _ hDmeas hbound Subset.rfl
  change P Lset ≤ _
  calc P Lset ≤ P ({ω : Ω | ∀ᶠ k in atTop, ω ∈ D k} ∪ N₀) := measure_mono hsub
    _ ≤ P {ω : Ω | ∀ᶠ k in atTop, ω ∈ D k} + P N₀ := measure_union_le _ _
    _ = P {ω : Ω | ∀ᶠ k in atTop, ω ∈ D k} := by rw [show P N₀ = 0 from hN₀, add_zero]
    _ ≤ _ := hE

end BK

end TetrominoDeposition.Sh.Upright.Gain
