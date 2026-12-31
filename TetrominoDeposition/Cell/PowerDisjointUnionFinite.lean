/-
Finite-grid product bounds for a union of window score tests (A6 disjoint occurrence): BK
certificateComparison on a common endpoint-aligned grid whose breakpoints E cover the
endpoints of finitely many windows. Real thresholds and arbitrary deterministic initial
profiles w.h; no measurability hypothesis on the union events (outer measure only).
PowerDisjointUnionTarget untouched.
-/
module

public import TetrominoDeposition.Cell.PowerDisjointUnionGrid
public import TetrominoDeposition.Cell.PowerDisjointBasic
public import TetrominoDeposition.Cell.CertificateClosure
public import TetrominoDeposition.Cell.PowerDisjointUnionTarget
import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

universe u

namespace UGrid

open DisjCert
open MeetBound (Point HasPoint Site)

/-- Launch key a of counts n at horizon t mapped to (site, bit-mark) and timestamp. -/
def pmap (n : Counts) (b : Bits) (t : Time) (a : Key) : Point :=
  ((a.1, b a), stamp n t a)

/-- Point set of a finite key set. -/
def pset (n : Counts) (b : Bits) (t : Time) (S : Finset Key) : Set Point :=
  ↑(S.image (pmap n b t))

lemma pmap_mem {n : Counts} {b : Bits} {t : Time} {S : Finset Key} {a : Key} (ha : a ∈ S) :
    pmap n b t a ∈ pset n b t S :=
  Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha)

lemma mem_pset {n : Counts} {b : Bits} {t : Time} {S : Finset Key} {p : Point}
    (hp : p ∈ pset n b t S) : ∃ a ∈ S, pmap n b t a = p := by
  obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  exact ⟨a, ha, heq⟩

lemma key_point {n : Counts} (hn : good n) {b : Bits} {s t : Time} {a : Key}
    (ha : ObsIn n s t a) :
    s < stamp n t a ∧ stamp n t a ≤ t ∧ HasPoint n b (a.1, b a) (stamp n t a) := by
  have har := arrival_spec hn.1 ha.2
  refine ⟨before_arrival hn.1 ha.2 ha.1, arrival_horizon n a.1 t a.2, har.1, ?_⟩
  have hl : leftLim (n a.1) (stamp n t a) = a.2 := har.2
  rw [hl]

/-- Point sets of disjoint key sets with ObsIn bounds are disjoint (on good clocks). -/
lemma pset_disjoint {n : Counts} (hn : good n) {b : Bits} {s₁ t₁ s₂ t₂ : Time}
    {S₁ S₂ : Finset Key} (hO₁ : ∀ a ∈ S₁, ObsIn n s₁ t₁ a)
    (hO₂ : ∀ a ∈ S₂, ObsIn n s₂ t₂ a) (hd : Disjoint S₁ S₂) :
    Disjoint (pset n b t₁ S₁) (pset n b t₂ S₂) := by
  apply Set.disjoint_left.mpr
  intro p hp₁ hp₂
  obtain ⟨a, ha₁, e₁⟩ := mem_pset hp₁
  obtain ⟨c, hc₂, e₂⟩ := mem_pset hp₂
  have e : pmap n b t₁ a = pmap n b t₂ c := e₁.trans e₂.symm
  have h1 : a.1 = c.1 := congrArg (fun q : Point => q.1.1) e
  have h2 : stamp n t₁ a = stamp n t₂ c := congrArg Prod.snd e
  have l1 : leftLim (n a.1) (stamp n t₁ a) = a.2 := (arrival_spec hn.1 (hO₁ a ha₁).2).2
  have l2 : leftLim (n c.1) (stamp n t₂ c) = c.2 := (arrival_spec hn.1 (hO₂ c hc₂).2).2
  have l2' : leftLim (n a.1) (stamp n t₂ c) = c.2 := by rw [h1]; exact l2
  have e2 : a.2 = c.2 := l1.symm.trans ((congrArg (leftLim (n a.1)) h2).trans l2')
  have hac : a = c := Prod.ext h1 e2
  subst hac
  exact Finset.disjoint_left.mp hd ha₁ hc₂

lemma cert_le_score_gen {n : Counts} (hn : good n) {w : WinSpec} {b : Bits} {S : Finset Key}
    (h : WinCert n b w S) : w.z ≤ WinScore n b w := by
  obtain ⟨hO, L, hL, hp, hz⟩ := h
  obtain ⟨Λ, hΛ, hS⟩ := ((fold_flow hn w.hs w.y).and (eventually_ge_atTop (S.image Prod.fst))).exists
  obtain ⟨J, hJ, _⟩ := ((wordDuality.2 n hn w.s w.t w.hs).1 Λ).2.1
  have sub : L.Sublist J := sublist_of_pairwise hp hJ.2 fun k hk =>
    (hJ.1 k).mpr ⟨hS (Finset.mem_image_of_mem _ ((hL k).mp hk)), hO k ((hL k).mp hk)⟩
  rw [WinScore, ← hΛ J hJ b]
  exact hz.trans (Competition.subword_row (sub.map _) w.h w.y)

/-- Coordinate i is used by point set P if P has a point of matching tag in bin i. -/
def Used (P : Set Point) {E : Finset Time} {T : Time} {k : ℕ} (i : GIndex E T k) : Prop :=
  ∃ u ∈ gBin i, ((gindex i).1, u) ∈ P

abbrev GTest (E : Finset Time) (T : Time) (k : ℕ) :=
  Certificate (fun _ : GIndex E T k => Bool)

open scoped Classical in
def ask (P : Set Point) (E : Finset Time) (T : Time) (k : ℕ) : GTest E T k :=
  fun i => if Used P i then some true else none

lemma ask_iff {P : Set Point} {E : Finset Time} {T : Time} {k : ℕ}
    (x : GIndex E T k → Bool) :
    Accepts true (ask P E T k) x ↔ ∀ i, Used P i → x i = true := by
  classical
  constructor
  · intro h i hi
    have hh : true ≤ x i := by simpa using h i true (by simp [ask, hi])
    exact le_antisymm (by cases x i <;> decide) hh
  · intro h i u hu
    by_cases hi : Used P i
    · simp [h i hi]
    · simp [ask, hi] at hu

lemma accepts_of_points {E : Finset Time} {T : Time} {k : ℕ} {n : Counts} {b : Bits} {P : Set Point}
    (hn : good n) (hP : ∀ p ∈ P, HasPoint n b p.1 p.2) :
    Accepts true (ask P E T k) (gBits E T k n b) := by
  apply (ask_iff _).mpr
  rintro i ⟨u, hu, hmem⟩
  have hh : HasPoint n b (gindex i).1 u := hP _ hmem
  exact (gBits_iff hn i).mpr ⟨u, hu, hh⟩

/-- Disjoint point sets separated by gFits occupy disjoint coordinates. -/
lemma separate_used {E : Finset Time} {T : Time} {k : ℕ} (hk : 0 < k) (hT : ∀ v ∈ E, v ≤ T) {P₁ P₂ : Set Point}
    (hf : gFits E T k (P₁ ∪ P₂)) (hd : Disjoint P₁ P₂)
    (i : GIndex E T k) (hs : Used P₁ i) (hu : Used P₂ i) : False := by
  obtain ⟨u, hu', h₁'⟩ := hs
  obtain ⟨v, hv', h₂'⟩ := hu
  rcases lt_trichotomy u v with h | rfl | h
  · have he := hf.2 _ (.inl h₁') _ (.inr h₂') h
    have hnear := gnear hk hT hu' hv'
    exact he.not_ge ((hnear.trans (le_add_of_nonneg_right bot_le)))
  · exact Set.disjoint_left.mp hd h₁' h₂'
  · have he := hf.2 _ (.inr h₂') _ (.inl h₁') h
    have hnear := gnear hk hT hv' hu'
    exact he.not_ge ((hnear.trans (le_add_of_nonneg_right bot_le)))

lemma separate_ask {E : Finset Time} {T : Time} {k : ℕ} (hk : 0 < k) (hT : ∀ v ∈ E, v ≤ T) {P₁ P₂ : Set Point}
    (hf : gFits E T k (P₁ ∪ P₂)) (hd : Disjoint P₁ P₂) :
    Separate (fun j : Bool => if j then ask P₁ E T k else ask P₂ E T k) := by
  intro i j l hj hl
  cases j <;> cases l
  · rfl
  · change (ask P₂ E T k) i ≠ none at hj
    change (ask P₁ E T k) i ≠ none at hl
    have hu2 : Used P₂ i := by
      by_contra h
      simp [ask, h] at hj
    have hu1 : Used P₁ i := by
      by_contra h
      simp [ask, h] at hl
    exact (separate_used hk hT hf hd i hu1 hu2).elim
  · change (ask P₁ E T k) i ≠ none at hj
    change (ask P₂ E T k) i ≠ none at hl
    have hu1 : Used P₁ i := by
      by_contra h
      simp [ask, h] at hj
    have hu2 : Used P₂ i := by
      by_contra h
      simp [ask, h] at hl
    exact (separate_used hk hT hf hd i hu1 hu2).elim
  · rfl

/-- Grid replay of one certificate (general profile w.h and real threshold w.z). -/
lemma cert_replay {E : Finset Time} {T : Time} (hT : ∀ v ∈ E, v ≤ T)
    {w : WinSpec} (hsE : w.s ∈ endPts E T) (htE : w.t ∈ endPts E T)
    {n : Counts} (hn : good n) {b : Bits} {S : Finset Key}
    (hC : WinCert n b w S) :
    ∀ᶠ k in atTop, ∀ n' b', good n' →
      Accepts true (ask (pset n b w.t S) E T k) (gBits E T k n' b') →
        ∃ S' : Finset Key, WinCert n' b' w S' := by
  obtain ⟨hO, L, hL, hp, hz⟩ := hC
  have hst : w.s ≤ w.t := w.hs
  let P : Set Point := pset n b w.t S
  have hPfin : P.Finite := Finset.finite_toSet _
  have htT : w.t ≤ T := endPts_le_T hT htE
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
    have hz0 : w.z ≤ w.h w.y := by
      simpa [hLnil, Competition.letters] using hz
    refine Filter.Eventually.of_forall fun k n' b' _ _ =>
      ⟨∅, ?_, [], by simp, by simp, ?_⟩
    · intro a' ha'
      simp at ha'
    · simpa [Competition.letters] using hz0
  · classical
    have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hSe
    have hstlt : w.s < w.t := by
      rcases lt_or_eq_of_le hst with h | heq
      · exact h
      · exfalso
        obtain ⟨a₀, ha₀⟩ := hSne
        have ho := hO a₀ ha₀
        simp only [ObsIn] at ho
        rw [← heq] at ho
        omega
    filter_upwards [gFits_eventually hT hPfin hP0, eventually_gt_atTop 0] with k hf hk0
    intro n' b' hn' ha
    have hc2 : 2 ≤ c E T k :=
      Finset.one_lt_card.mpr ⟨w.s, mem_S_pts_end hsE k, w.t, mem_S_pts_end htE k, hstlt.ne⟩
    have : Nonempty (GIndex E T k) :=
      ⟨(⟨(0 : ℤ), Finset.mem_Icc.mpr (by omega)⟩, false, ⟨0, by omega⟩)⟩
    have hidx_ex : ∀ a ∈ S, ∃ i : GIndex E T k,
        (gindex i).1 = (a.1, b a) ∧ (pmap n b w.t a).2 ∈ gBin i := by
      intro a haS
      exact hf.1 (pmap n b w.t a) (pmap_mem haS)
    choose! idx hidx using hidx_ex
    have hUsed : ∀ a ∈ S, Used P (idx a) := by
      intro a haS
      refine ⟨(pmap n b w.t a).2, (hidx a haS).2, ?_⟩
      have heq : ((gindex (idx a)).1, (pmap n b w.t a).2) = pmap n b w.t a :=
        Prod.ext (hidx a haS).1 rfl
      rw [heq]
      exact pmap_mem haS
    have hbin_ex : ∀ a ∈ S, ∃ u : Time, u ∈ gBin (idx a) ∧ HasPoint n' b' (a.1, b a) u := by
      intro a haS
      have hbit : gBits E T k n' b' (idx a) = true :=
        (ask_iff _).mp ha (idx a) (hUsed a haS)
      obtain ⟨u, hub, huhas⟩ := (gBits_iff hn' (idx a)).mp hbit
      exact ⟨u, hub, by rw [(hidx a haS).1] at huhas; exact huhas⟩
    choose! u hu using hbin_ex
    have hu_win : ∀ a ∈ S, u a ∈ Ioc w.s w.t := by
      intro a haS
      have hkp := key_point (b := b) hn (hO a haS)
      have hsub := gBin_subset_Ioc hsE htE (show (pmap n b w.t a).2 ∈ Ioc w.s w.t from ⟨hkp.1, hkp.2.1⟩)
        (hidx a haS).2
      exact hsub (hu a haS).1
    let φ : Key → Key := fun a => (a.1, leftLim (n' a.1) (u a))
    have hφstamp : ∀ a ∈ S, stamp n' w.t (φ a) = u a ∧
        leftLim (n' a.1) (u a) < n' a.1 w.t := by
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
      have hpt : (pmap n b w.t a').2 < (pmap n b w.t a).2 := hlt
      have hsep := hf.2 (pmap n b w.t a') (pmap_mem haS') (pmap n b w.t a) (pmap_mem haS) hpt
      have e1 : u a' ≤ (pmap n b w.t a').2 + mesh 0 T k :=
        gnear hk0 hT (hidx a' haS').2 (hu a' haS').1
      have e3 : (pmap n b w.t a).2 ≤ u a + mesh 0 T k :=
        gnear hk0 hT (hu a haS).1 (hidx a haS).2
      have hA : u a' + mesh 0 T k < (pmap n b w.t a).2 :=
        (add_le_add e1 le_rfl).trans_lt hsep
      have hB : u a' + mesh 0 T k < u a + mesh 0 T k := hA.trans_le e3
      have hua : u a' < u a := lt_of_add_lt_add_right hB
      change stamp n' w.t (φ a') < stamp n' w.t (φ a)
      rw [(hφstamp a' haS').1, (hφstamp a haS).1]
      exact hua
    · have hletters : Competition.letters b' (L.map φ) = Competition.letters b L := by
        simp only [Competition.letters]
        rw [List.map_map]
        apply List.map_congr_left
        intro a haL
        have haS := (hL a).mp haL
        apply Prod.ext
        · rfl
        · exact (hu a haS).2.2
      change (w.z : ℝ) ≤ (Competition.letters b' (L.map φ)).foldr Competition.readRow w.h w.y
      rw [hletters]
      exact hz

/-- Bit vectors forcing at least one window score of family F on good clocks. -/
def Marginal (E : Finset Time) (T : Time) (k : ℕ) (F : Set WinSpec) :
    Set (GIndex E T k → Bool) :=
  {x | ∀ n b, good n → gBits E T k n b = x → ∃ w ∈ F, w.z ≤ WinScore n b w}

def posMarg (E : Finset Time) (T : Time) (k : ℕ) (F₁ F₂ : Set WinSpec) (j : Bool) :
    Set (GIndex E T k → Bool) :=
  if j then Marginal E T k F₁ else Marginal E T k F₂

def family (E : Finset Time) (T : Time) (k : ℕ) (F₁ F₂ : Set WinSpec) :
    Set (Bool → GTest E T k) :=
  {c | Separate c ∧ ∀ j x, Accepts true (c j) x → x ∈ posMarg E T k F₁ F₂ j}

def joint (E : Finset Time) (T : Time) (k : ℕ) (F₁ F₂ : Set WinSpec) :
    Set (GIndex E T k → Bool) :=
  {x | Succeeds true (family E T k F₁ F₂) (fun _ => x)}

/-- On good clocks a pair of disjoint certificates for some w₁ ∈ F₁, w₂ ∈ F₂ lands
eventually in joint E T k F₁ F₂, provided their endpoints are grid endpoints. -/
lemma eventually_joint {E : Finset Time} {T : Time} (hT : ∀ v ∈ E, v ≤ T)
    {F₁ F₂ : Set WinSpec} {w₁ w₂ : WinSpec} (hw₁ : w₁ ∈ F₁) (hw₂ : w₂ ∈ F₂)
    (hsE₁ : w₁.s ∈ endPts E T) (htE₁ : w₁.t ∈ endPts E T)
    (hsE₂ : w₂.s ∈ endPts E T) (htE₂ : w₂.t ∈ endPts E T)
    {n : Counts} (hn : good n) {b : Bits} {S₁ S₂ : Finset Key}
    (hC₁ : WinCert n b w₁ S₁) (hC₂ : WinCert n b w₂ S₂)
    (hdS : Disjoint S₁ S₂) :
    ∀ᶠ k in atTop, gBits E T k n b ∈ joint E T k F₁ F₂ := by
  let P₁ : Set Point := pset n b w₁.t S₁
  let P₂ : Set Point := pset n b w₂.t S₂
  have hP₁fin : P₁.Finite := Finset.finite_toSet _
  have hP₂fin : P₂.Finite := Finset.finite_toSet _
  have hP₁0 : ∀ p ∈ P₁, p.2 ∈ Ioc 0 T := by
    intro p hp'
    obtain ⟨a, haS, rfl⟩ := mem_pset hp'
    have hk := key_point (b := b) hn (hC₁.1 a haS)
    exact ⟨lt_of_le_of_lt bot_le hk.1, hk.2.1.trans (endPts_le_T hT htE₁)⟩
  have hP₂0 : ∀ p ∈ P₂, p.2 ∈ Ioc 0 T := by
    intro p hp'
    obtain ⟨a, haS, rfl⟩ := mem_pset hp'
    have hk := key_point (b := b) hn (hC₂.1 a haS)
    exact ⟨lt_of_le_of_lt bot_le hk.1, hk.2.1.trans (endPts_le_T hT htE₂)⟩
  have hdisjP : Disjoint P₁ P₂ := pset_disjoint hn hC₁.1 hC₂.1 hdS
  have hr₁ := cert_replay hT hsE₁ htE₁ hn hC₁
  have hr₂ := cert_replay hT hsE₂ htE₂ hn hC₂
  filter_upwards [gFits_eventually hT hP₁fin hP₁0,
    gFits_eventually hT hP₂fin hP₂0,
    gFits_eventually hT (hP₁fin.union hP₂fin)
      (fun p hp => hp.elim (hP₁0 p) (hP₂0 p)),
    eventually_gt_atTop 0, hr₁, hr₂] with k hf₁ hf₂ hfB hk0 hk_replay₁ hk_replay₂
  let c : Bool → GTest E T k := fun j =>
    if j then ask P₁ E T k else ask P₂ E T k
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · exact separate_ask hk0 hT hfB hdisjP
  · intro j x hax
    cases j
    · show x ∈ Marginal E T k F₂
      intro n' b' hn' hxbits
      have hax' : Accepts true (ask P₂ E T k) (gBits E T k n' b') := by
        rw [hxbits]
        exact hax
      obtain ⟨S', hS'⟩ := hk_replay₂ n' b' hn' hax'
      exact ⟨w₂, hw₂, cert_le_score_gen hn' hS'⟩
    · show x ∈ Marginal E T k F₁
      intro n' b' hn' hxbits
      have hax' : Accepts true (ask P₁ E T k) (gBits E T k n' b') := by
        rw [hxbits]
        exact hax
      obtain ⟨S', hS'⟩ := hk_replay₁ n' b' hn' hax'
      exact ⟨w₁, hw₁, cert_le_score_gen hn' hS'⟩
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

/-- Finite outer-measure product bound at each grid level k for arbitrary sets F₁ F₂. -/
lemma finite_bound (hc : MarkedClocks α P N B) (E : Finset Time) (T : Time) (k : ℕ)
    (F₁ F₂ : Set WinSpec) :
    P (gSample E T k N B ⁻¹' joint E T k F₁ F₂) ≤
      P {ω : Ω | ∃ w ∈ F₁, w.z ≤ WinScore (N ω) (B ω) w} *
      P {ω : Ω | ∃ w ∈ F₂, w.z ≤ WinScore (N ω) (B ω) w} := by
  let X := gSample E T k N B
  have hm : Measurable X := gSample_meas hc E T k
  let μ := fun i => P.map (fun ω => X ω i)
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff ((measurable_pi_apply i).comp hm).aemeasurable).mpr
      inferInstance
  have he : P.map X = Measure.pi μ :=
    (gSample_indep hc E T k).map_fun_eq_pi_map (fun _ => hm.eval.aemeasurable)
  have law (D : Set (GIndex E T k → Bool)) :
      P (X ⁻¹' D) = (Measure.pi μ) D := by
    rw [← he, Measure.map_apply hm (to_countable _).measurableSet]
  have hnull : P {ω : Ω | ¬ good (N ω)} = 0 := ae_iff.mp (depth_and_good hc.1).2
  have boundM (F : Set WinSpec) :
      (Measure.pi μ) (Marginal E T k F) ≤
        P {ω : Ω | ∃ w ∈ F, w.z ≤ WinScore (N ω) (B ω) w} := by
    rw [← law]
    have hsub : X ⁻¹' Marginal E T k F ⊆
        {ω : Ω | ∃ w ∈ F, w.z ≤ WinScore (N ω) (B ω) w} ∪ {ω : Ω | ¬ good (N ω)} := by
      intro ω hω
      by_cases hn : good (N ω)
      · left
        exact hω (N ω) (B ω) hn rfl
      · exact .inr hn
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
    rw [hnull, add_zero]
  have hb := (certificateComparison (GIndex E T k) Bool (fun _ => Bool) μ true
    (family E T k F₁ F₂) (fun _ h => h.1)).2.1
    (fun j => posMarg E T k F₁ F₂ j) (fun c h j x hx => h.2 j x hx)
  rw [Fintype.prod_bool] at hb
  change P (X ⁻¹' joint E T k F₁ F₂) ≤ _
  rw [law]
  refine hb.trans ?_
  change (Measure.pi μ) (posMarg E T k F₁ F₂ true) *
      (Measure.pi μ) (posMarg E T k F₁ F₂ false) ≤ _
  exact mul_le_mul' (boundM F₁) (boundM F₂)

lemma outer_bound_of_finite {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (W₁ W₂ : Set WinSpec) (hW₁ : W₁.Countable) (hW₂ : W₂.Countable)
    (D : Set WinSpec → Set WinSpec → Set Ω)
    (hDmono : ∀ (a b a' b' : Set WinSpec), a ⊆ a' → b ⊆ b' → D a b ⊆ D a' b')
    (L : Set Ω)
    (hLsub : L ⊆ ⋃ (F₁ : Finset WinSpec) (_ : (↑F₁ : Set WinSpec) ⊆ W₁)
      (F₂ : Finset WinSpec) (_ : (↑F₂ : Set WinSpec) ⊆ W₂), D (↑F₁) (↑F₂))
    (B : ℝ≥0∞)
    (hB : ∀ (F₁ F₂ : Finset WinSpec), (↑F₁ : Set WinSpec) ⊆ W₁ →
      (↑F₂ : Set WinSpec) ⊆ W₂ → P (D (↑F₁) (↑F₂)) ≤ B) :
    P L ≤ B := by
  classical
  let H₁ := {t : Set WinSpec | t.Finite ∧ t ⊆ W₁}
  let H₂ := {u : Set WinSpec | u.Finite ∧ u ⊆ W₂}
  have hc₁ : H₁.Countable := countable_ofPred_finite_subset hW₁
  have hc₂ : H₂.Countable := countable_ofPred_finite_subset hW₂
  let _ : Countable H₁ := hc₁.to_subtype
  let _ : Countable H₂ := hc₂.to_subtype
  have hcover : L ⊆ ⋃ p : H₁ × H₂, D p.1.val p.2.val := by
    intro ω hω
    have h1 := hLsub hω
    simp only [Set.mem_iUnion] at h1
    obtain ⟨F₁, hF₁, F₂, hF₂, hmem⟩ := h1
    let p₁ : H₁ := ⟨↑F₁, F₁.finite_toSet, hF₁⟩
    let p₂ : H₂ := ⟨↑F₂, F₂.finite_toSet, hF₂⟩
    exact (Set.mem_iUnion (ι := H₁ × H₂)).mpr ⟨(p₁, p₂), hmem⟩
  have hdir : Directed (· ⊆ ·) (fun p : H₁ × H₂ => D p.1.val p.2.val) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have ha1 : (a₁.val ∪ a₂.val : Set WinSpec) ∈ H₁ := ⟨a₁.2.1.union a₂.2.1, Set.union_subset a₁.2.2 a₂.2.2⟩
    have hb1 : (b₁.val ∪ b₂.val : Set WinSpec) ∈ H₂ := ⟨b₁.2.1.union b₂.2.1, Set.union_subset b₁.2.2 b₂.2.2⟩
    refine ⟨(⟨a₁.val ∪ a₂.val, ha1⟩, ⟨b₁.val ∪ b₂.val, hb1⟩), ?_, ?_⟩
    · exact hDmono _ _ _ _ Set.subset_union_left Set.subset_union_left
    · exact hDmono _ _ _ _ Set.subset_union_right Set.subset_union_right
  refine (measure_mono hcover).trans ?_
  rw [hdir.measure_iUnion]
  apply iSup_le
  rintro ⟨a, b⟩
  have ea : (↑(a.2.1.toFinset) : Set WinSpec) = a.val := a.2.1.coe_toFinset
  have eb : (↑(b.2.1.toFinset) : Set WinSpec) = b.val := b.2.1.coe_toFinset
  rw [← ea, ← eb]
  exact hB a.2.1.toFinset b.2.1.toFinset (by rw [ea]; exact a.2.2) (by rw [eb]; exact b.2.2)

end UGrid

end TetrominoDeposition.Cell
