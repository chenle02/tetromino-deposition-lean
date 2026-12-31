/-
Le Chen. Finite product bound for F12c PowerDisjoint at each endpoint-aligned grid level: a
pair of disjoint certificates maps into Succeeds of disjoint sufficient bit tests, and
certificateComparison bounds the outer measure by the product of flat-height threshold outer
measures. Target PowerDisjointTarget.lean untouched.
-/
module

public import TetrominoDeposition.Cell.PowerDisjointGrid
public import TetrominoDeposition.Cell.PowerDisjointBasic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

universe u

open Graphical

namespace DisjCert

open MeetBound (Point HasPoint)
open Competition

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

/-- Coordinate i is used by point set P if P has a point of matching tag in bin i. -/
def Used (P : Set Point) {s₁ t₁ s₂ t₂ T : Time} {k : ℕ} (i : GIndex s₁ t₁ s₂ t₂ T k) : Prop :=
  ∃ u ∈ gBin i, ((gindex i).1, u) ∈ P

abbrev GTest (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) :=
  Certificate (fun _ : GIndex s₁ t₁ s₂ t₂ T k => Bool)

open scoped Classical in
def ask (P : Set Point) (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) : GTest s₁ t₁ s₂ t₂ T k :=
  fun i => if Used P i then some true else none

lemma ask_iff {P : Set Point} {s₁ t₁ s₂ t₂ T : Time} {k : ℕ}
    (x : GIndex s₁ t₁ s₂ t₂ T k → Bool) :
    Accepts true (ask P s₁ t₁ s₂ t₂ T k) x ↔ ∀ i, Used P i → x i = true := by
  classical
  constructor
  · intro h i hi
    have hh : true ≤ x i := by simpa using h i true (by simp [ask, hi])
    exact le_antisymm (by cases x i <;> decide) hh
  · intro h i u hu
    by_cases hi : Used P i
    · simp [h i hi]
    · simp [ask, hi] at hu

lemma accepts_of_points {s₁ t₁ s₂ t₂ T : Time} {k : ℕ} {n : Counts} {b : Bits} {P : Set Point}
    (hn : good n) (hP : ∀ p ∈ P, HasPoint n b p.1 p.2) :
    Accepts true (ask P s₁ t₁ s₂ t₂ T k) (gBits s₁ t₁ s₂ t₂ T k n b) := by
  apply (ask_iff _).mpr
  rintro i ⟨u, hu, hmem⟩
  have hh : HasPoint n b (gindex i).1 u := hP _ hmem
  exact (gBits_iff hn i).mpr ⟨u, hu, hh⟩

/-- Disjoint point sets separated by gFits occupy disjoint coordinates. -/
lemma separate_used {s₁ t₁ s₂ t₂ T : Time} {k : ℕ} (hk : 0 < k) (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂)
    (hT₁ : t₁ ≤ T) (hT₂ : t₂ ≤ T) {P₁ P₂ : Set Point}
    (hf : gFits s₁ t₁ s₂ t₂ T k (P₁ ∪ P₂)) (hd : Disjoint P₁ P₂)
    (i : GIndex s₁ t₁ s₂ t₂ T k) (hs : Used P₁ i) (hu : Used P₂ i) : False := by
  obtain ⟨u, hu', h₁'⟩ := hs
  obtain ⟨v, hv', h₂'⟩ := hu
  rcases lt_trichotomy u v with h | rfl | h
  · have he := hf.2 _ (.inl h₁') _ (.inr h₂') h
    have hnear := gnear hk h₁ h₂ hT₁ hT₂ hu' hv'
    exact he.not_ge ((hnear.trans (le_add_of_nonneg_right bot_le)))
  · exact Set.disjoint_left.mp hd h₁' h₂'
  · have he := hf.2 _ (.inr h₂') _ (.inl h₁') h
    have hnear := gnear hk h₁ h₂ hT₁ hT₂ hv' hu'
    exact he.not_ge ((hnear.trans (le_add_of_nonneg_right bot_le)))

lemma separate_ask {s₁ t₁ s₂ t₂ T : Time} {k : ℕ} (hk : 0 < k) (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂)
    (hT₁ : t₁ ≤ T) (hT₂ : t₂ ≤ T) {P₁ P₂ : Set Point}
    (hf : gFits s₁ t₁ s₂ t₂ T k (P₁ ∪ P₂)) (hd : Disjoint P₁ P₂) :
    Separate (fun j : Bool => if j then ask P₁ s₁ t₁ s₂ t₂ T k else ask P₂ s₁ t₁ s₂ t₂ T k) := by
  intro i j l hj hl
  cases j <;> cases l
  · rfl
  · change (ask P₂ s₁ t₁ s₂ t₂ T k) i ≠ none at hj
    change (ask P₁ s₁ t₁ s₂ t₂ T k) i ≠ none at hl
    have hu2 : Used P₂ i := by
      by_contra h
      simp [ask, h] at hj
    have hu1 : Used P₁ i := by
      by_contra h
      simp [ask, h] at hl
    exact (separate_used hk h₁ h₂ hT₁ hT₂ hf hd i hu1 hu2).elim
  · change (ask P₁ s₁ t₁ s₂ t₂ T k) i ≠ none at hj
    change (ask P₂ s₁ t₁ s₂ t₂ T k) i ≠ none at hl
    have hu1 : Used P₁ i := by
      by_contra h
      simp [ask, h] at hj
    have hu2 : Used P₂ i := by
      by_contra h
      simp [ask, h] at hl
    exact (separate_used hk h₁ h₂ hT₁ hT₂ hf hd i hu1 hu2).elim
  · rfl

/-- Grid replay of one certificate: for all fine enough meshes, a good field whose
bits accept ask P carries a certificate with the same fold letters on (s, t]. -/
lemma cert_replay {s₁ t₁ s₂ t₂ T s t : Time} {y z : ℤ}
    (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂) (hT₁ : t₁ ≤ T) (hT₂ : t₂ ≤ T) (htT : t ≤ T)
    (hsE : s ∈ endPts s₁ t₁ s₂ t₂ T) (htE : t ∈ endPts s₁ t₁ s₂ t₂ T)
    (hst : s ≤ t) {n : Counts} (hn : good n) {b : Bits} {S : Finset Key}
    (hC : Cert n b y s t z S) :
    ∀ᶠ k in atTop, ∀ n' b', good n' →
      Accepts true (ask (pset n b t S) s₁ t₁ s₂ t₂ T k) (gBits s₁ t₁ s₂ t₂ T k n' b') →
        ∃ S' : Finset Key, Cert n' b' y s t z S' := by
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
    · have hletters : Competition.letters b' (L.map φ) = Competition.letters b L := by
        simp only [Competition.letters]
        rw [List.map_map]
        apply List.map_congr_left
        intro a haL
        have haS := (hL a).mp haL
        apply Prod.ext
        · rfl
        · exact (hu a haS).2.2
      change (z : ℝ) ≤ (Competition.letters b' (L.map φ)).foldr Competition.readRow (initialLine 0) y
      rw [hletters]
      exact hz

/-- Bit vectors forcing the flat-height threshold at every good realization of the bits. -/
def Marginal (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) (y : ℤ) (s t : Time) (z : ℤ) :
    Set (GIndex s₁ t₁ s₂ t₂ T k → Bool) :=
  {x | ∀ n b, good n → gBits s₁ t₁ s₂ t₂ T k n b = x → (z : ℝ) ≤ FlatScore n b s t y}

def posMarg (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) (y₁ z₁ y₂ z₂ : ℤ) (j : Bool) :
    Set (GIndex s₁ t₁ s₂ t₂ T k → Bool) :=
  if j then Marginal s₁ t₁ s₂ t₂ T k y₁ s₁ t₁ z₁ else Marginal s₁ t₁ s₂ t₂ T k y₂ s₂ t₂ z₂

def family (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) (y₁ z₁ y₂ z₂ : ℤ) :
    Set (Bool → GTest s₁ t₁ s₂ t₂ T k) :=
  {c | Separate c ∧ ∀ j x, Accepts true (c j) x → x ∈ posMarg s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂ j}

def joint (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) (y₁ z₁ y₂ z₂ : ℤ) :
    Set (GIndex s₁ t₁ s₂ t₂ T k → Bool) :=
  {x | Succeeds true (family s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂) (fun _ => x)}

/-- On good clocks a pair of disjoint certificates eventually lands in joint k. -/
lemma eventually_joint {s₁ t₁ s₂ t₂ T : Time} (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂)
    (hT₁ : t₁ ≤ T) (hT₂ : t₂ ≤ T) (y₁ z₁ y₂ z₂ : ℤ) {n : Counts} (hn : good n) {b : Bits}
    {S₁ S₂ : Finset Key} (hC₁ : Cert n b y₁ s₁ t₁ z₁ S₁) (hC₂ : Cert n b y₂ s₂ t₂ z₂ S₂)
    (hdS : Disjoint S₁ S₂) :
    ∀ᶠ k in atTop, gBits s₁ t₁ s₂ t₂ T k n b ∈ joint s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂ := by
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
  have hr₁ := cert_replay h₁ h₂ hT₁ hT₂ hT₁ (by simp [endPts]) (by simp [endPts]) h₁ hn hC₁
  have hr₂ := cert_replay h₁ h₂ hT₁ hT₂ hT₂ (by simp [endPts]) (by simp [endPts]) h₂ hn hC₂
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
    · show x ∈ Marginal s₁ t₁ s₂ t₂ T k y₂ s₂ t₂ z₂
      intro n' b' hn' hxbits
      have hax' : Accepts true (ask P₂ s₁ t₁ s₂ t₂ T k) (gBits s₁ t₁ s₂ t₂ T k n' b') := by
        rw [hxbits]
        exact hax
      obtain ⟨S', hS'⟩ := hk_replay₂ n' b' hn' hax'
      exact cert_le_score hn' h₂ hS'
    · show x ∈ Marginal s₁ t₁ s₂ t₂ T k y₁ s₁ t₁ z₁
      intro n' b' hn' hxbits
      have hax' : Accepts true (ask P₁ s₁ t₁ s₂ t₂ T k) (gBits s₁ t₁ s₂ t₂ T k n' b') := by
        rw [hxbits]
        exact hax
      obtain ⟨S', hS'⟩ := hk_replay₁ n' b' hn' hax'
      exact cert_le_score hn' h₁ hS'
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
lemma finite_bound (hc : MarkedClocks α P N B) (s₁ t₁ s₂ t₂ T : Time) (k : ℕ)
    (y₁ z₁ y₂ z₂ : ℤ) :
    P (gSample s₁ t₁ s₂ t₂ T k N B ⁻¹' joint s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂) ≤
      P {ω : Ω | (z₁ : ℝ) ≤ FlatScore (N ω) (B ω) s₁ t₁ y₁} *
      P {ω : Ω | (z₂ : ℝ) ≤ FlatScore (N ω) (B ω) s₂ t₂ y₂} := by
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
  have boundM (y : ℤ) (s t : Time) (z : ℤ) :
      (Measure.pi μ) (Marginal s₁ t₁ s₂ t₂ T k y s t z) ≤
        P {ω : Ω | (z : ℝ) ≤ FlatScore (N ω) (B ω) s t y} := by
    rw [← law]
    have hsub : X ⁻¹' Marginal s₁ t₁ s₂ t₂ T k y s t z ⊆
        {ω : Ω | (z : ℝ) ≤ FlatScore (N ω) (B ω) s t y} ∪ {ω : Ω | ¬ good (N ω)} := by
      intro ω hω
      by_cases hn : good (N ω)
      · left
        exact hω (N ω) (B ω) hn rfl
      · exact .inr hn
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
    rw [hnull, add_zero]
  have hb := (certificateComparison (GIndex s₁ t₁ s₂ t₂ T k) Bool (fun _ => Bool) μ true
    (family s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂) (fun _ h => h.1)).2.1
    (fun j => posMarg s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂ j) (fun c h j x hx => h.2 j x hx)
  rw [Fintype.prod_bool] at hb
  change P (X ⁻¹' joint s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂) ≤ _
  rw [law]
  refine hb.trans ?_
  change (Measure.pi μ) (posMarg s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂ true) *
      (Measure.pi μ) (posMarg s₁ t₁ s₂ t₂ T k y₁ z₁ y₂ z₂ false) ≤ _
  exact mul_le_mul' (boundM y₁ s₁ t₁ z₁) (boundM y₂ s₂ t₂ z₂)

end DisjCert

end TetrominoDeposition.Cell
