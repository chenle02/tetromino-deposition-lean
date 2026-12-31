/-
Le Chen. Endpoint-aligned finite time-space grids for F12c PowerDisjoint.
Bins are consecutive intervals of the sorted finite set of window endpoints and
uniform ticks on (0, T], so a bin meeting (s, t] lies inside (s, t]. Bit coordinates
are independent under MarkedClocks via onGrid_indep (second clause via
freshRegions in its upstream chain). Target PowerDisjointTarget.lean untouched.
-/
module

public import TetrominoDeposition.Cell.PowerDisjointMeas
public import TetrominoDeposition.Cell.FixedMeetLower.Replay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

universe u

open Graphical

namespace DisjCert

open MeetBound (Site Point HasPoint)

/-- Window endpoints together with zero and the upper grid end T. -/
def endPts (s₁ t₁ s₂ t₂ T : Time) : Finset Time := {0, s₁, t₁, s₂, t₂, T}

/-- Endpoints plus the k+1 uniform ticks on (0, T]. -/
def S_pts (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) : Finset Time :=
  endPts s₁ t₁ s₂ t₂ T ∪ (Finset.range (k + 1)).image (fun j => tick 0 (mesh 0 T k) j)

lemma mem_S_pts_end {s₁ t₁ s₂ t₂ T v : Time} (hv : v ∈ endPts s₁ t₁ s₂ t₂ T) (k : ℕ) :
    v ∈ S_pts s₁ t₁ s₂ t₂ T k := Finset.mem_union_left _ hv

lemma endPts_le_T {s₁ t₁ s₂ t₂ T v : Time} (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂)
    (hT₁ : t₁ ≤ T) (hT₂ : t₂ ≤ T) (hv : v ∈ endPts s₁ t₁ s₂ t₂ T) : v ≤ T := by
  simp only [endPts, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bot_le
  · exact h₁.trans hT₁
  · exact hT₁
  · exact h₂.trans hT₂
  · exact hT₂
  · exact le_rfl

lemma S_pts_le_T {s₁ t₁ s₂ t₂ T : Time} {k : ℕ} {v : Time} (hk : 0 < k) (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂)
    (hT₁ : t₁ ≤ T) (hT₂ : t₂ ≤ T) (hv : v ∈ S_pts s₁ t₁ s₂ t₂ T k) : v ≤ T := by
  rcases Finset.mem_union.mp hv with h | h
  · exact endPts_le_T h₁ h₂ hT₁ hT₂ h
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_range] at hm
    have hmk : m ≤ k := by omega
    exact (tick_mono 0 (mesh 0 T k) hmk).trans_eq (tick_end bot_le hk)

lemma S_pts_nonempty (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) : (S_pts s₁ t₁ s₂ t₂ T k).Nonempty :=
  ⟨0, mem_S_pts_end (by simp [endPts]) k⟩

/-- Number of sorted grid points. -/
def c (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) : ℕ := (S_pts s₁ t₁ s₂ t₂ T k).card

lemma c_pos (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) : 0 < c s₁ t₁ s₂ t₂ T k :=
  Finset.card_pos.mpr (S_pts_nonempty s₁ t₁ s₂ t₂ T k)

/-- The order embedding of the sorted grid points. -/
def emb (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) : Fin (c s₁ t₁ s₂ t₂ T k) ↪o Time :=
  (S_pts s₁ t₁ s₂ t₂ T k).orderEmbOfFin rfl

/-- Extended monotone step function tau on all natural indices (clamped at c - 1). -/
def τ (s₁ t₁ s₂ t₂ T : Time) (k j : ℕ) : Time :=
  emb s₁ t₁ s₂ t₂ T k ⟨min j (c s₁ t₁ s₂ t₂ T k - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (c_pos _ _ _ _ _ _) (by omega))⟩

lemma tau_eq {s₁ t₁ s₂ t₂ T : Time} {k j : ℕ} (hj : j < c s₁ t₁ s₂ t₂ T k) :
    τ s₁ t₁ s₂ t₂ T k j = emb s₁ t₁ s₂ t₂ T k ⟨j, hj⟩ := by
  unfold τ
  congr 1
  exact Fin.ext (min_eq_left (Nat.le_pred_of_lt hj))

lemma emb_mem {s₁ t₁ s₂ t₂ T : Time} {k : ℕ} (i : Fin (c s₁ t₁ s₂ t₂ T k)) :
    emb s₁ t₁ s₂ t₂ T k i ∈ S_pts s₁ t₁ s₂ t₂ T k :=
  (S_pts s₁ t₁ s₂ t₂ T k).orderEmbOfFin_mem _ i

lemma tau_mem {s₁ t₁ s₂ t₂ T : Time} {k j : ℕ} (hj : j < c s₁ t₁ s₂ t₂ T k) :
    τ s₁ t₁ s₂ t₂ T k j ∈ S_pts s₁ t₁ s₂ t₂ T k := by
  rw [tau_eq hj]
  exact emb_mem _

lemma tau_mono (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) : Monotone (τ s₁ t₁ s₂ t₂ T k) := by
  intro a b hab
  exact (emb s₁ t₁ s₂ t₂ T k).monotone (by
    simp only [Fin.le_iff_val_le_val]
    exact min_le_min hab le_rfl)

lemma tau_lt {s₁ t₁ s₂ t₂ T : Time} {k a b : ℕ} (hab : a < b)
    (hb : b < c s₁ t₁ s₂ t₂ T k) : τ s₁ t₁ s₂ t₂ T k a < τ s₁ t₁ s₂ t₂ T k b := by
  rw [tau_eq (hab.trans hb), tau_eq hb]
  exact (emb s₁ t₁ s₂ t₂ T k).lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hab)

lemma tau_zero (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) : τ s₁ t₁ s₂ t₂ T k 0 = 0 := by
  have h0 : (0 : ℕ) < c s₁ t₁ s₂ t₂ T k := c_pos _ _ _ _ _ _
  rw [tau_eq h0]
  have hz : emb s₁ t₁ s₂ t₂ T k ⟨0, h0⟩ =
      (S_pts s₁ t₁ s₂ t₂ T k).min' (S_pts_nonempty s₁ t₁ s₂ t₂ T k) :=
    Finset.orderEmbOfFin_zero (s := S_pts s₁ t₁ s₂ t₂ T k) rfl h0
  exact hz.trans (le_antisymm ((S_pts s₁ t₁ s₂ t₂ T k).min'_le 0
    (mem_S_pts_end (by simp [endPts]) k)) bot_le)

/-- No element of S_pts lies strictly between consecutive values tau j and tau (j+1). -/
lemma tau_consec_le {s₁ t₁ s₂ t₂ T : Time} {k j : ℕ} (hj : j + 1 < c s₁ t₁ s₂ t₂ T k)
    {v : Time} (hv : v ∈ S_pts s₁ t₁ s₂ t₂ T k) (hlt : τ s₁ t₁ s₂ t₂ T k j < v) :
    τ s₁ t₁ s₂ t₂ T k (j + 1) ≤ v := by
  by_contra hle
  have hv' : v < τ s₁ t₁ s₂ t₂ T k (j + 1) := lt_of_not_ge hle
  have hmem : v ∈ Set.range (emb s₁ t₁ s₂ t₂ T k) := by
    change v ∈ Set.range ((S_pts s₁ t₁ s₂ t₂ T k).orderEmbOfFin rfl)
    rw [Finset.range_orderEmbOfFin]
    exact hv
  obtain ⟨i, rfl⟩ := hmem
  have hj' : j < c s₁ t₁ s₂ t₂ T k := by omega
  have e1 : (emb s₁ t₁ s₂ t₂ T k) ⟨j, hj'⟩ < (emb s₁ t₁ s₂ t₂ T k) i := by
    have := hlt
    rwa [tau_eq hj'] at this
  have e2 : (emb s₁ t₁ s₂ t₂ T k) i < (emb s₁ t₁ s₂ t₂ T k) ⟨j + 1, hj⟩ := by
    have := hv'
    rwa [tau_eq hj] at this
  have i1 : j < i.val := Fin.mk_lt_mk.mp ((emb s₁ t₁ s₂ t₂ T k).lt_iff_lt.mp e1)
  have i2 : i.val < j + 1 := Fin.mk_lt_mk.mp ((emb s₁ t₁ s₂ t₂ T k).lt_iff_lt.mp e2)
  omega

lemma tau_top {s₁ t₁ s₂ t₂ T : Time} {k : ℕ} (hk : 0 < k) (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂)
    (hT₁ : t₁ ≤ T) (hT₂ : t₂ ≤ T) :
    τ s₁ t₁ s₂ t₂ T k (c s₁ t₁ s₂ t₂ T k - 1) = T := by
  have hc : c s₁ t₁ s₂ t₂ T k - 1 < c s₁ t₁ s₂ t₂ T k := Nat.sub_lt (c_pos _ _ _ _ _ _) (by omega)
  rw [tau_eq hc]
  have hmax : emb s₁ t₁ s₂ t₂ T k ⟨c s₁ t₁ s₂ t₂ T k - 1, hc⟩ =
      (S_pts s₁ t₁ s₂ t₂ T k).max' (S_pts_nonempty s₁ t₁ s₂ t₂ T k) :=
    Finset.orderEmbOfFin_last (s := S_pts s₁ t₁ s₂ t₂ T k) rfl (c_pos _ _ _ _ _ _)
  apply hmax.trans
  apply le_antisymm
  · exact (S_pts s₁ t₁ s₂ t₂ T k).max'_le (S_pts_nonempty _ _ _ _ _ _) T (fun v hv => S_pts_le_T hk h₁ h₂ hT₁ hT₂ hv)
  · exact (S_pts s₁ t₁ s₂ t₂ T k).le_max' T (mem_S_pts_end (by simp [endPts]) k)

/-- Consecutive gaps of tau are at most the uniform mesh. -/
lemma tau_width {s₁ t₁ s₂ t₂ T : Time} {k j : ℕ} (hk : 0 < k) (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂)
    (hT₁ : t₁ ≤ T) (hT₂ : t₂ ≤ T) (hj : j + 1 < c s₁ t₁ s₂ t₂ T k) :
    τ s₁ t₁ s₂ t₂ T k (j + 1) ≤ τ s₁ t₁ s₂ t₂ T k j + mesh 0 T k := by
  have hgk : tick 0 (mesh 0 T k) k = T := tick_end bot_le hk
  have hTmem : τ s₁ t₁ s₂ t₂ T k (j + 1) ≤ T :=
    S_pts_le_T hk h₁ h₂ hT₁ hT₂ (tau_mem (by omega))
  have hltT : τ s₁ t₁ s₂ t₂ T k j < tick 0 (mesh 0 T k) k := by
    rw [hgk]
    exact (tau_lt (Nat.lt_succ_self j) hj).trans_le hTmem
  have hex : ∃ m, τ s₁ t₁ s₂ t₂ T k j < tick 0 (mesh 0 T k) m := ⟨k, hltT⟩
  have hspec : τ s₁ t₁ s₂ t₂ T k j < tick 0 (mesh 0 T k) (Nat.find hex) := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, tick_zero] at hspec
    have hτj : (0 : Time) ≤ τ s₁ t₁ s₂ t₂ T k j := by
      rw [← tau_zero s₁ t₁ s₂ t₂ T k]
      exact tau_mono _ _ _ _ _ _ (Nat.zero_le j)
    exact absurd hspec (not_lt.mpr hτj)
  obtain ⟨p, hp⟩ : ∃ p, Nat.find hex = p + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hgm : tick 0 (mesh 0 T k) p ≤ τ s₁ t₁ s₂ t₂ T k j :=
    le_of_not_gt (Nat.find_min hex (show p < Nat.find hex by omega))
  have hstep : tick 0 (mesh 0 T k) (Nat.find hex) ≤ τ s₁ t₁ s₂ t₂ T k j + mesh 0 T k := by
    rw [hp, tick_succ]
    exact add_le_add hgm le_rfl
  have hmem : tick 0 (mesh 0 T k) (Nat.find hex) ∈ S_pts s₁ t₁ s₂ t₂ T k := by
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    have hle : Nat.find hex ≤ k := Nat.find_le hltT
    exact ⟨Nat.find hex, Finset.mem_range.mpr (by omega), rfl⟩
  exact (tau_consec_le hj hmem hspec).trans hstep

/-- Bin coordinate type at level k: site in [-k,k], Boolean mark, bin index. -/
abbrev GIndex (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) :=
  Site k × Bool × Fin (c s₁ t₁ s₂ t₂ T k - 1)

def gindex {s₁ t₁ s₂ t₂ T : Time} {k : ℕ} (i : GIndex s₁ t₁ s₂ t₂ T k) : Tag × ℕ :=
  ((i.1, i.2.1), i.2.2.val)

lemma gindex_inj (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) :
    Injective (@gindex s₁ t₁ s₂ t₂ T k) := by
  rintro ⟨x, e, l⟩ ⟨y, f, r⟩ h
  simp only [gindex, Prod.mk.injEq] at h
  exact Prod.ext (Subtype.ext h.1.1) (Prod.ext h.1.2 (Fin.ext h.2))

lemma gBin_lt {s₁ t₁ s₂ t₂ T : Time} {k : ℕ} (i : GIndex s₁ t₁ s₂ t₂ T k) :
    i.2.2.val + 1 < c s₁ t₁ s₂ t₂ T k := by
  have := i.2.2.isLt
  omega

/-- Time interval of coordinate i. -/
def gBin {s₁ t₁ s₂ t₂ T : Time} {k : ℕ} (i : GIndex s₁ t₁ s₂ t₂ T k) : Set Time :=
  Ioc (τ s₁ t₁ s₂ t₂ T k i.2.2.val) (τ s₁ t₁ s₂ t₂ T k (i.2.2.val + 1))

/-- If a bin contains a point of (s, t] and s, t are grid endpoints, the whole bin lies in (s, t]. -/
lemma gBin_subset_Ioc {s₁ t₁ s₂ t₂ T : Time} {s t : Time} {k : ℕ}
    {i : GIndex s₁ t₁ s₂ t₂ T k} {u₀ : Time}
    (hs : s ∈ endPts s₁ t₁ s₂ t₂ T) (ht : t ∈ endPts s₁ t₁ s₂ t₂ T)
    (hu₀ : u₀ ∈ Ioc s t) (hbin : u₀ ∈ gBin i) : gBin i ⊆ Ioc s t := by
  have hj := gBin_lt i
  have hsS := mem_S_pts_end hs k
  have htS := mem_S_pts_end ht k
  have h1 : s ≤ τ s₁ t₁ s₂ t₂ T k i.2.2.val := by
    apply le_of_not_gt
    intro hgt
    have hcon := tau_consec_le hj hsS hgt
    have h2 : u₀ ≤ τ s₁ t₁ s₂ t₂ T k (i.2.2.val + 1) := hbin.2
    have h3 : s < τ s₁ t₁ s₂ t₂ T k (i.2.2.val + 1) := hu₀.1.trans_le h2
    exact absurd h3 (not_lt_of_ge hcon)
  have h2 : τ s₁ t₁ s₂ t₂ T k (i.2.2.val + 1) ≤ t := by
    apply le_of_not_gt
    intro hgt
    have hlt : τ s₁ t₁ s₂ t₂ T k i.2.2.val < t := hbin.1.trans_le hu₀.2
    have hcon := tau_consec_le hj htS hlt
    exact absurd hgt (not_lt_of_ge hcon)
  intro u hu
  exact ⟨lt_of_le_of_lt h1 hu.1, hu.2.trans h2⟩

/-- Presence bit for (site, mark) in the bin of coordinate i. -/
def gBits (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) (n : Counts) (b : Bits)
    (i : GIndex s₁ t₁ s₂ t₂ T k) : Bool :=
  decide (onGrid (τ s₁ t₁ s₂ t₂ T k) (fieldOf n b) (gindex i) ≠ 0)

lemma gBits_iff {s₁ t₁ s₂ t₂ T : Time} {k : ℕ} {n : Counts} {b : Bits} (hn : good n)
    (i : GIndex s₁ t₁ s₂ t₂ T k) :
    gBits s₁ t₁ s₂ t₂ T k n b i = true ↔
      ∃ u ∈ gBin i, HasPoint n b (gindex i).1 u := by
  have hreg : regular (stream (gindex i).1.2 n b) :=
    ((decomposition _ hn.1 b).2 (gindex i).1.2).1
  rw [gBits, decide_eq_true_eq]
  change (stream (gindex i).1.2 n b) (gindex i).1.1 (τ s₁ t₁ s₂ t₂ T k (i.2.2.val + 1)) -
      (stream (gindex i).1.2 n b) (gindex i).1.1 (τ s₁ t₁ s₂ t₂ T k i.2.2.val) ≠ 0 ↔ _
  rw [← Nat.pos_iff_ne_zero, Nat.sub_pos_iff_lt]
  constructor
  · intro hi
    refine ⟨arrival (stream (gindex i).1.2 n b) (gindex i).1.1 (τ s₁ t₁ s₂ t₂ T k (i.2.2.val + 1)) ((stream (gindex i).1.2 n b) (gindex i).1.1 (τ s₁ t₁ s₂ t₂ T k i.2.2.val)), ?_, ?_⟩
    · exact ⟨before_arrival hreg hi le_rfl, arrival_horizon _ _ _ _⟩
    · exact (stream_ring hn.1 b (gindex i).1.2).mp (arrival_spec hreg hi).1
  · rintro ⟨u, ⟨hl, hu⟩, hr⟩
    have hm := (hreg (gindex i).1.1).2.1
    have hrS : ring (stream (gindex i).1.2 n b) (gindex i).1.1 u :=
      (stream_ring hn.1 b (gindex i).1.2).mpr hr
    exact ((hm.le_leftLim hl).trans_lt hrS.2).trans_le (hm hu)

lemma gnear {s₁ t₁ s₂ t₂ T : Time} {k : ℕ} (hk : 0 < k) (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂)
    (hT₁ : t₁ ≤ T) (hT₂ : t₂ ≤ T) {i : GIndex s₁ t₁ s₂ t₂ T k} {u v : Time}
    (hu : u ∈ gBin i) (hv : v ∈ gBin i) : v ≤ u + mesh 0 T k := by
  have h2 := tau_width hk h₁ h₂ hT₁ hT₂ (gBin_lt i)
  have h3 : τ s₁ t₁ s₂ t₂ T k i.2.2.val ≤ u := hu.1.le
  exact hv.2.trans (h2.trans (add_le_add h3 le_rfl))

/-- Finite fitting and separation of point sets at level k on time scale T. -/
def gFits (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) (P : Set Point) : Prop :=
  (∀ p ∈ P, ∃ i : GIndex s₁ t₁ s₂ t₂ T k, (gindex i).1 = p.1 ∧ p.2 ∈ gBin i) ∧
  (∀ p ∈ P, ∀ r ∈ P, p.2 < r.2 → p.2 + mesh 0 T k + mesh 0 T k < r.2)

lemma gFits_eventually {s₁ t₁ s₂ t₂ T : Time} (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂)
    (hT₁ : t₁ ≤ T) (hT₂ : t₂ ≤ T) {P : Set Point} (hP : P.Finite)
    (hpos : ∀ p ∈ P, p.2 ∈ Ioc 0 T) : ∀ᶠ k in atTop, gFits s₁ t₁ s₂ t₂ T k P := by
  apply Filter.Eventually.and
  · apply hP.eventually_all.mpr
    intro p hp
    filter_upwards [eventually_gt_atTop p.1.1.natAbs, eventually_gt_atTop 0] with k hk hk0
    have hx : p.1.1 ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := Finset.mem_Icc.mpr (by omega)
    have hTτ : τ s₁ t₁ s₂ t₂ T k (c s₁ t₁ s₂ t₂ T k - 1) = T :=
      tau_top hk0 h₁ h₂ hT₁ hT₂
    have hex : ∃ m, ¬ τ s₁ t₁ s₂ t₂ T k m < p.2 := by
      refine ⟨c s₁ t₁ s₂ t₂ T k - 1, ?_⟩
      rw [hTτ]
      exact not_lt_of_ge (hpos p hp).2
    have hm0 : Nat.find hex ≠ 0 := by
      intro h0
      have hspec := Nat.find_spec hex
      rw [h0, tau_zero] at hspec
      exact hspec (hpos p hp).1
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hjle : j + 1 ≤ c s₁ t₁ s₂ t₂ T k - 1 := by
      have hle : Nat.find hex ≤ c s₁ t₁ s₂ t₂ T k - 1 := by
        apply Nat.find_le
        rw [hTτ]
        exact not_lt_of_ge (hpos p hp).2
      omega
    have hjnb : j < c s₁ t₁ s₂ t₂ T k - 1 := by omega
    have hjτ : τ s₁ t₁ s₂ t₂ T k j < p.2 := by
      have hmin := Nat.find_min hex (show j < Nat.find hex by omega)
      exact not_not.mp hmin
    have hspec := Nat.find_spec hex
    rw [hj] at hspec
    have hpi : p.2 ≤ τ s₁ t₁ s₂ t₂ T k (j + 1) := le_of_not_gt hspec
    refine ⟨(⟨p.1.1, hx⟩, p.1.2, ⟨j, hjnb⟩), ?_, ?_⟩
    · rfl
    · exact ⟨hjτ, hpi⟩
  · apply hP.eventually_all.mpr
    intro p _
    apply hP.eventually_all.mpr
    intro r _
    by_cases h : p.2 < r.2
    · have ht : Tendsto (fun k => p.2 + mesh 0 T k + mesh 0 T k) atTop (𝓝 p.2) := by
        simpa only [add_zero] using
          ((tendsto_const_nhds (x := p.2)).add (mesh_small 0 T)).add (mesh_small 0 T)
      exact (ht.eventually (gt_mem_nhds h)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h' => (h h').elim

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- Sampled bit vector at level k. -/
def gSample (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) (N : Ω → Counts) (B : Ω → Bits) (ω : Ω) :
    GIndex s₁ t₁ s₂ t₂ T k → Bool :=
  fun i => gBits s₁ t₁ s₂ t₂ T k (N ω) (B ω) i

omit [IsProbabilityMeasure P] in
lemma gSample_meas (hc : MarkedClocks α P N B) (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) :
    Measurable (gSample s₁ t₁ s₂ t₂ T k N B) := by
  apply Measurable.of_eval
  intro i
  have h := (measurable_pi_apply (gindex i)).comp
    ((onGrid_meas (τ s₁ t₁ s₂ t₂ T k)).comp (clocks_meas hc))
  exact (measurable_of_countable (fun x : ℕ => decide (x ≠ 0))).comp h

lemma gSample_indep (hc : MarkedClocks α P N B) (s₁ t₁ s₂ t₂ T : Time) (k : ℕ) :
    iIndepFun (fun i ω => gSample s₁ t₁ s₂ t₂ T k N B ω i) P := by
  have h := (onGrid_indep hc (tau_mono s₁ t₁ s₂ t₂ T k)).precomp
    (gindex_inj s₁ t₁ s₂ t₂ T k)
  exact h.comp (fun _ (x : ℕ) => decide (x ≠ 0)) (fun _ => measurable_of_countable _)

end DisjCert

end TetrominoDeposition.Cell
