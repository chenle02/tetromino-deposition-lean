/-
Le Chen. The calm clocks: no deep search over the horizon, no search of depth D on a short
window after an integer time, and no strayed passage at the ends of the segments. On calm
clocks the path of the box word moves little inside each segment, so the field is in the set
of the pigeonhole. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerRatePigeon
public import TetrominoDeposition.Cell.PowerRateTrace

@[expose] public section
noncomputable section

open Function Set
open scoped NNReal

namespace TetrominoDeposition.Cell.Extra

open Graphical Competition Traced

/-! ### The pairs of a path as sites at times -/

/-- A pair of a path splits the word: the site is the bottom of the path of the
later part, whose segments are not below the pair's, over the earlier part,
whose segments are not above it. -/
lemma segSites_split {W : List (Letter × ℕ)} {J : ℕ} (sorted : W.Pairwise fun a b => b.2 ≤ a.2)
    (h : Profile ℝ) (y : ℤ) (hJ : ∀ a ∈ W, a.2 ≤ J) :
    ∀ p ∈ segSites W h y J, ∃ W₁ W₂, W = W₁ ++ W₂ ∧
      p.1 = pathEnd (W₁.map Prod.fst) ((W₂.map Prod.fst).foldr readRow h) y ∧
      (∀ a ∈ W₂, a.2 ≤ p.2) ∧ (∀ a ∈ W₁, p.2 ≤ a.2) ∧ p.2 ≤ J := by
  induction W generalizing y J with
  | nil =>
    intro p hp
    simp only [segSites, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    exact ⟨[], [], rfl, rfl, by simp, by simp, Nat.lt_succ_iff.mp hj⟩
  | cons zj W ih =>
    intro p hp
    rw [List.pairwise_cons] at sorted
    simp only [segSites, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hp
    rcases hp with ⟨j, ⟨hj, hz⟩, rfl⟩ | hp
    · refine ⟨[], zj :: W, rfl, rfl, ?_, by simp, Nat.lt_succ_iff.mp hj⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hz
      · exact (sorted.1 a ha).trans hz
    · obtain ⟨W₁, W₂, e, hx, h2, h1, hle⟩ := ih sorted.2
        (pathBelow zj.1 ((W.map Prod.fst).foldr readRow h) y) (J := zj.2) sorted.1 p hp
      subst e
      refine ⟨zj :: W₁, W₂, rfl, ?_, h2, ?_, hle.trans (hJ zj (by simp))⟩
      · rw [hx, List.map_cons, pathEnd, List.map_append, List.foldr_append]
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hle
        · exact h1 a ha

/-- Every site of the path is the site of a pair. -/
lemma pathSites_segs {W : List (Letter × ℕ)} {J : ℕ} (sorted : W.Pairwise fun a b => b.2 ≤ a.2)
    (h : Profile ℝ) (y : ℤ) (hJ : ∀ a ∈ W, a.2 ≤ J) :
    ∀ i ∈ pathSites (W.map Prod.fst) h y, ∃ j, (i, j) ∈ segSites W h y J := by
  induction W generalizing y J with
  | nil =>
    intro i hi
    simp only [List.map_nil, pathSites, List.mem_cons, List.not_mem_nil, or_false] at hi
    exact ⟨J, hi ▸ segSites_top h y hJ⟩
  | cons zj W ih =>
    intro i hi
    rw [List.pairwise_cons] at sorted
    simp only [List.map_cons, pathSites, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact ⟨J, segSites_top h i hJ⟩
    · obtain ⟨j, hj⟩ := ih sorted.2 _ (J := zj.2) sorted.1 i hi
      exact ⟨j, by simp only [segSites, List.mem_append]; exact Or.inr hj⟩

variable (d : ℤ) (L : ℕ) {n : Counts} {B : Bits}

lemma keys_box (hn : regular n) (B : Bits) (T : Time) :
    keysTimed d L (fieldOf n B) T = boxTimed d L n B 0 T :=
  timed_same (keys_timed d L (clean_field hn B) T) (boxTimed_spec d L hn B 0 T)
    fun _ _ _ => Iff.rfl

/-- The site of a pair of the field's path is the site of the path at a time
of the pair's segment, its two ends included. -/
theorem pair_time (hn : regular n) {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (g : Profile ℝ) (y : ℤ) :
    ∀ p ∈ pairs d L k m g y (fieldOf n B), ∃ u : Time, ((p.2 * k : ℕ) : Time) ≤ u ∧
      u ≤ (((p.2 + 1) * k : ℕ) : Time) ∧ u ≤ horizon k m ∧ p.2 + 1 ≤ m ∧
      p.1 = site d L n B (horizon k m) g y u := by
  intro p hp
  have gQ := boxTimed_spec d L hn B 0 (horizon k m)
  have sorted : (wordSeg d L (horizon k m) k (fieldOf n B)).Pairwise fun a b => b.2 ≤ a.2 := by
    rw [wordSeg, keys_box d L hn B]
    exact List.pairwise_map.mpr (gQ.1.imp fun h => seg_mono k h.le)
  have hJ : ∀ a ∈ wordSeg d L (horizon k m) k (fieldOf n B), a.2 ≤ seg k (horizon k m) := by
    rw [wordSeg, keys_box d L hn B]
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact seg_mono k ((gQ.2 q).mp hq).2.1.2
  obtain ⟨W₁, W₂, e, hx, h2, h1, hle⟩ := segSites_split sorted g y hJ p hp
  rw [wordSeg, keys_box d L hn B] at e
  obtain ⟨Q₁, Q₂, eQ, rfl, rfl⟩ := List.map_eq_append_iff.mp e
  rw [eQ] at gQ
  obtain ⟨pw1, pw2, cross⟩ := List.pairwise_append.mp gQ.1
  have hjm : p.2 + 1 ≤ m := by
    have := seg_mul hk hm
    omega
  have lateSeg : ∀ q ∈ Q₁, ((p.2 * k : ℕ) : Time) < q.2 := by
    intro q hq
    have pos : 0 < q.2 := ((gQ.2 q).mp (List.mem_append_left _ hq)).2.1.1
    have s1 := (seg_spec hk pos).1
    have s2 : p.2 ≤ seg k q.2 := h1 _ (List.mem_map_of_mem hq)
    have s3 : ((p.2 * k : ℕ) : ℝ) ≤ ((seg k q.2 * k : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_right k s2)
    have : ((p.2 * k : ℕ) : ℝ) < (q.2 : ℝ) := lt_of_le_of_lt s3 s1
    exact_mod_cast this
  obtain ⟨t₂, e2, l2, b2, bT⟩ : ∃ t₂ : Time, (∀ q ∈ Q₂, q.2 ≤ t₂) ∧ (∀ q ∈ Q₁, t₂ < q.2) ∧
      t₂ ≤ (((p.2 + 1) * k : ℕ) : Time) ∧ t₂ ≤ horizon k m := by
    rcases Q₂ with _ | ⟨q₂, Q₂⟩
    · exact ⟨0, by simp, fun q hq => ((gQ.2 q).mp (List.mem_append_left _ hq)).2.1.1,
        zero_le, zero_le⟩
    · have m2 := (gQ.2 q₂).mp (List.mem_append_right _ (by simp))
      refine ⟨q₂.2, ?_, fun q hq => cross q hq q₂ (by simp), ?_, m2.2.1.2⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact le_rfl
        · exact ((List.pairwise_cons.mp pw2).1 q hq).le
      · have s1 := (seg_spec hk m2.2.1.1).2
        have s2 : seg k q₂.2 ≤ p.2 := h2 _ (List.mem_map_of_mem (by simp))
        have s3 : (((seg k q₂.2 + 1) * k : ℕ) : ℝ) ≤ (((p.2 + 1) * k : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.mul_le_mul_right k (by omega))
        have : (q₂.2 : ℝ) ≤ (((p.2 + 1) * k : ℕ) : ℝ) := s1.trans s3
        exact_mod_cast this
  have hjT : ((p.2 * k : ℕ) : Time) ≤ horizon k m :=
    Nat.cast_le.mpr (Nat.mul_le_mul_right k (by omega))
  refine ⟨max t₂ ((p.2 * k : ℕ) : Time), le_max_right _ _,
    max_le b2 (Nat.cast_le.mpr (Nat.mul_le_mul_right k (Nat.le_succ _))), max_le bT hjT, hjm, ?_⟩
  have g1 : TimedList (Finset.Ico d (d + L)) (fieldOf n B)
      (Ioc (max t₂ ((p.2 * k : ℕ) : Time)) (horizon k m)) Q₁ := by
    refine ⟨pw1, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
    · have mq := (gQ.2 q).mp (List.mem_append_left _ hq)
      exact ⟨mq.1, ⟨max_lt (l2 q hq) (lateSeg q hq), mq.2.1.2⟩, mq.2.2⟩
    · have mq := (gQ.2 q).mpr ⟨hq.1, ⟨lt_of_le_of_lt zero_le hq.2.1.1, hq.2.1.2⟩, hq.2.2⟩
      rcases List.mem_append.mp mq with c | c
      · exact c
      · exact absurd ((e2 q c).trans (le_max_left _ _)) (not_le.mpr hq.2.1.1)
  have g2 : TimedList (Finset.Ico d (d + L)) (fieldOf n B)
      (Ioc 0 (max t₂ ((p.2 * k : ℕ) : Time))) Q₂ := by
    refine ⟨pw2, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
    · have mq := (gQ.2 q).mp (List.mem_append_right _ hq)
      exact ⟨mq.1, ⟨mq.2.1.1, (e2 q hq).trans (le_max_left _ _)⟩, mq.2.2⟩
    · have mq := (gQ.2 q).mpr ⟨hq.1, ⟨hq.2.1.1, hq.2.1.2.trans (max_le bT hjT)⟩, hq.2.2⟩
      rcases List.mem_append.mp mq with c | c
      · exact absurd hq.2.1.2 (not_le.mpr (max_lt (l2 q c) (lateSeg q c)))
      · exact c
  have e1 : Q₁ = boxTimed d L n B (max t₂ ((p.2 * k : ℕ) : Time)) (horizon k m) :=
    timed_same g1 (boxTimed_spec d L hn B _ _) fun _ _ _ => Iff.rfl
  have e2' : Q₂ = boxTimed d L n B 0 (max t₂ ((p.2 * k : ℕ) : Time)) :=
    timed_same g2 (boxTimed_spec d L hn B _ _) fun _ _ _ => Iff.rfl
  rw [hx, site, ← boxTimed_fst, ← boxTimed_fst, ← e1, ← e2', List.map_map, List.map_map]
  rfl

/-! ### The calm clocks -/

lemma wordSeg_sorted {x : ClockField} (hx : Clean x) (T : Time) (k : ℕ) :
    (wordSeg d L T k x).Pairwise fun a b => b.2 ≤ a.2 :=
  List.pairwise_map.mpr ((keys_timed d L hx T).1.imp fun h => seg_mono k h.le)

lemma wordSeg_le {x : ClockField} (hx : Clean x) (T : Time) (k : ℕ) :
    ∀ a ∈ wordSeg d L T k x, a.2 ≤ seg k T := by
  intro a ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
  exact seg_mono k (((keys_timed d L hx T).2 q).mp hq).2.1.2

lemma wordIn_self (hn : regular n) (B : Bits) (a : Time) : wordIn d L n B a a = [] := by
  have sp := boxSched_spec d L hn a a
  have e : boxSched d L n a a = [] := List.eq_nil_iff_forall_not_mem.mpr fun z hz => by
    have := ((sp.1 z).mp hz).2
    omega
  rw [wordIn, e]
  rfl

lemma site_self (hn : regular n) (B : Bits) (T : Time) (g : Profile ℝ) (y : ℤ) :
    site d L n B T g y T = y := by
  rw [site, wordIn_self d L hn B T]
  rfl

/-- For a time u of the segment j, its ends included: an integer lookback r in
[r₀, k] from the end of the segment to an integer time a ≤ u ≤ a + r₀. -/
lemma lookback {k r₀ j : ℕ} (hr₀ : 1 ≤ r₀) (hr₀k : r₀ ≤ k) {u : Time}
    (h1 : ((j * k : ℕ) : Time) ≤ u) (h2 : u ≤ (((j + 1) * k : ℕ) : Time)) :
    ∃ r a : ℕ, r₀ ≤ r ∧ r ≤ k ∧ a + r = (j + 1) * k ∧ (a : Time) ≤ u ∧
      u ≤ ((a + r₀ : ℕ) : Time) := by
  have h1r : ((j * k : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast h1
  have h2r : (u : ℝ) ≤ (((j + 1) * k : ℕ) : ℝ) := by exact_mod_cast h2
  have ek : (((j + 1) * k : ℕ) : ℝ) = ((j * k : ℕ) : ℝ) + k := by push_cast; ring
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈(((j + 1) * k : ℕ) : ℝ) - u⌉₊ := ⟨_, rfl⟩
  have c1 : (((j + 1) * k : ℕ) : ℝ) - u ≤ c := hc ▸ Nat.le_ceil _
  have c2 : (c : ℝ) < (((j + 1) * k : ℕ) : ℝ) - u + 1 :=
    hc ▸ Nat.ceil_lt_add_one (by linarith only [h2r])
  have ck : c ≤ k := by
    rw [hc]
    exact Nat.ceil_le.mpr (by linarith only [h1r, ek])
  have hrk : max r₀ c ≤ k := max_le hr₀k ck
  have hab : (j + 1) * k - max r₀ c + max r₀ c = (j + 1) * k :=
    Nat.sub_add_cancel (hrk.trans (Nat.le_mul_of_pos_left k (Nat.succ_pos j)))
  have har : (((j + 1) * k - max r₀ c : ℕ) : ℝ) + ((max r₀ c : ℕ) : ℝ) =
      (((j + 1) * k : ℕ) : ℝ) := by exact_mod_cast hab
  have rc : (c : ℝ) ≤ ((max r₀ c : ℕ) : ℝ) := by exact_mod_cast le_max_right r₀ c
  have r1 : (1 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  refine ⟨max r₀ c, (j + 1) * k - max r₀ c, le_max_left _ _, hrk, hab, ?_, ?_⟩
  · have : (((j + 1) * k - max r₀ c : ℕ) : ℝ) ≤ (u : ℝ) := by linarith only [har, rc, c1]
    exact_mod_cast this
  · have : (u : ℝ) ≤ (((j + 1) * k - max r₀ c : ℕ) : ℝ) + r₀ := by
      rcases le_total r₀ c with g | g
      · have e : ((max r₀ c : ℕ) : ℝ) = c := by rw [max_eq_right g]
        linarith only [har, e, c2, r1]
      · have e : ((max r₀ c : ℕ) : ℝ) = r₀ := by rw [max_eq_left g]
        linarith only [har, e, h2r]
    exact_mod_cast this

/-- The calm clocks over m segments of length k: no search of depth K over the
horizon, no search of depth D on a window of length r₀ after an integer time,
both at the sites within 4K, and no strayed passage at the ends of the
segments for the integer lookbacks in [r₀, k]. -/
structure Calm (n : Counts) (B : Bits) (k m K D r₀ : ℕ) (vel δ : ℝ) : Prop where
  deep : ∀ x : ℤ, |x| ≤ 4 * (K : ℤ) → ¬ chain n 0 K x (Ioc 0 (horizon k m))
  short : ∀ a : ℕ, a ≤ m * k → ∀ x : ℤ, |x| ≤ 4 * (K : ℤ) →
    ¬ chain n (a : Time) D x (Ioc (a : Time) ((a + r₀ : ℕ) : Time))
  straight : ∀ j < m, ∀ r : ℕ, r₀ ≤ r → r ≤ k → ∀ i : ℤ, |i| ≤ 4 * (K : ℤ) →
    ¬ Strayed n B vel (((j + 1) * k : ℕ) : Time) (r : Time) i δ

/-- On calm clocks whose height at the origin is at least c₀, the field is in
the set of the pigeonhole: the path scores c₀, stays in the box, and moves at
most w₀ inside each segment. -/
theorem calm_conf (hn : good n) {k m K D r₀ w₀ : ℕ} {vel δ c₀ : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hr₀ : 1 ≤ r₀) (hr₀k : r₀ ≤ k) (hDK : D ≤ K) (hδ : 0 ≤ δ)
    (hbox : Finset.Icc (-(8 * K : ℤ)) (8 * K) ⊆ Finset.Ico d (d + L))
    (hw : 2 * (4 * (D : ℝ) + δ * k) ≤ w₀)
    (hc : Calm n B k m K D r₀ vel δ)
    (hscore : c₀ ≤ flow realStep n (marks B) 0 (initialLine 0) (horizon k m) 0) :
    fieldOf n B ∈ confSet d L k m w₀ (initialLine 0) 0 c₀ := by
  have hreg := hn.1
  have boxOf : ∀ (x : ℤ) (K' : ℕ), |x| ≤ 4 * (K : ℤ) → K' ≤ K →
      Finset.Icc (x - 4 * (K' : ℤ)) (x + 4 * (K' : ℤ)) ⊆ Finset.Ico d (d + L) := by
    intro x K' hx hK'
    refine subset_trans (fun z hz => ?_) hbox
    rw [Finset.mem_Icc] at hz ⊢
    have ax := abs_le.mp hx
    have hK'' : (K' : ℤ) ≤ K := by exact_mod_cast hK'
    constructor <;> omega
  have small : ∀ u : Time, u ≤ horizon k m → |site d L n B (horizon k m) (initialLine 0) 0 u| ≤ 4 * (K : ℤ) := by
    intro u hu
    have h0 := site_near d L (B := B) (K := K) hn (initialLine 0) 0 hu le_rfl
      (by rw [site_self d L hreg]; exact boxOf 0 K (by simp) le_rfl)
      (by
        rw [site_self d L hreg]
        exact fun hc' => hc.deep 0 (by simp)
          (chain_mono (chain_base zero_le hc') (Ioc_subset_Ioc_left zero_le)))
    rwa [site_self d L hreg, sub_zero] at h0
  have cx := clean_field hreg B
  have claim : ∀ p ∈ pairs d L k m (initialLine 0) 0 (fieldOf n B),
      |((p.1 : ℤ) : ℝ) - ((site d L n B (horizon k m) (initialLine 0) 0 (((p.2 + 1) * k : ℕ) : Time) : ℤ) : ℝ)| ≤ 4 * (D : ℝ) + δ * k := by
    intro p hp
    obtain ⟨u, hu1, hu2, huT, hjm, hx⟩ := pair_time d L hreg hk hm (initialLine 0) 0 p hp
    obtain ⟨r, a, hr1, hr2, hab, hau, hua⟩ := lookback hr₀ hr₀k hu1 hu2
    have hmk : (p.2 + 1) * k ≤ m * k := Nat.mul_le_mul_right k hjm
    have hbT : (((p.2 + 1) * k : ℕ) : Time) ≤ horizon k m := Nat.cast_le.mpr hmk
    have habT : (a : Time) ≤ (((p.2 + 1) * k : ℕ) : Time) :=
      Nat.cast_le.mpr ((Nat.le_add_right a r).trans hab.le)
    have haT : (a : Time) ≤ horizon k m := habT.trans hbT
    have sa := small (a : Time) haT
    have sb := small (((p.2 + 1) * k : ℕ) : Time) hbT
    have su := small u huT
    obtain ⟨q, hq, hval⟩ := site_passage d L (B := B) (K := K) hn (initialLine 0) 0 habT hbT
      (boxOf _ K sb le_rfl) (boxOf _ K sa le_rfl)
      (fun h => hc.deep _ sb (chain_mono h (Ioc_subset_Ioc_right hbT)))
      (fun h => hc.deep _ sa (chain_mono h (Ioc_subset_Ioc_right haT)))
    have hsub : (((p.2 + 1) * k : ℕ) : Time) - (r : Time) = (a : Time) := by
      rw [← hab, Nat.cast_add, add_tsub_cancel_right]
    have far : |((site d L n B (horizon k m) (initialLine 0) 0 (a : Time) : ℤ) : ℝ) - ((site d L n B (horizon k m) (initialLine 0) 0 (((p.2 + 1) * k : ℕ) : Time) : ℤ) : ℝ)| ≤
        δ * (((r : ℕ) : Time) : ℝ) := by
      by_contra hbig
      refine hc.straight p.2 (by omega) r hr1 hr2 _ sb ?_
      unfold Strayed
      refine ⟨site d L n B (horizon k m) (initialLine 0) 0 (a : Time), q, ?_, ?_, Or.inl (not_le.mp hbig)⟩
      · rw [hsub]
        exact hq
      · rw [hsub]
        exact hval
    have near := site_near d L (B := B) (K := D) hn (initialLine 0) 0 hau huT (boxOf _ D su hDK)
      (fun h => hc.short a ((Nat.le_add_right a r).trans (hab.le.trans hmk)) _ su
        (chain_mono h (Ioc_subset_Ioc_right hua)))
    have nearR : |((site d L n B (horizon k m) (initialLine 0) 0 (a : Time) : ℤ) : ℝ) - ((site d L n B (horizon k m) (initialLine 0) 0 u : ℤ) : ℝ)| ≤ 4 * (D : ℝ) := by
      exact_mod_cast near
    have rk : (((r : ℕ) : Time) : ℝ) ≤ k := by exact_mod_cast hr2
    have dk : δ * (((r : ℕ) : Time) : ℝ) ≤ δ * k := mul_le_mul_of_nonneg_left rk hδ
    have t1 := abs_le.mp far
    have t2 := abs_le.mp nearR
    rw [hx, abs_le]
    constructor <;> linarith only [t1.1, t1.2, t2.1, t2.2, dk]
  change _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [wordAt_field d L hreg B]
    exact hscore.trans (le_of_eq (height_word d L (B := B) (K := K) hn
      (boxOf 0 K (by simp) le_rfl) (hc.deep 0 (by simp)) (initialLine 0)))
  · intro i hi
    rw [← wordSeg_fst d L (horizon k m) k] at hi
    obtain ⟨j, hj⟩ := pathSites_segs (wordSeg_sorted d L cx _ k) (initialLine 0) 0
      (wordSeg_le d L cx _ k) i hi
    obtain ⟨u, -, -, huT, -, hx⟩ := pair_time d L hreg hk hm (initialLine 0) 0 (i, j) hj
    have su := abs_le.mp (small u huT)
    rw [← hx] at su
    exact hbox (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · intro p hp p' hp' hseg
    have c1 := abs_le.mp (claim p hp)
    have c2 := abs_le.mp (claim p' hp')
    rw [hseg] at c1
    have : |((p.1 : ℤ) : ℝ) - ((p'.1 : ℤ) : ℝ)| ≤ (w₀ : ℝ) := by
      rw [abs_le]
      constructor <;> linarith only [c1.1, c1.2, c2.1, c2.2, hw]
    exact_mod_cast this

end TetrominoDeposition.Cell.Extra
