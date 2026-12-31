/-
Le Chen. I5, Chapter 20. Port of SQ1 Q6e, Chapter 20, with moves of reward 3/4. Adapts
Cell/PowerRate{Trace,Calm}.
-/
module

public import TetrominoDeposition.Cell.PowerRateClosure
public import TetrominoDeposition.Sh.UprightRate.DisjointBasic
public import TetrominoDeposition.Sh.UprightRate.UpperTube
public import TetrominoDeposition.Sh.UprightRate.ReturnWeight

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

namespace Upper

open Cell Cell.Competition Cell.Extra Function BarTest
open Anchor (pre span_pre)

open Shells

variable {n : Counts} {B : Bits} {a b u v T : Time} {Λ : Finset ℤ} {J : List Key} {i : ℤ} {K : ℕ}

theorem path_start (hn : good n) (hab : a ≤ b) (hJ : schedule n Λ a b J)
    (hΛ : Finset.Icc (i - 4 * K) (i + 4 * K) ⊆ Λ) (hk : ¬ chain n a K i (Ioc a b))
    (g : Profile ℝ) :
    ∃ p : History, path n (pre b) (pre a) p ∧ p.start = i ∧
      p.finish = pathEnd (letters full J) g i ∧
      g p.finish + pay p = (letters full J).foldr readRow g i ∧
      |pathEnd (letters full J) g i - i| ≤ 4 * (K : ℤ) := by
  obtain ⟨z, hz⟩ : ∃ z, z = pathEnd (letters full J) g i := ⟨_, rfl⟩
  rw [← hz]
  let f : Profile ℝ := Function.update g z (g z + 1)
  have e1 := paid_word hn hab hJ hΛ hk g
  have e2 := paid_word hn hab hJ hΛ hk f
  have tr := fold_transfer (letters full J) g f i 1 (by rw [← hz]; simp [f])
  rw [← readRow_eq] at e1 e2
  have M := (((pathMaxima (3/4) ⟨by norm_num,by norm_num⟩).2 n hn full).2 a b hab i).2.2.2
  obtain ⟨x,w,cs,hm,hval⟩ := (M f).1
  have hg := (M g).2 ⟨x,w,cs,hm,rfl⟩
  have hx : x = z := by
    by_contra hne
    have e : f x = g x := by simp [f,hne]
    linarith only [hg, e, hval, e1, e2, tr]
  subst x
  obtain ⟨p,hp,hi,hx,_,hv⟩ := (PathProof.moves_iff hn hab).mp hm
  refine ⟨p,hp,hi,hx,?_,?_⟩
  · rw [hx,hv]
    have e : f z = g z + 1 := by simp [f]
    linarith only [hg, e, hval, e1, e2, tr]
  · have hr := ((PathProof.geometry.2 n hn).2 _ _ (span_pre hab)).2.2 p hp |>.2.2.2.1
    have hl := (Link.short_history hn hab hp hi hk).1
    rw [hi,hx] at hr
    have hl' : (p.steps.length : ℤ) ≤ K := by exact_mod_cast hl
    omega

variable (d : ℤ) (L : ℕ)

lemma height_word (hn : good n) (hΛ : Finset.Icc (i - 4 * K) (i + 4 * K) ⊆ Finset.Ico d (d + L))
    (hk : ¬ chain n 0 K i (Ioc 0 u)) (g : Profile ℝ) :
    Sh.run (3/4) n full 0 g u i = (wordIn d L n full 0 u).foldr readRow g i := by
  rw [readRow_eq]
  exact paid_word hn zero_le (boxSched_spec d L hn.1 0 u) hΛ hk g

def site (n : Counts) (B : Bits) (T : Time) (g : Profile ℝ) (y : ℤ) (u : Time) : ℤ :=
  pathEnd (wordIn d L n B u T) ((wordIn d L n B 0 u).foldr readRow g) y

/-- The path passes through its site at a later time. -/
lemma site_step (hn : regular n) (B : Bits) (g : Profile ℝ) (y : ℤ) (hav : a ≤ v) (hvT : v ≤ T) :
    site d L n B T g y a = pathEnd (wordIn d L n B a v) ((wordIn d L n B 0 a).foldr readRow g)
      (site d L n B T g y v) := by
  rw [site, site, wordIn_append d L hn B hav hvT, pathEnd_append,
    wordIn_append d L hn B (zero_le : (0 : Time) ≤ a) hav, List.foldr_append]

theorem site_passage (hn : good n) (g : Profile ℝ) (y : ℤ) (hav : a ≤ v) (hvT : v ≤ T)
    (hΛv : Finset.Icc (site d L n full T g y v - 4 * K) (site d L n full T g y v + 4 * K) ⊆
      Finset.Ico d (d + L))
    (hΛa : Finset.Icc (site d L n full T g y a - 4 * K) (site d L n full T g y a + 4 * K) ⊆
      Finset.Ico d (d + L))
    (hkv : ¬ chain n 0 K (site d L n full T g y v) (Ioc 0 v))
    (hka : ¬ chain n 0 K (site d L n full T g y a) (Ioc 0 a)) :

    ∃ p : History, path n (pre v) (pre a) p ∧
      p.start = site d L n full T g y v ∧ p.finish = site d L n full T g y a ∧
      Sh.run (3/4) n full 0 g a p.finish + pay p =
        Sh.run (3/4) n full 0 g v p.start := by
  have hkw : ¬ chain n a K (site d L n full T g y v) (Ioc a v) := fun hc =>
    hkv (chain_mono (chain_base zero_le hc) (Ioc_subset_Ioc_left zero_le))
  obtain ⟨p,hp,hi,hx,hval,-⟩ := path_start hn hav (boxSched_spec d L hn.1 a v) hΛv hkw
    ((wordIn d L n full 0 a).foldr readRow g)
  refine ⟨p,hp,hi,?_,?_⟩
  · rw [site_step d L hn.1 full g y hav hvT]
    exact hx
  · have ex : p.finish = site d L n full T g y a := by
      rw [site_step d L hn.1 full g y hav hvT]
      exact hx
    rw [hi,ex, height_word d L hn hΛa hka g, height_word d L hn hΛv hkv g,
      wordIn_append d L hn.1 full (zero_le : (0 : Time) ≤ a) hav, List.foldr_append]
    rw [← ex]
    exact hval

theorem site_near (hn : good n) (g : Profile ℝ) (y : ℤ) (hav : a ≤ v) (hvT : v ≤ T)
    (hΛv : Finset.Icc (site d L n full T g y v - 4 * K) (site d L n full T g y v + 4 * K) ⊆
      Finset.Ico d (d + L))
    (hkw : ¬ chain n a K (site d L n full T g y v) (Ioc a v)) :
    |site d L n full T g y a - site d L n full T g y v| ≤ 4 * (K : ℤ) := by
  obtain ⟨_, -, -, -, -, near⟩ := path_start hn hav (boxSched_spec d L hn.1 a v) hΛv hkw
    ((wordIn d L n full 0 a).foldr readRow g)
  rw [site_step d L hn.1 full g y hav hvT]
  exact near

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

lemma site_self (hn : regular n) (B : Bits) (T : Time) (g : Profile ℝ) (y : ℤ) :
    site d L n B T g y T = y := by
  rw [site, wordIn_self d L hn B T]
  rfl

lemma run_free (hn : good n) (v : Time) (x : ℤ) :
    Sh.run (3/4) n full 0 (initialLine 0) v x = free n v x := by
  simpa only [straight, zero_mul, sub_zero, free, initialWindow] using
    (straight_eq (s:=0) hn (show (0 : Time) ≤ v from bot_le) x 0)

structure Calm (n : Counts) (k m K D r₀ : ℕ) (vel δ : ℝ) : Prop where
  deep : ∀ x : ℤ, |x| ≤ 4 * (K : ℤ) → ¬ chain n 0 K x (Ioc 0 (horizon k m))
  short : ∀ a : ℕ, a ≤ m * k → ∀ x : ℤ, |x| ≤ 4 * (K : ℤ) →
    ¬ chain n (a : Time) D x (Ioc (a : Time) ((a + r₀ : ℕ) : Time))
  straight : ∀ j < m, ∀ r : ℕ, r₀ ≤ r → r ≤ k → ∀ i : ℤ, |i| ≤ 4 * (K : ℤ) →
    ¬ segmentFailure n vel (((j + 1) * k : ℕ) : Time) (r : Time) i δ

/-- On calm clocks whose height at the origin is at least c₀, the field is in
the set of the pigeonhole: the path scores c₀, stays in the box, and moves at
most w₀ inside each segment. -/
theorem calm_conf (hn : good n) {k m K D r₀ w₀ : ℕ} {vel δ c₀ : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hr₀ : 1 ≤ r₀) (hr₀k : r₀ ≤ k) (hDK : D ≤ K) (hδ : 0 ≤ δ)
    (hbox : Finset.Icc (-(8 * K : ℤ)) (8 * K) ⊆ Finset.Ico d (d + L))
    (hw : 2 * (4 * (D : ℝ) + δ * k) ≤ w₀)
    (hc : Calm n k m K D r₀ vel δ)
    (hscore : c₀ ≤ Sh.run (3/4) n full 0 (initialLine 0) (horizon k m) 0) :
    fieldOf n full ∈ confSet d L k m w₀ (initialLine 0) 0 c₀ := by
  have hreg := hn.1
  have boxOf : ∀ (x : ℤ) (K' : ℕ), |x| ≤ 4 * (K : ℤ) → K' ≤ K →
      Finset.Icc (x - 4 * (K' : ℤ)) (x + 4 * (K' : ℤ)) ⊆ Finset.Ico d (d + L) := by
    intro x K' hx hK'
    refine subset_trans (fun z hz => ?_) hbox
    rw [Finset.mem_Icc] at hz ⊢
    have ax := abs_le.mp hx
    have hK'' : (K' : ℤ) ≤ K := by exact_mod_cast hK'
    constructor <;> omega
  have small : ∀ u : Time, u ≤ horizon k m → |site d L n full (horizon k m) (initialLine 0) 0 u| ≤
      4 * (K : ℤ) := by
    intro u hu
    have h0 := site_near d L (K := K) hn (initialLine 0) 0 hu le_rfl
      (by rw [site_self d L hreg]; exact boxOf 0 K (by simp) le_rfl)
      (by
        rw [site_self d L hreg]
        exact fun hc' => hc.deep 0 (by simp)
          (chain_mono (chain_base zero_le hc') (Ioc_subset_Ioc_left zero_le)))
    rwa [site_self d L hreg, sub_zero] at h0
  have cx := clean_field hreg full
  have claim : ∀ p ∈ pairs d L k m (initialLine 0) 0 (fieldOf n full),
      |((p.1 : ℤ) : ℝ) - ((site d L n full (horizon k m) (initialLine 0) 0
        (((p.2 + 1) * k : ℕ) : Time) : ℤ) : ℝ)| ≤ 4 * (D : ℝ) + δ * k := by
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
    obtain ⟨z, hz, hi, hf, hval⟩ := site_passage d L (K := K) hn (initialLine 0) 0 habT hbT
      (boxOf _ K sb le_rfl) (boxOf _ K sa le_rfl)
      (fun h => hc.deep _ sb (chain_mono h (Ioc_subset_Ioc_right hbT)))
      (fun h => hc.deep _ sa (chain_mono h (Ioc_subset_Ioc_right haT)))
    have hsub : (((p.2 + 1) * k : ℕ) : Time) - (r : Time) = (a : Time) := by
      rw [← hab, Nat.cast_add, add_tsub_cancel_right]
    have far : |((site d L n full (horizon k m) (initialLine 0) 0 (a : Time) : ℤ) : ℝ) -
        ((site d L n full (horizon k m) (initialLine 0) 0 (((p.2 + 1) * k : ℕ) : Time) : ℤ) : ℝ)| ≤
        δ * (((r : ℕ) : Time) : ℝ) := by
      by_contra hbig
      refine hc.straight p.2 (by omega) r hr1 hr2 _ sb ?_
      obtain ⟨q,hq,hx,hv⟩ :=
        (Return.flat_max hn (s:=0) (t:=(a : Time))
          bot_le z.finish).1
      have hj := Link.concatenate hz hq hx.symm
      refine ⟨z.join q,hj.1,hi,?_,Or.inl ?_⟩
      · rw [run_free hn, run_free hn] at hval
        change pay q = free n (a : Time) z.finish at hv
        rw [hj.2.2, hv, add_comm, hval, hi]
      · rw [hsub, CuttingPlanarity.join_left hz.1 hq.1
          (hz.2.2.trans hq.2.1.symm) hz.2.2.symm.le, ← hz.2.2]
        change _ < |(z.finish : ℝ) - _|
        rw [hf]
        exact not_le.mp hbig
    have near := site_near d L (K := D) hn (initialLine 0) 0 hau huT (boxOf _ D su hDK)
      (fun h => hc.short a ((Nat.le_add_right a r).trans (hab.le.trans hmk)) _ su
        (chain_mono h (Ioc_subset_Ioc_right hua)))
    have nearR : |((site d L n full (horizon k m) (initialLine 0) 0 (a : Time) : ℤ) : ℝ) -
        ((site d L n full (horizon k m) (initialLine 0) 0 u : ℤ) : ℝ)| ≤ 4 * (D : ℝ) := by
      exact_mod_cast near
    have rk : (((r : ℕ) : Time) : ℝ) ≤ k := by exact_mod_cast hr2
    have dk : δ * (((r : ℕ) : Time) : ℝ) ≤ δ * k := mul_le_mul_of_nonneg_left rk hδ
    have t1 := abs_le.mp far
    have t2 := abs_le.mp nearR
    rw [hx, abs_le]
    constructor <;> linarith only [t1.1, t1.2, t2.1, t2.2, dk]
  change _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [wordAt_field d L hreg full]
    exact hscore.trans (le_of_eq (height_word d L (K := K) hn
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

end Upper

end TetrominoDeposition.Sh.Upright.Gain
