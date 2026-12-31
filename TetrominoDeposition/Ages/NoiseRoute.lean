/-
Le Chen. The greedy path is a route. Read from the output, the route stays at every ring of
its current site and moves one site towards the start at the latest sticky arrival. Each stay
pays one, so the weight is at least the number of supported rings along the path. A staircase
of sticky arrivals makes all the moves possible. Book, Chapter 14. Part of the proof of
NoiseSupply.
-/
module

public import TetrominoDeposition.Ages.NoiseGreedy
public import TetrominoDeposition.Ages.InsertRoute

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ages.Noise

open Graphical Cell _root_.TetrominoDeposition.Ages.Insert

variable {n e : Counts} {b : Bits} {f : ℕ → ℤ} {T : Time}

/-- A staircase of sticky arrivals strictly before `v` lets the greedy path
make all its moves. -/
lemma stair_greedy {x : ClockField} (hx : ∀ j, x (j,true) = e j) (he : regular e) :
    ∀ (k : ℕ) (f : ℕ → ℤ) (t v : Time), stair x 0 k f t → t < v → v ≤ T →
      0 < top e f T v k := by
  intro k
  induction k with
  | zero => intro f t v _ htv _; exact lt_of_le_of_lt zero_le htv
  | succ k ih =>
    intro f t v hs htv hvT
    obtain ⟨q, hq, hlt⟩ := hs
    rw [hx] at hlt
    have hm := (he (f 0)).2.1
    have hiT : e (f 0) (trialTime q) < e (f 0) T := hlt.trans_le (hm (htv.le.trans hvT))
    have hr := (arrival_spec he hiT).1
    have hqr : trialTime q < arrival e (f 0) T (e (f 0) (trialTime q)) :=
      before_arrival he hiT le_rfl
    have hrv : arrival e (f 0) T (e (f 0) (trialTime q)) < v :=
      (arrival_le hm hlt).trans_lt htv
    have hle := le_last he hr hrv (arrival_horizon _ _ _ _)
    rw [top_succ']
    exact ih _ _ _ hq (hqr.trans_le hle) ((last_le _ _ _ _).trans hvT)

/-- The same from `T` itself, when no sticky arrival of the output site is at `T`. -/
lemma stair_greedy_top {x : ClockField} (hx : ∀ j, x (j,true) = e j) (he : regular e)
    (hT : 0 < T) (hq : ¬ ring e (f 0) T) {m : ℕ} (hs : stair x 0 m f T) :
    0 < top e f T T m := by
  cases m with
  | zero => exact hT
  | succ k =>
    obtain ⟨q, hq', hlt⟩ := hs
    rw [hx] at hlt
    have hm := (he (f 0)).2.1
    have hr := (arrival_spec he hlt).1
    have hqr : trialTime q < arrival e (f 0) T (e (f 0) (trialTime q)) :=
      before_arrival he hlt le_rfl
    have hrv : arrival e (f 0) T (e (f 0) (trialTime q)) < T :=
      lt_of_le_of_ne (arrival_horizon _ _ _ _) fun h => hq (h ▸ hr)
    have hle := le_last he hr hrv (arrival_horizon _ _ _ _)
    rw [top_succ']
    exact stair_greedy hx he k _ _ _ hq' (hqr.trans_le hle) (last_le _ _ _ _)

lemma rings_finite (hn : regular n) (j : ℤ) {w : Set Time} (hw : w ⊆ Ioc 0 T)
    (p : Time → Prop) : {t | t ∈ w ∧ p t ∧ ring n j t}.Finite :=
  ((hn j).2.2.2.1 T).subset fun _ h => ⟨(hw h.1).2, h.2.2⟩

/-- A largest ring of a finite nonempty set of rings. -/
lemma exists_latest {R : Set Time} (hfin : R.Finite) (hne : R.Nonempty) :
    ∃ t ∈ R, ∀ s ∈ R, s ≤ t := by
  have hne' : hfin.toFinset.Nonempty := by simpa using hne
  exact ⟨hfin.toFinset.max' hne', by simpa using hfin.toFinset.max'_mem hne',
    fun s hs => hfin.toFinset.le_max' s (by simpa using hs)⟩

/-- Down to the ring `u` the route stays, which pays one per ring; at `u` it reads `c`. -/
lemma stays_step (hn : regular n) {j : ℤ} {u : Time} (hu : 0 < u) {g : Mark}
    (hf : fires n (marks b) j u g) {c : ℤ} (hc : c ∈ readers g) (hj : j - j ∈ footprint g)
    {cs : List ℤ} {y z : ℤ} (tail : Route n (marks b) 0 (j + c) (Ioo 0 u) cs y z) :
    ∀ (k : ℕ) (w : Set Time), u ∈ w → w ⊆ Ioc 0 T → (∀ t ∈ w, Ioo 0 t ⊆ w) →
      {t | t ∈ w ∧ u < t ∧ ring n j t}.ncard = k →
      ∃ cs', Route n (marks b) 0 j w cs' y (k + weight g (j - j) c + z) := by
  intro k
  induction k with
  | zero =>
    intro w huw hw _ hk
    have he := (Set.ncard_eq_zero (rings_finite hn j hw (u < ·))).mp hk
    refine ⟨c :: cs, ?_⟩
    rw [Nat.cast_zero, zero_add]
    refine Route.step huw hf hj (fun v hv hcv => ?_) hc tail
    by_contra hlt
    have hmem : v ∈ {t | t ∈ w ∧ u < t ∧ ring n j t} :=
      ⟨hv, lt_of_not_ge hlt, cover_iff.mp hcv⟩
    rw [he] at hmem
    exact hmem
  | succ k ih =>
    intro w huw hw hdown hk
    have hfin := rings_finite hn j hw (u < ·)
    have hne : {t | t ∈ w ∧ u < t ∧ ring n j t}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [hk]; exact Nat.succ_ne_zero k)
    obtain ⟨t, ⟨htw, hut, hrt⟩, hmax⟩ := exists_latest hfin hne
    have hset : {s | s ∈ Ioo 0 t ∧ u < s ∧ ring n j s} =
        {s | s ∈ w ∧ u < s ∧ ring n j s} \ {t} := by
      ext s
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨hs, hus, hrs⟩
        exact ⟨⟨hdown t htw hs, hus, hrs⟩, hs.2.ne⟩
      · rintro ⟨⟨hs, hus, hrs⟩, hst⟩
        exact ⟨⟨(hw hs).1, lt_of_le_of_ne (hmax s ⟨hs, hus, hrs⟩) hst⟩, hus, hrs⟩
    have hk' : {s | s ∈ Ioo 0 t ∧ u < s ∧ ring n j s}.ncard = k := by
      rw [hset, Set.ncard_sdiff_singleton_of_mem
        (show t ∈ {s | s ∈ w ∧ u < s ∧ ring n j s} from ⟨htw, hut, hrt⟩), hk]
      rfl
    obtain ⟨cs', hR⟩ := ih (Ioo 0 t) ⟨hu, hut⟩
      (fun s hs => ⟨hs.1, hs.2.le.trans (hw htw).2⟩) (fun s hs => Ioo_subset_Ioo_right hs.2.le)
      hk'
    refine ⟨0 :: cs', ?_⟩
    have key := Route.step (b := marks b) htw (show fires n (marks b) j t (marks b (j, leftLim (n j) t))
      from ⟨hrt, rfl⟩) (stay_hit _ j) (fun v hv hcv => by
        by_contra hlt
        exact hlt (hmax v ⟨hv, hut.trans (lt_of_not_ge hlt), cover_iff.mp hcv⟩))
      (zero_reader _) (by rwa [add_zero])
    rw [show marks b (j, leftLim (n j) t) = cell (b (j, leftLim (n j) t)) from rfl,
      stay_weight] at key
    convert key using 1
    push_cast
    ring

/-- Without a move, the route stays at every ring of its site. -/
lemma stays_stop (hn : regular n) {j : ℤ} :
    ∀ (k : ℕ) (w : Set Time), w ⊆ Ioc 0 T → (∀ t ∈ w, Ioo 0 t ⊆ w) →
      {t | t ∈ w ∧ True ∧ ring n j t}.ncard = k →
      ∃ cs, Route n (marks b) 0 j w cs j k := by
  intro k
  induction k with
  | zero =>
    intro w hw _ hk
    have he := (Set.ncard_eq_zero (rings_finite hn j hw fun _ => True)).mp hk
    refine ⟨[], Route.stop fun v hv hcv => ?_⟩
    have hmem : v ∈ {t | t ∈ w ∧ True ∧ ring n j t} := ⟨hv, trivial, cover_iff.mp hcv⟩
    rw [he] at hmem
    exact hmem
  | succ k ih =>
    intro w hw hdown hk
    have hfin := rings_finite hn j hw fun _ => True
    have hne : {t | t ∈ w ∧ True ∧ ring n j t}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [hk]; exact Nat.succ_ne_zero k)
    obtain ⟨t, ⟨htw, -, hrt⟩, hmax⟩ := exists_latest hfin hne
    have hset : {s | s ∈ Ioo 0 t ∧ True ∧ ring n j s} =
        {s | s ∈ w ∧ True ∧ ring n j s} \ {t} := by
      ext s
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff, true_and]
      constructor
      · rintro ⟨hs, hrs⟩
        exact ⟨⟨hdown t htw hs, hrs⟩, hs.2.ne⟩
      · rintro ⟨⟨hs, hrs⟩, hst⟩
        exact ⟨⟨(hw hs).1, lt_of_le_of_ne (hmax s ⟨hs, trivial, hrs⟩) hst⟩, hrs⟩
    have hk' : {s | s ∈ Ioo 0 t ∧ True ∧ ring n j s}.ncard = k := by
      rw [hset, Set.ncard_sdiff_singleton_of_mem
        (show t ∈ {s | s ∈ w ∧ True ∧ ring n j s} from ⟨htw, trivial, hrt⟩), hk]
      rfl
    obtain ⟨cs, hR⟩ := ih (Ioo 0 t) (fun s hs => ⟨hs.1, hs.2.le.trans (hw htw).2⟩)
      (fun s hs => Ioo_subset_Ioo_right hs.2.le) hk'
    refine ⟨0 :: cs, ?_⟩
    have key := Route.step (b := marks b) htw (show fires n (marks b) j t (marks b (j, leftLim (n j) t))
      from ⟨hrt, rfl⟩) (stay_hit _ j) (fun v hv hcv => hmax v ⟨hv, trivial, cover_iff.mp hcv⟩)
      (zero_reader _) (by rwa [add_zero])
    rw [show marks b (j, leftLim (n j) t) = cell (b (j, leftLim (n j) t)) from rfl,
      stay_weight] at key
    convert key using 1
    push_cast
    ring

/-- The rings of one colour counted by `cnt` are rings of the counts in the window. -/
lemma cnt_le_rings (hn : regular n) (c : Bool) {a : ℤ} {lo hi : Time} {w : Set Time}
    (hw : w ⊆ Ioc 0 T) (hsub : Ioo lo hi ⊆ w) :
    cnt (stream c n b) a T lo hi ≤ {t | t ∈ w ∧ lo < t ∧ ring n a t}.ncard := by
  have hs := ((decomposition n hn b).2 c).1
  rw [cnt, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun i => arrival (stream c n b) a T i) ?_ ?_
    (rings_finite hn a hw (lo < ·))
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at hi
    obtain ⟨hiT, h1, h2⟩ := hi
    refine ⟨hsub ⟨h1, h2⟩, h1, ?_⟩
    exact (((decomposition n hn b).2 c).2 a _).mp (arrival_spec hs hiT).1 |>.1
  · intro i hi i' hi' heq
    simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at hi hi'
    have e1 := (arrival_spec hs hi.1).2
    have e2 := (arrival_spec hs hi'.1).2
    simp only at heq
    rw [heq] at e1
    exact e1.symm.trans e2

/-- On success the greedy path is a route whose weight is at least the
number of supported rings along it. Windows are `(0,T]` or `(0,v)`. -/
theorem greedy_route (hn : regular n) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ∀ (m : ℕ) (f : ℕ → ℤ) (v : Time) (w : Set Time), (∀ j, f (j+1) = f j + σ) →
      0 < top (stream true n b) f T v m → v ≤ T → w ⊆ Ioc 0 T →
      (∀ t ∈ w, Ioo 0 t ⊆ w) → Ioo 0 v ⊆ w →
      ∃ cs q, Route n (marks b) 0 (f 0) w cs (f m) q ∧
        (along (stream false n b) (stream true n b) f T v m : ℤ) ≤ q := by
  have he := ((decomposition n hn b).2 true).1
  intro m
  induction m with
  | zero =>
    intro f v w _ _ _ hw hdown hsub
    obtain ⟨cs, hR⟩ := stays_stop (b := b) hn _ w hw hdown rfl
    refine ⟨cs, _, hR, ?_⟩
    rw [along_zero]
    have h1 := cnt_le_rings (b := b) hn false (a := f 0) hw hsub
    have h2 : {t | t ∈ w ∧ (0:Time) < t ∧ ring n (f 0) t}.ncard ≤
        {t | t ∈ w ∧ True ∧ ring n (f 0) t}.ncard :=
      Set.ncard_le_ncard (fun t ht => ⟨ht.1, trivial, ht.2.2⟩)
        (rings_finite hn _ hw fun _ => True)
    exact_mod_cast h1.trans h2
  | succ m ih =>
    intro f v w hf hpos hvT hw hdown hsub
    set v' := last (stream true n b) (f 0) T v with hv'
    rw [top_succ'] at hpos
    have hv'0 : 0 < v' := hpos.trans_le (top_le_start _ _ _ _ _)
    obtain ⟨hr, hv'v, hv'T⟩ := last_spec he hv'0
    obtain ⟨cs, q, hR, hq⟩ := ih (f ∘ Nat.succ) v' (Ioo 0 v') (fun j => hf (j+1)) hpos hv'T
      (fun t ht => ⟨ht.1, ht.2.le.trans hv'T⟩) (fun t ht => Ioo_subset_Ioo_right ht.2.le)
      Subset.rfl
    obtain ⟨hring, hbit⟩ := (((decomposition n hn b).2 true).2 (f 0) v').mp hr
    have hfire : fires n (marks b) (f 0) v' (cell true) :=
      ⟨hring, show cell _ = cell true by rw [hbit]⟩
    have hσr : σ ∈ readers (cell true) := by
      rw [(cell_data true).2.1]
      rcases hσ with rfl | rfl <;> simp
    have tail : Route n (marks b) 0 (f 0 + σ) (Ioo 0 v') cs (f (m+1)) q := by
      rw [← hf 0]
      exact hR
    obtain ⟨cs', hR'⟩ := stays_step (T := T) hn hv'0 hfire hσr (stay_hit true (f 0)) tail _ w
      (hsub ⟨hv'0, hv'v⟩) hw hdown rfl
    refine ⟨cs', _, hR', ?_⟩
    have hw0 : weight (cell true) (f 0 - f 0) σ = 0 := by
      rw [sub_self, (cell_data true).2.2 σ hσr]
      rcases hσ with rfl | rfl <;> rfl
    rw [hw0, along_succ, ← hv']
    have h1 := cnt_le_rings (b := b) hn false (a := f 0) (lo := v') (hi := v) hw
      (fun t ht => hsub ⟨hv'0.trans ht.1, ht.2⟩)
    push_cast
    have h1' : (cnt (stream false n b) (f 0) T v' v : ℤ) ≤
        ({t | t ∈ w ∧ v' < t ∧ ring n (f 0) t}.ncard : ℤ) := by exact_mod_cast h1
    linarith

end TetrominoDeposition.Ages.Noise
