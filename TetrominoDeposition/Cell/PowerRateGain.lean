/-
Le Chen. The added launches on the old path. For a clean field x, clean added launches a at
other times, and a clean sum: the number of launches of a in the region of the old path is at
most `extras` of the marked word of x + a. The region is proper and of size the horizon. Book,
Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerRatePaths
public import TetrominoDeposition.Cell.PowerRateTube
public import TetrominoDeposition.Cell.PowerRateCount

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Extra

open Graphical Competition

variable (d : ℤ) (L : ℕ) {x x' a : ClockField}

open scoped Classical in
/-- The launches of x' in the box with their times, those that x does not
have marked. -/
def timed (T : Time) (x x' : ClockField) : List ((Letter × Time) × Bool) :=
  (keysTimed d L x' T).map fun q => (q, decide (¬ ring (fun j => x (j, q.1.2)) q.1.1 q.2))

lemma timed_mk (T : Time) (x x' : ClockField) : mk (timed d L T x x') = marked d L T x x' := by
  simp only [mk, timed, marked, List.map_map]
  rfl

lemma timed_old (h : Clean x) (h' : Clean x') (T : Time)
    (hr : ∀ i e v, ring (fun j => x (j, e)) i v → ring (fun j => x' (j, e)) i v) :
    old (timed d L T x x') = keysTimed d L x T := by
  classical
  have e : ∀ l : List (Letter × Time), l.map (Prod.fst ∘ fun q : Letter × Time =>
      (q, decide (¬ ring (fun j => x (j, q.1.2)) q.1.1 q.2))) = l := fun l => List.map_id l
  rw [← keys_filter d L h h' T hr, old, timed, List.filter_map, List.map_map, e]
  refine List.filter_congr fun q _ => ?_
  simp

lemma ring_sum (xm : ∀ p, Monotone (x p)) (am : ∀ p, Monotone (a p)) (i : ℤ) (e : Bool)
    (v : Time) : ring (fun j => (x + a) (j, e)) i v ↔
      ring (fun j => x (j, e)) i v ∨ ring (fun j => a (j, e)) i v := by
  have la : leftLim ((x + a) (i, e)) v = leftLim (x (i, e)) v + leftLim (a (i, e)) v :=
    left_add (xm _) (am _) v
  have val : (x + a) (i, e) v = x (i, e) v + a (i, e) v := rfl
  have l1 := (xm (i, e)).leftLim_le (le_refl v)
  have l2 := (am (i, e)).leftLim_le (le_refl v)
  simp only [ring]
  rw [la, val]
  constructor
  · rintro ⟨hv, g⟩
    by_cases c : leftLim (x (i, e)) v < x (i, e) v
    · exact Or.inl ⟨hv, c⟩
    · exact Or.inr ⟨hv, by omega⟩
  · rintro (⟨hv, g⟩ | ⟨hv, g⟩) <;> exact ⟨hv, by omega⟩

/-- The launches of a in a box of the window are marked launches of the timed
word. -/
lemma box_count (ha : Clean a) (hx' : Clean (x + a)) (xm : ∀ p, Monotone (x p))
    (apart : ∀ p q v, leftLim (x p) v < x p v → ¬ leftLim (a q) v < a q v)
    {T : Time} {o : Observation} (hΛ : o.1.1 ∈ Finset.Ico d (d + L)) (hT : o.2.2 ≤ T) :
    a o.1 o.2.2 - a o.1 o.2.1 ≤ (timed d L T x (x + a)).countP (hit o) := by
  classical
  obtain ⟨⟨i, e⟩, s, t⟩ := o
  change i ∈ Finset.Ico d (d + L) at hΛ
  change t ≤ T at hT
  change a (i, e) t - a (i, e) s ≤ _
  let m : Counts := fun j => a (j, e)
  have hm : regular m := ha.2 e
  have am : ∀ p, Monotone (a p) := fun p => (ha.2 p.2 p.1).2.1
  let f : ℕ → (Letter × Time) × Bool := fun k => (((i, e), arrival m i t k), true)
  have key : ∀ k ∈ Finset.Ico (a (i, e) s) (a (i, e) t),
      f k ∈ ((timed d L T x (x + a)).filter (hit ((i, e), s, t))).toFinset := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk2 : k < m i t := hk.2
    obtain ⟨rg, -⟩ := arrival_spec hm hk2
    have lt : s < arrival m i t k := before_arrival hm hk2 hk.1
    have le : arrival m i t k ≤ t := arrival_horizon m i t k
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨List.mem_map.mpr ⟨((i, e), arrival m i t k), ?_, ?_⟩, ?_⟩
    · exact ((keys_timed d L hx' T).2 _).mpr ⟨hΛ, ⟨lt_of_le_of_lt zero_le lt, le.trans hT⟩,
        (ring_sum xm am i e _).mpr (Or.inr rg)⟩
    · refine Prod.ext rfl (decide_eq_true ?_)
      intro rx
      exact apart (i, e) (i, e) _ rx.2 rg.2
    · exact decide_eq_true ⟨rfl, rfl, lt, le⟩
  have inj : Set.InjOn f (Finset.Ico (a (i, e) s) (a (i, e) t)) := by
    intro k hk k' hk' hkk
    have e1 := (arrival_spec hm (show k < m i t from (Finset.mem_Ico.mp hk).2)).2
    have e2 := (arrival_spec hm (show k' < m i t from (Finset.mem_Ico.mp hk').2)).2
    have e3 : arrival m i t k = arrival m i t k' := congrArg (fun r => r.1.2) hkk
    rw [e3] at e1
    exact e1.symm.trans e2
  calc a (i, e) t - a (i, e) s = (Finset.Ico (a (i, e) s) (a (i, e) t)).card :=
        (Nat.card_Ico _ _).symm
    _ = ((Finset.Ico (a (i, e) s) (a (i, e) t)).image f).card :=
        (Finset.card_image_of_injOn inj).symm
    _ ≤ ((timed d L T x (x + a)).filter (hit ((i, e), s, t))).toFinset.card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr key)
    _ ≤ ((timed d L T x (x + a)).filter (hit ((i, e), s, t))).length := List.toFinset_card_le _
    _ = (timed d L T x (x + a)).countP (hit ((i, e), s, t)) :=
        List.countP_eq_length_filter.symm

open scoped Classical in
/-- The region of the old path into y up to the horizon. -/
def region (T : Time) (x : ClockField) (h : Profile ℝ) (y : ℤ) : Finset Observation :=
  (tubeL (keysTimed d L x T) h y T).toFinset

lemma list_sum_le {β : Type*} (l : List β) (f g : β → ℕ) (hfg : ∀ o ∈ l, f o ≤ g o) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hfg b (by simp)) (ih fun o ho => hfg o (by simp [ho]))

/-- The launches of a on the old path are counted by `extras`. -/
theorem path_gain (hx : Clean x) (ha : Clean a) (hx' : Clean (x + a))
    (apart : ∀ p q v, leftLim (x p) v < x p v → ¬ leftLim (a q) v < a q v)
    (T : Time) (h : Profile ℝ) (y : ℤ)
    (hin : ∀ i ∈ pathSites (wordAt d L T x) h y, i ∈ Finset.Ico d (d + L)) :
    count (region d L T x h y) a ≤ extras (marked d L T x (x + a)) h y := by
  classical
  have xm : ∀ p, Monotone (x p) := fun p => (hx.2 p.2 p.1).2.1
  have am : ∀ p, Monotone (a p) := fun p => (ha.2 p.2 p.1).2.1
  have hr : ∀ i e v, ring (fun j => x (j, e)) i v → ring (fun j => (x + a) (j, e)) i v :=
    fun i e v g => (ring_sum xm am i e v).mpr (Or.inl g)
  have gx := keys_timed d L hx T
  have gx' := keys_timed d L hx' T
  have hR : (timed d L T x (x + a)).Pairwise fun r r' => r'.1.2 < r.1.2 :=
    List.pairwise_map.mpr gx'.1
  have hu : ∀ r ∈ timed d L T x (x + a), r.1.2 ≤ T := by
    intro r hr'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr'
    exact ((gx'.2 q).mp hq).2.1.2
  have main := tube_extras hR h y hu
  rw [timed_old d L hx hx' T hr, timed_mk] at main
  refine le_trans ?_ main
  unfold count region
  rw [List.sum_toFinset _ (tube_nodup gx.1 (fun q hq => ((gx.2 q).mp hq).2.1.1) h y T)]
  refine list_sum_le _ _ _ fun o ho => ?_
  exact box_count d L ha hx' xm apart (hin _ (tube_sites _ h y T o ho))
    (tube_le gx.1 h y (fun q hq => ((gx.2 q).mp hq).2.1.2) o ho).2

/-! ### The region -/

lemma region_proper (hx : Clean x) (T : Time) (h : Profile ℝ) (y : ℤ) :
    Proper (region d L T x h y) := by
  classical
  have gx := keys_timed d L hx T
  have hu : ∀ q ∈ keysTimed d L x T, q.2 ≤ T := fun q hq => ((gx.2 q).mp hq).2.1.2
  have : Std.Symm Apart := ⟨fun o o' g e => (g e.symm).symm⟩
  refine ⟨fun o ho => (tube_le gx.1 h y hu o (List.mem_toFinset.mp ho)).1,
    fun o ho o' ho' hne htag => ?_⟩
  exact (tube_apart gx.1 h y hu).forall (List.mem_toFinset.mp ho) (List.mem_toFinset.mp ho')
    hne htag

lemma region_size (hx : Clean x) (α : unitInterval) (T : Time) (h : Profile ℝ) (y : ℤ) :
    size α (region d L T x h y) = T := by
  classical
  have gx := keys_timed d L hx T
  unfold size region
  rw [List.sum_toFinset _ (tube_nodup gx.1 (fun q hq => ((gx.2 q).mp hq).2.1.1) h y T)]
  exact tube_size α _ h y T

variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {N' : Ω' → Counts} {B' : Ω' → Bits} {α : unitInterval}

/-- For a fixed clean field whose region is covered by the boxes, the added
launches on its path are rarely fewer than half their mean. -/
theorem path_count_low (h' : MarkedClocks α P' N' B') (lam : Time) (hx : Clean x) (T : Time)
    (h : Profile ℝ) (y : ℤ) {O : Finset Observation} (hO : Proper O)
    (cov : Covered O (region d L T x h y)) :
    P' {ω | (count (region d L T x h y) (added lam O (clocksOf N' B' ω)) : ℝ) ≤
        lam * T / 2} ≤ ENNReal.ofReal (Real.exp (-((lam : ℝ) * T / 8))) := by
  have key := added_count_low h' lam hO (region_proper d L hx T h y) cov
  rwa [region_size d L hx α T h y] at key

end TetrominoDeposition.Cell.Extra
