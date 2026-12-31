/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium), part D3. The event of a path over a window
reads the clocks of the window only. Paths confined to a staircase of sites read the clocks of
its cells. The cells are independent, so staircases with no common site are, and shifts keep
the probability. The argument is that of `Mix.ZeroExclude.Local` and `Mix.ZeroExclude.Tube`.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.RayExclude.Walks

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.RayExclude

open Graphical Cell Anchor
open Mix.ZeroExclude (keepClocks ring_keep keep_good moveClocks moved keep_move)

variable {n : Counts} {S : Set ℤ} {a s t : Time} {x y z : ℤ} {q c : ℝ} {cs : List ℤ}
  {τ : ℕ → Time} {B : ℕ → Set ℤ}

/-! ### One window -/

/-- The value, read from the clocks of the window. -/
def slabValue (a t : Time) (y x : ℤ) (m : Counts) : ℝ := pairRead 1 (initialWindow (t - a)) m x y

lemma slabValue_eq (hn : good n) (hat : a ≤ t) (y x : ℤ) :
    slabValue a t y x (slabCounts a t n) = value n a t y x := by
  rw [slabValue, slab_cut hat,
    pairRead_cut (w := initialWindow (t - a)) (a := t - a) le_rfl,
    pairRead_eq one_unit (elapsed_good hn a),
    pair_elapsed hn]
  have e : moveWindow a (initialWindow (t - a)) = ⟨(a, t), hat⟩ :=
    Subtype.ext (Prod.ext (add_zero a) (add_tsub_cancel_of_le hat))
  rw [e]
  rfl

/-- The clocks of a window with a value above c. -/
def pairs (a t : Time) (y x : ℤ) (c : ℝ) : Set Counts :=
  {m | 0 ≤ slabValue a t y x m ∧ c < slabValue a t y x m}

/-- Some path of the clocks on S from y to x over (a,t] has a value above c. -/
def reach (S : Set ℤ) (a t : Time) (y x : ℤ) (c : ℝ) : Set Counts :=
  (fun n => slabCounts a t (keepClocks S n)) ⁻¹' pairs a t y x c

lemma mem_reach (hn : good n) (hat : a ≤ t) :
    n ∈ reach S a t y x c ↔ ∃ q, c < q ∧ Hop (keepClocks S n) a t y x q := by
  rw [hop_value (keep_good hn) hat, ← slabValue_eq (keep_good hn) hat]
  rfl

lemma keep_all (n : Counts) : keepClocks univ n = n := by
  funext i
  simp [keepClocks]

lemma mem_reach_all (hn : good n) (hat : a ≤ t) :
    n ∈ reach univ a t y x c ↔ ∃ q, c < q ∧ Hop n a t y x q := by
  rw [mem_reach hn hat, keep_all]

lemma pairs_meas (a t : Time) (y x : ℤ) (c : ℝ) :
    MeasurableSet (pairs a t y x c) :=
  (measurableSet_le measurable_const (pairRead_meas 1 _ x y)).inter
    (measurableSet_lt measurable_const (pairRead_meas 1 _ x y))

lemma slabCounts_meas (a t : Time) : Measurable (slabCounts a t) := by
  unfold slabCounts
  fun_prop

lemma keep_meas (S : Set ℤ) : Measurable (keepClocks S) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i ∈ S
  · simpa [keepClocks, h] using measurable_pi_apply i
  · simp only [keepClocks, h, ite_false]
    exact measurable_const

lemma reach_meas : MeasurableSet (reach S a t y x c) :=
  ((slabCounts_meas a t).comp (keep_meas S)) (pairs_meas a t y x c)

/-! ### Confined paths -/

/-- Confined paths from the output y at age τ j down to x at the cut τ 0 with value above c: at the
time step i the path is in B i. -/
def confined (B : ℕ → Set ℤ) (τ : ℕ → Time) : ℕ → ℤ → ℤ → ℝ → Set Counts
  | 0, y, x, c => {_n | y = x ∧ c < 0}
  | j+1, y, x, c => ⋃ z : ℤ, ⋃ _ : z ∈ B j, ⋃ r : ℚ,
      reach (B j) (τ j) (τ (j+1)) y z r ∩ confined B τ j z x (c - r)

lemma confined_meas (j : ℕ) (y x : ℤ) (c : ℝ) : MeasurableSet (confined B τ j y x c) := by
  induction j generalizing y c with
  | zero => exact MeasurableSet.const _
  | succ j ih =>
    exact MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun r =>
      reach_meas.inter (ih z _)

/-- A confined path is a path. -/
lemma hop_of_confined (hτ : Monotone τ) (hn : good n) {j : ℕ} (h : n ∈ confined B τ j y x c) :
    ∃ q, c < q ∧ Hop n (τ 0) (τ j) y x q := by
  induction j generalizing y c with
  | zero =>
    obtain ⟨rfl, hc⟩ := h
    exact ⟨0, hc, [], walk_stay n _ y⟩
  | succ j ih =>
    simp only [confined, mem_iUnion] at h
    obtain ⟨z, hz, r, h₁, h₂⟩ := h
    obtain ⟨q₂, hq₂, p₂⟩ := ih h₂
    obtain ⟨q₁, hq₁, l, p₁⟩ := (mem_reach hn (hτ (Nat.le_succ j))).mp h₁
    exact ⟨q₁ + q₂, by linarith, Hop.join ⟨l, p₁.of_keep hz⟩ p₂ (hτ (Nat.zero_le j))
      (hτ (Nat.le_succ j))⟩

/-- A path that stays in the staircase is confined. -/
lemma confined_of_walk (hτ : Monotone τ) (hn : good n) {j : ℕ}
    (h : Walk n (τ 0) (τ j) y cs x q) (hc : c < q)
    (inside : ∀ i < j, ∀ v, τ i ≤ v → v ≤ τ (i+1) → ∀ l₁ l₂ z q₁ q₂,
      Walk n v (τ j) y l₁ z q₁ → Walk n (τ 0) v z l₂ x q₂ → cs = l₁ ++ l₂ → z ∈ B i) :
    n ∈ confined B τ j y x c := by
  induction j generalizing y c cs q with
  | zero =>
    obtain ⟨rfl, rfl⟩ := walk_self h
    exact ⟨rfl, hc⟩
  | succ j ih =>
    have h0j : τ 0 ≤ τ j := hτ (Nat.zero_le j)
    have hjj : τ j ≤ τ (j+1) := hτ (Nat.le_succ j)
    obtain ⟨l, m, z, q₁, q₂, h₁, h₂, el, rfl⟩ := h.split h0j hjj
    obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show c - q₂ < q₁ by linarith)
    simp only [confined, mem_iUnion]
    refine ⟨z, inside j (Nat.lt_succ_self j) (τ j) le_rfl hjj l m z q₁ q₂ h₁ h₂ el, r, ?_,
      ih h₂ (by linarith) fun i hi v hv hv' l₁ l₂ z' p₁ p₂ g₁ g₂ em => ?_⟩
    · refine (mem_reach hn hjj).mpr ⟨q₁, hr₂, l, ?_⟩
      refine h₁.keep hjj fun v hav hv l₁ l₂ z' p₁ p₂ g₁ g₂ em => ?_
      refine inside j (Nat.lt_succ_self j) v hav hv l₁ (l₂ ++ m) z' p₁ (p₂ + q₂) g₁
        (g₂.join h₂ h0j hav) ?_
      rw [el, em, List.append_assoc]
    · have hvj : v ≤ τ j := hv'.trans (hτ hi)
      exact inside i (hi.trans (Nat.lt_succ_self j)) v hv hv' (l ++ l₁) l₂ z' (q₁ + p₁) p₂
        (h₁.join g₁ hvj hjj) g₂ (by rw [el, em, List.append_assoc])

/-! ### Shifts -/

lemma reach_move (hn : good n) (hst : s ≤ t) (p : ℤ) :
    moveClocks a p n ∈ reach S s t y x c ↔
      n ∈ reach (moved p S) (a + s) (a + t) (y + p) (x + p) c := by
  rw [mem_reach (move_good hn a p) hst, mem_reach hn (add_le_add_right hst a), keep_move,
    hop_value (move_good (keep_good hn) a p) hst,
    hop_value (keep_good hn) (add_le_add_right hst a), value_move (keep_good hn) hst]

lemma confined_move (hn : good n) (hτ : Monotone τ) (p : ℤ) (j : ℕ) (y x : ℤ) (c : ℝ) :
    moveClocks a p n ∈ confined B τ j y x c ↔
      n ∈ confined (fun i => moved p (B i)) (fun i => a + τ i) j (y + p) (x + p) c := by
  induction j generalizing y c with
  | zero => simp [confined]
  | succ j ih =>
    simp only [confined, mem_iUnion]
    constructor
    · rintro ⟨z, hz, r, h₁, h₂⟩
      exact ⟨z + p, by simpa [Mix.ZeroExclude.moved] using hz, r,
        (reach_move hn (hτ (Nat.le_succ j)) p).mp h₁, (ih z _).mp h₂⟩
    · rintro ⟨z, hz, r, h₁, h₂⟩
      obtain ⟨z, rfl⟩ : ∃ z', z = z' + p := ⟨z - p, by ring⟩
      exact ⟨z, by simpa [Mix.ZeroExclude.moved] using hz, r,
        (reach_move hn (hτ (Nat.le_succ j)) p).mpr h₁, (ih z _).mpr h₂⟩

/-- Confined paths over K steps from the outputs Y to the sites X with value above a level, all
moved by a in time and by p in space. -/
def tube (B : ℕ → Set ℤ) (τ : ℕ → Time) (K : ℕ) (Y X : Set ℤ) (lev : ℤ → ℤ → ℝ) (a : Time)
    (p : ℤ) : Set Counts :=
  ⋃ y : ℤ, ⋃ _ : y ∈ Y, ⋃ x : ℤ, ⋃ _ : x ∈ X,
    confined (fun i => moved p (B i)) (fun i => a + τ i) K (y + p) (x + p) (lev y x)

variable {K : ℕ} {Y X : Set ℤ} {lev : ℤ → ℤ → ℝ}

lemma tube_meas (a : Time) (p : ℤ) : MeasurableSet (tube B τ K Y X lev a p) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => confined_meas K _ _ _

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

lemma good_ae (h : Clocks P N) : ∀ᵐ ω ∂P, good (N ω) := (search_event h).mono fun _ e => e.1

/-- The shifted clocks have the law of the clocks. -/
lemma move_same (h : Clocks P N) (a : Time) (p : ℤ) :
    IdentDistrib (fun ω => moveClocks a p (N ω)) N P P := by
  have m : Measurable (shift p : Counts → Counts) :=
    Measurable.of_eval fun x => measurable_pi_apply (x + p)
  exact ((cut_same h a).2.comp m).trans (shift_same h p)

/-- **Shifts keep the probability.** -/
theorem tube_prob (h : Clocks P N) (hτ : Monotone τ) (a : Time) (p : ℤ) :
    P (N ⁻¹' tube B τ K Y X lev a p) = P (N ⁻¹' tube B τ K Y X lev 0 0) := by
  have key : P (N ⁻¹' tube B τ K Y X lev a p) =
      P ((fun ω => moveClocks a p (N ω)) ⁻¹' tube B τ K Y X lev 0 0) := by
    refine measure_congr ?_
    filter_upwards [good_ae h] with ω hω
    change N ω ∈ tube B τ K Y X lev a p ↔ moveClocks a p (N ω) ∈ tube B τ K Y X lev 0 0
    simp only [tube, mem_iUnion, exists_prop]
    refine exists_congr fun y => and_congr_right fun _ => exists_congr fun x =>
      and_congr_right fun _ => ?_
    rw [← confined_move hω hτ]
    simp [Mix.ZeroExclude.moved]
  rw [key]
  exact (move_same h a p).measure_mem_eq (tube_meas 0 0)

/-! ### Independence -/

/-- The clock of one site over (a,t]. -/
def cell (N : Ω → Counts) (τ : ℕ → Time) (k : ℤ × ℕ) (ω : Ω) : Time → ℕ :=
  slabCounts (τ k.2) (τ (k.2+1)) (N ω) k.1

lemma const_indep {ι E : Type*} [MeasurableSpace E] (c : E) :
    iIndepFun (fun (_ : ι) (_ : Ω) => c) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases h : ∀ i ∈ S, c ∈ sets i
  · have e : (⋂ i ∈ S, (fun _ : Ω => c) ⁻¹' sets i) = univ :=
      eq_univ_of_forall fun _ => mem_iInter₂.mpr h
    rw [e, measure_univ]
    exact (Finset.prod_eq_one fun i hi => by simp [h i hi]).symm
  · push Not at h
    obtain ⟨i, hi, hc⟩ := h
    have e : (⋂ i ∈ S, (fun _ : Ω => c) ⁻¹' sets i) = ∅ :=
      eq_empty_of_forall_notMem fun _ ho => hc (mem_iInter₂.mp ho i hi)
    rw [e, measure_empty]
    exact (Finset.prod_eq_zero hi (by simp [hc])).symm

/-- The clocks with no noise. -/
lemma no_noise (h : Clocks P N) : Mix.StickyNoise P N fun _ _ _ => 0 where
  clocks := h
  measurable := measurable_const
  indep := indepFun_const_right _ _
  sites := const_indep _
  cadlag := ae_of_all _ fun _ _ => Mix.ZeroExclude.cadlag_zero 0
  increments := fun _ m τ _ => by
    simpa using const_indep (P := P) (ι := Fin m) (0 : ℝ)
  exponential := fun i s t hst θ _ => by
    have h0 : 0 ≤ Real.exp 1 / 2 * θ ^ 2 * ((t : ℝ) - s) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hst)
    simpa using h0

omit [IsProbabilityMeasure P] in
lemma cell_meas (h : Clocks P N) (k : ℤ × ℕ) : Measurable (cell N τ k) :=
  (measurable_pi_apply k.1).comp ((slabCounts_meas _ _).comp h.1)

/-- **All cells are independent.** -/
theorem cell_indep (h : Clocks P N) (hτ : Monotone τ) : iIndepFun (cell N τ) P := by
  have hi := (Mix.ZeroExclude.cell_indep (no_noise h) hτ).precomp
    (g := fun k : ℤ × ℕ => ((k.1, true), k.2)) fun k l e => by
      simp only [Prod.mk.injEq, and_true] at e
      exact Prod.ext e.1 e.2
  have hm (k : ℤ × ℕ) : Measurable fun (v : Time → ℝ) (u : Time) =>
      ⌊v (min (τ k.2 + u) (τ (k.2+1)))⌋₊ := Measurable.of_eval fun u =>
    (Nat.measurable_floor (R := ℝ)).comp (measurable_pi_apply _)
  have := hi.comp (fun k v u => ⌊v (min (τ k.2 + u) (τ (k.2+1)))⌋₊) hm
  refine this.congr fun k => ae_of_all _ fun ω => ?_
  funext u
  have e : max (min (min (τ k.2 + u) (τ (k.2+1))) (τ (k.2+1))) (τ k.2) =
      min (τ k.2 + u) (τ (k.2+1)) := by
    rw [min_eq_left (min_le_right _ _)]
    exact max_eq_left (le_min le_self_add (hτ (Nat.le_succ _)))
  simp only [comp_apply, Mix.ZeroExclude.cell, Mix.joint, e, cell, slabCounts, ite_true,
    Nat.floor_sub_natCast, Nat.floor_natCast]

/-- What is read from a set of cells. -/
@[instance_reducible] def Read (N : Ω → Counts) (τ : ℕ → Time) (K : Set (ℤ × ℕ)) :
    MeasurableSpace Ω := ⨆ k ∈ K, MeasurableSpace.comap (cell N τ k) inferInstance

/-- The cells of the staircase. -/
def stairs (B : ℕ → Set ℤ) : Set (ℤ × ℕ) := {k | k.1 ∈ B k.2}

omit [MeasurableSpace Ω] in
/-- A path event is read from the clocks of its window, site by site. -/
lemma reach_sites (m : MeasurableSpace Ω) {S : Set ℤ} {a t : Time} (y x : ℤ) (c : ℝ)
    (h : ∀ i, Measurable[m] fun ω => slabCounts a t (keepClocks S (N ω)) i) :
    MeasurableSet[m] (N ⁻¹' reach S a t y x c) := by
  have key : Measurable[m] fun ω => slabCounts a t (keepClocks S (N ω)) := Measurable.of_eval h
  have e : N ⁻¹' reach S a t y x c =
      (fun ω => slabCounts a t (keepClocks S (N ω))) ⁻¹' pairs a t y x c := by
    rw [reach, preimage_preimage]
  rw [e]
  exact key (pairs_meas a t y x c)

omit [MeasurableSpace Ω] in
lemma cell_read {K : Set (ℤ × ℕ)} {k : ℤ × ℕ} (hk : k ∈ K) :
    Measurable[Read N τ K] (cell N τ k) :=
  Measurable.mono (comap_measurable _) (le_iSup₂_of_le (f := fun k (_ : k ∈ K) =>
    MeasurableSpace.comap (cell N τ k) inferInstance) k hk le_rfl) le_rfl

omit [MeasurableSpace Ω] in
lemma reach_read (j : ℕ) (y x : ℤ) (c : ℝ) :
    MeasurableSet[Read N τ (stairs B)] (N ⁻¹' reach (B j) (τ j) (τ (j+1)) y x c) := by
  refine reach_sites _ y x c fun i => ?_
  by_cases hi : i ∈ B j
  · have e : (fun ω => slabCounts (τ j) (τ (j+1)) (keepClocks (B j) (N ω)) i) =
        cell N τ (i, j) := by
      funext ω u
      simp only [cell, slabCounts, keepClocks, hi, ite_true]
    rw [e]
    exact cell_read hi
  · have e : (fun ω => slabCounts (τ j) (τ (j+1)) (keepClocks (B j) (N ω)) i) = fun _ _ => 0 := by
      funext ω u
      simp only [slabCounts, keepClocks, hi, ite_false, Nat.sub_self]
    rw [e]
    exact @measurable_const _ _ _ (Read N τ (stairs B)) _

omit [MeasurableSpace Ω] in
lemma confined_read (j : ℕ) (y x : ℤ) (c : ℝ) :
    MeasurableSet[Read N τ (stairs B)] (N ⁻¹' confined B τ j y x c) := by
  induction j generalizing y c with
  | zero => exact MeasurableSet.const _
  | succ j ih =>
    simp only [confined, preimage_iUnion, preimage_inter]
    exact MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun r =>
      (reach_read j y z r).inter (ih z _)

omit [MeasurableSpace Ω] in
lemma tube_read (a : Time) (p : ℤ) :
    MeasurableSet[Read N (fun i => a + τ i) (stairs fun i => moved p (B i))]
      (N ⁻¹' tube B τ K Y X lev a p) := by
  simp only [tube, preimage_iUnion]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => confined_read K _ _ _

/-- **Strips without a common site are independent.** -/
theorem tube_indep (h : Clocks P N) (hτ : Monotone τ) {p p' : ℤ}
    (away : ∀ j, Disjoint (moved p (B j)) (moved p' (B j))) :
    IndepSet (N ⁻¹' tube B τ K Y X lev 0 p) (N ⁻¹' tube B τ K Y X lev 0 p') P := by
  have hτ' : Monotone fun i => 0 + τ i := fun i j hij => add_le_add_right (hτ hij) 0
  have := indep_iSup_of_disjoint (fun k => (cell_meas h k).comap_le) (cell_indep h hτ')
    (S := stairs fun i => moved p (B i)) (T := stairs fun i => moved p' (B i))
    (Set.disjoint_left.mpr fun k hk hk' => Set.disjoint_left.mp (away k.2) hk hk')
  exact this.indepSet_of_measurableSet (tube_read 0 p) (tube_read 0 p')

end Law

end TetrominoDeposition.Sh.RayExclude
