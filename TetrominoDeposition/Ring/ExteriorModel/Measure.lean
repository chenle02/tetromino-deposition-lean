/-
Le Chen. The exterior model (row 4, unit 4D2): win events of the paired words of two copies
are null-measurable for θ = 0 and θ = 1. On regular records the program of the paired word is
a measurable function of the two copies: the ring times are read on a countable dense set of
times, and the count of the second copy at a ring time of the first is a number of ring times
below it. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ExteriorModel.Words
public import TetrominoDeposition.Ring.ProgramMean
public import TetrominoDeposition.Ring.Lift.RingLaw
public import TetrominoDeposition.Ring.TwoChances.Law

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function

namespace TetrominoDeposition.Ring

open Graphical Confined Lift Crossing Exterior TwoChances

attribute [local instance] programSpace programSingleton

namespace ExteriorModel

/-! ### Ring times read on a countable dense set -/

section Surrogate

variable {M : ℕ} [NeZero M]

/-- The ring time of rank j, read on the dense sequence of times, capped at c. -/
def jq (M : ℕ) [NeZero M] (n : Counts) (j : ℕ) (c : Time) : Time :=
  ⨅ m : ℕ, if j < total (sites M n) (CountingPath.d m) then CountingPath.d m else c

lemma total_eval_meas (t : Time) : Measurable fun n : Counts => total (sites M n) t :=
  ((total_meas M).comp (sites_meas M)).eval

lemma jq_meas (j : ℕ) (c : Time) : Measurable fun n : Counts => jq M n j c := by
  refine Measurable.iInf fun m => Measurable.ite ?_ measurable_const measurable_const
  exact (total_eval_meas (M := M) (CountingPath.d m)) (to_countable {x : ℕ | j < x}).measurableSet

lemma jq_eq {n : Counts} (hn : regular n) {j : ℕ} {c : Time} (hj : j < total (sites M n) c) :
    jq M n j c = jump M n j := by
  have key : ∀ t, j < total (sites M n) t ↔ jump M n j ≤ t := fun t => (jump_le_iff hn hj t).symm
  have huc : jump M n j ≤ c := (key c).mp hj
  have hlow : ∀ m : ℕ, jump M n j ≤
      (if j < total (sites M n) (CountingPath.d m) then CountingPath.d m else c) := by
    intro m
    split_ifs with h
    · exact (key _).mp h
    · exact huc
  refine le_antisymm ?_ (le_ciInf hlow)
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq (α := Time)).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr hlt)
  have h1 : j < total (sites M n) (CountingPath.d m) := (key _).mpr hm.1.le
  have h2 := ciInf_le (OrderBot.bddBelow (Set.range fun m : ℕ =>
    if j < total (sites M n) (CountingPath.d m) then CountingPath.d m else c)) m
  simp only [h1, ↓reduceIte] at h2
  exact absurd (h2.trans_lt hm.2) (lt_irrefl _)

/-- The number of the first `m` ring times at most t. -/
def cntAux (M : ℕ) [NeZero M] (c : Time) (m : ℕ) (n : Counts) (t : Time) : ℕ :=
  ((List.range m).filter fun k => decide (jq M n k c ≤ t)).length

lemma cntAux_meas (c : Time) (m : ℕ) :
    Measurable fun p : Counts × Time => cntAux M c m p.1 p.2 := by
  induction m with
  | zero => simp only [cntAux, List.range_zero, List.filter_nil, List.length_nil]; exact measurable_const
  | succ m ih =>
    have e : (fun p : Counts × Time => cntAux M c (m+1) p.1 p.2) =
        fun p => cntAux M c m p.1 p.2 + (if jq M p.1 m c ≤ p.2 then 1 else 0) := by
      funext p
      simp only [cntAux, List.range_succ, List.filter_append, List.length_append,
        List.filter_singleton]
      by_cases h : jq M p.1 m c ≤ p.2
      · simp [h]
      · simp [h]
    rw [e]
    refine ih.add (Measurable.ite ?_ measurable_const measurable_const)
    exact measurableSet_le ((jq_meas m c).comp measurable_fst) measurable_snd

/-- The count through t of a record, read through its ring times through c. -/
def cnt (M : ℕ) [NeZero M] (c : Time) (n : Counts) (t : Time) : ℕ :=
  cntAux M c (total (sites M n) c) n t

lemma cntAux_meas₂ (c : Time) :
    Measurable fun x : ℕ × (Counts × Time) => cntAux M c x.1 x.2.1 x.2.2 :=
  measurable_from_prod_countable_right fun m => cntAux_meas c m

lemma cnt_comp (c : Time) : (fun p : Counts × Time => cnt M c p.1 p.2) =
    (fun x : ℕ × (Counts × Time) => cntAux M c x.1 x.2.1 x.2.2) ∘
      (fun p => (total (sites M p.1) c, p)) := by
  funext p; simp only [Function.comp_apply, cnt]

lemma cnt_meas (c : Time) : Measurable fun p : Counts × Time => cnt M c p.1 p.2 := by
  have hb : Measurable fun p : Counts × Time => (total (sites M p.1) c, p) :=
    ((total_eval_meas c).comp measurable_fst).prodMk measurable_id
  rw [cnt_comp]
  exact (cntAux_meas₂ c).comp hb

lemma cnt_eq {n : Counts} (hn : regular n) {c t : Time} (ht : t ≤ c) :
    cnt M c n t = total (sites M n) t := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (total_mono M hn ht)
  unfold cnt cntAux
  rw [hm, List.range_add, List.filter_append, List.length_append]
  have h1 : (List.range (total (sites M n) t)).filter (fun k => decide (jq M n k c ≤ t)) =
      List.range (total (sites M n) t) := by
    refine List.filter_eq_self.mpr fun k hk => ?_
    have hk' := List.mem_range.mp hk
    have hkc : k < total (sites M n) c := by omega
    simpa [jq_eq hn hkc] using (jump_le_iff hn hkc t).mpr hk'
  have h2 : ((List.range m).map (total (sites M n) t + ·)).filter
      (fun k => decide (jq M n k c ≤ t)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun k hk => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
    have ha' := List.mem_range.mp ha
    have hkc : total (sites M n) t + a < total (sites M n) c := by omega
    have := (jump_le_iff hn hkc t).not.mpr (by omega)
    simpa [jq_eq hn hkc] using this
  rw [h1, h2]
  simp

end Surrogate

/-! ### The program of the paired word -/

local instance slistSpace (M : ℕ) : MeasurableSpace (List (ℕ × List (Letter M))) := ⊤
local instance slistSingleton (M : ℕ) : MeasurableSingletonClass (List (ℕ × List (Letter M))) :=
  ⟨fun _ => trivial⟩

variable {L : ℕ} [NeZero L]

/-- A program from the positions and contents of its fixed groups. -/
def progOf {M : ℕ} : List (ℕ × List (Letter M)) → ℕ → ℕ → Program M
  | [], T, j => List.replicate (T - j) none
  | (c, g) :: rest, T, j => List.replicate (c - j) none ++ some g :: progOf rest T c

lemma program_progOf {M : ℕ} (K : Time → ℕ) (T : Time) :
    ∀ (D : List (Background M)) (j : ℕ),
      program K T j D = progOf (D.map fun d => (K d.1, fixedGroup d)) (K T) j
  | [], j => rfl
  | d :: D, j => by simp [program, progOf, program_progOf K T D]

/-- The surrogate program: measurable in the two copies. -/
def sprog (L : ℕ) [NeZero L] (n₁ : Counts) (k₁ : Cell.Bits) (n₂ : Counts) (r : Time) :
    Program (2*L) :=
  progOf (((List.range (total (sites L n₁) r)).filter fun j => extP L (letter L n₁ k₁ j)).map
    fun j => (cnt (2*L) r n₂ (jq L n₁ j r), doubled [letter L n₁ k₁ j]))
    (total (sites (2*L) n₂) r) 0

lemma program_sprog {n₁ n₂ : Counts} (h₁ : regular n₁) (h₂ : regular n₂) (k₁ : Cell.Bits)
    (r : Time) :
    program (total (sites (2*L) n₂)) r 0 (upto (launches L r n₁ k₁) r) = sprog L n₁ k₁ n₂ r := by
  rw [upto_launches h₁ le_rfl, program_progOf, launches_eq, List.map_map, sprog]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp (List.mem_filter.mp hj).1
  simp only [Function.comp_apply, fixedGroup_lch]
  rw [show (lch L n₁ k₁ j).1 = jump L n₁ j from rfl, jq_eq h₁ hj',
    cnt_eq h₂ ((jump_le_iff h₁ hj' r).mpr hj')]

/-- The surrogate list for the first m ranks. -/
def slist (L : ℕ) [NeZero L] (r : Time) (m : ℕ) (n₁ : Counts) (k₁ : Cell.Bits) (n₂ : Counts) :
    List (ℕ × List (Letter (2*L))) :=
  ((List.range m).filter fun j => extP L (letter L n₁ k₁ j)).map
    fun j => (cnt (2*L) r n₂ (jq L n₁ j r), doubled [letter L n₁ k₁ j])

lemma slist_meas (r : Time) (m : ℕ) :
    Measurable fun p : (Counts × Cell.Bits) × Counts => slist L r m p.1.1 p.1.2 p.2 := by
  induction m with
  | zero => simp only [slist, List.range_zero, List.filter_nil, List.map_nil]; exact measurable_const
  | succ m ih =>
    have e : (fun p : (Counts × Cell.Bits) × Counts => slist L r (m+1) p.1.1 p.1.2 p.2) =
        fun p => slist L r m p.1.1 p.1.2 p.2 ++
          (if extP L (letter L p.1.1 p.1.2 m) then
            [(cnt (2*L) r p.2 (jq L p.1.1 m r), doubled [letter L p.1.1 p.1.2 m])] else []) := by
      funext p
      simp only [slist, List.range_succ, List.filter_append, List.map_append, List.filter_singleton]
      cases extP L (letter L p.1.1 p.1.2 m) <;> rfl
    rw [e]
    have hl : Measurable fun p : (Counts × Cell.Bits) × Counts => letter L p.1.1 p.1.2 m :=
      (letter_meas L m).comp measurable_fst
    have hj : Measurable fun p : (Counts × Cell.Bits) × Counts => (p.2, jq L p.1.1 m r) :=
      measurable_snd.prodMk ((jq_meas m r).comp (measurable_fst.comp measurable_fst))
    have e3 : (fun p : (Counts × Cell.Bits) × Counts => cnt (2*L) r p.2 (jq L p.1.1 m r)) =
        (fun x : Counts × Time => cnt (2*L) r x.1 x.2) ∘
          (fun p : (Counts × Cell.Bits) × Counts => (p.2, jq L p.1.1 m r)) := by
      funext p; rfl
    have hc : Measurable fun p : (Counts × Cell.Bits) × Counts => cnt (2*L) r p.2 (jq L p.1.1 m r) := by
      rw [e3]; exact (cnt_meas r).comp hj
    let F := fun x : List (ℕ × List (Letter (2*L))) × Letter L × ℕ =>
      x.1 ++ (if extP L x.2.1 then [(x.2.2, doubled [x.2.1])] else [])
    have e4 : (fun p : (Counts × Cell.Bits) × Counts => slist L r m p.1.1 p.1.2 p.2 ++
          (if extP L (letter L p.1.1 p.1.2 m) then
            [(cnt (2*L) r p.2 (jq L p.1.1 m r), doubled [letter L p.1.1 p.1.2 m])] else [])) =
        F ∘ fun p => (slist L r m p.1.1 p.1.2 p.2, letter L p.1.1 p.1.2 m,
          cnt (2*L) r p.2 (jq L p.1.1 m r)) := by
      funext p; rfl
    rw [e4]
    exact (measurable_of_countable F).comp (ih.prodMk (hl.prodMk hc))

lemma slist_meas₂ (r : Time) :
    Measurable fun x : ℕ × ((Counts × Cell.Bits) × Counts) =>
      slist L r x.1 x.2.1.1 x.2.1.2 x.2.2 :=
  measurable_from_prod_countable_right fun m => slist_meas r m

lemma sprog_comp (r : Time) :
    (fun p : (Counts × Cell.Bits) × Counts => sprog L p.1.1 p.1.2 p.2 r) =
      (fun x : List (ℕ × List (Letter (2*L))) × ℕ => progOf x.1 x.2 0) ∘
        (fun p => (((fun x : ℕ × ((Counts × Cell.Bits) × Counts) =>
          slist L r x.1 x.2.1.1 x.2.1.2 x.2.2) ∘ fun p => (total (sites L p.1.1) r, p)) p,
          total (sites (2*L) p.2) r)) := by
  funext p; rfl

lemma sprog_meas (r : Time) :
    Measurable fun p : (Counts × Cell.Bits) × Counts => sprog L p.1.1 p.1.2 p.2 r := by
  have hb : Measurable fun p : (Counts × Cell.Bits) × Counts => (total (sites L p.1.1) r, p) :=
    ((total_eval_meas r).comp (measurable_fst.comp measurable_fst)).prodMk measurable_id
  have ht : Measurable fun p : (Counts × Cell.Bits) × Counts => total (sites (2*L) p.2) r :=
    (total_eval_meas r).comp measurable_snd
  rw [sprog_comp]
  exact (measurable_of_countable fun x : List (ℕ × List (Letter (2*L))) × ℕ => progOf x.1 x.2 0).comp
    (((slist_meas₂ r).comp hb).prodMk ht)

/-! ### Null-measurability of the win events -/

variable {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Counts} {K : Ω → Cell.Bits}

/-- Note 7: the win events of the paired words of two copies are
null-measurable for both channels. -/
theorem wins_null (hm : MarkedClocks α P N K) (L : ℕ) [NeZero L] (r : Time) (e : Bool)
    (v : Option Visit) (f g : Surface (2*L)) (s : ℝ) :
    NullMeasurableSet {q : Ω × Ω | wins v f g s
      (paired (launches L r (N q.1) (K q.1)) r (N q.2) (bitsOf e) (rowsFor (2*L) e (K q.2)))}
      (P.prod P) := by
  classical
  have hreg := regular_ae hm.1
  have h1 := (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae hreg
  have h2 := (measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae hreg
  set S := {q : Ω × Ω | wins v f g s
    (fill (arcs L) (sprog L (N q.1) (K q.1) (N q.2) r) (slots L e (N q.2) (K q.2)))}
  have hS : MeasurableSet S := by
    let F := fun (x : Program (2*L)) (z : ℕ → Slot (2*L)) =>
      ({w | wins v f g s w}.indicator (1 : List (Letter (2*L)) → ℝ)) (fill (arcs L) x z)
    have mF : Measurable (uncurry F) := measurable_from_prod_countable_right fun x =>
      fill_meas (arcs L) x ({w | wins v f g s w}.indicator (1 : List (Letter (2*L)) → ℝ))
    have hrec : Measurable fun q : Ω × Ω => ((N q.1, K q.1), N q.2) :=
      ((hm.1.1.comp measurable_fst).prodMk (hm.2.1.comp measurable_fst)).prodMk
        (hm.1.1.comp measurable_snd)
    have hz : Measurable fun q : Ω × Ω => slots L e (N q.2) (K q.2) := by
      have e7 : (fun q : Ω × Ω => slots L e (N q.2) (K q.2)) =
          (fun p : Counts × Cell.Bits => slots L e p.1 p.2) ∘ fun q : Ω × Ω => (N q.2, K q.2) := by
        funext q; rfl
      rw [e7]
      exact (slots_meas e).comp ((hm.1.1.comp measurable_snd).prodMk (hm.2.1.comp measurable_snd))
    have hsp : Measurable fun q : Ω × Ω => sprog L (N q.1) (K q.1) (N q.2) r := by
      have e5 : (fun q : Ω × Ω => sprog L (N q.1) (K q.1) (N q.2) r) =
          (fun p : (Counts × Cell.Bits) × Counts => sprog L p.1.1 p.1.2 p.2 r) ∘
            fun q : Ω × Ω => ((N q.1, K q.1), N q.2) := by
        funext q; rfl
      rw [e5]; exact (sprog_meas r).comp hrec
    have e6 : (fun q : Ω × Ω =>
        F (sprog L (N q.1) (K q.1) (N q.2) r) (slots L e (N q.2) (K q.2))) =
        uncurry F ∘ fun q : Ω × Ω => (sprog L (N q.1) (K q.1) (N q.2) r, slots L e (N q.2) (K q.2)) := by
      funext q; rfl
    have hF : Measurable fun q : Ω × Ω =>
        F (sprog L (N q.1) (K q.1) (N q.2) r) (slots L e (N q.2) (K q.2)) := by
      rw [e6]; exact mF.comp (hsp.prodMk hz)
    have he : S = (fun q : Ω × Ω =>
        F (sprog L (N q.1) (K q.1) (N q.2) r) (slots L e (N q.2) (K q.2))) ⁻¹' {1} := by
      ext q
      simp only [S, F, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      by_cases hq : wins v f g s
        (fill (arcs L) (sprog L (N q.1) (K q.1) (N q.2) r) (slots L e (N q.2) (K q.2)))
      · simp [hq]
      · simp [hq]
    rw [he]
    exact hF (measurableSet_singleton 1)
  refine hS.nullMeasurableSet.congr ?_
  refine Filter.eventuallyEqSet_iff.mpr ?_
  filter_upwards [h1, h2] with q hq1 hq2
  simp only [S, mem_ofPred_eq]
  rw [paired_eq, ← fill_eq, program_sprog hq1 hq2]

end ExteriorModel

end TetrominoDeposition.Ring
