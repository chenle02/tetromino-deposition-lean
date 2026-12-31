/-
Le Chen. The edge chord, module 5 (windows): independent excerpts of successive time windows,
the window weights and the depth bound on chain variation. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.Edge.Box
public import TetrominoDeposition.Cell.FilmLaw
public import TetrominoDeposition.Cell.FilmProbe
public import TetrominoDeposition.Cell.FilmSlide
public import TetrominoDeposition.Cell.FilmCuts
public import TetrominoDeposition.Cell.ScoreClosure
public import TetrominoDeposition.Cell.DepthClosure
public import TetrominoDeposition.Cell.ReachInterval
public import TetrominoDeposition.Cell.PassageValue
public import TetrominoDeposition.Cell.JoinRoute
public import TetrominoDeposition.Cell.Stay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical
open Chord

/-! ### Successive windows of a film -/

section Film

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- The excerpts of the first k windows of length t. -/
def wins (t : Time) (k : ℕ) (f : Film) : Fin k → Film := fun i => excerpt (cut t i) t f

lemma excerpt_meas (a s : Time) : Measurable (excerpt a s) :=
  (early_meas s).comp (late_meas a)

lemma wins_meas (t : Time) (k : ℕ) : Measurable (wins t k) :=
  Measurable.of_eval fun _ => excerpt_meas _ _

lemma excerpt_zero (t : Time) (f : Film) : excerpt (cut t 0) t f = early t f := by
  simp [excerpt, cut, late_zero]

lemma excerpt_succ (t : Time) (i : ℕ) (f : Film) :
    excerpt (cut t (i + 1)) t f = excerpt (cut t i) t (late t f) := by
  have h : cut t (i + 1) = t + cut t i := by simp only [cut]; push_cast; ring
  simp only [excerpt, late_add, h]

lemma wins_succ (t : Time) (k : ℕ) :
    wins t (k + 1) = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Film) 0).symm ∘
      Prod.map id (wins t k) ∘ separate t := by
  funext f j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [wins, separate, excerpt_zero]
  · simp [wins, separate, excerpt_succ]

/-- The excerpts of successive windows are independent copies of the past law. -/
theorem wins_law (hc : MarkedClocks α ρ frames flags) (t : Time) (k : ℕ) :
    ρ.map (wins t k) = Measure.pi fun _ : Fin k => pastLaw ρ t := by
  induction k with
  | zero =>
    have h : wins t 0 = fun _ => (fun i => i.elim0 : Fin 0 → Film) :=
      funext fun _ => funext fun i => i.elim0
    rw [h, Measure.map_const, measure_univ, one_smul,
      Measure.pi_of_empty _ (fun i => i.elim0 : Fin 0 → Film)]
  | succ k ih =>
    have hw : MeasurePreserving (wins t k) ρ (Measure.pi fun _ : Fin k => pastLaw ρ t) :=
      ⟨wins_meas t k, ih⟩
    have he := MeasurePreserving.symm _
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => pastLaw ρ t) 0)
    have hp := (MeasurePreserving.id (pastLaw ρ t)).prod hw
    rw [wins_succ]
    exact (he.comp (hp.comp (split_film hc t))).map_eq

lemma excerpt_law (hc : MarkedClocks α ρ frames flags) (t : Time) (i : ℕ) :
    ρ.map (excerpt (cut t i) t) = pastLaw ρ t := by
  have h : excerpt (cut t i) t = early t ∘ late (cut t i) := rfl
  rw [h, ← Measure.map_map (early_meas t) (late_meas _), (late_mp hc _).map_eq]
  rfl

/-- Independence of a sequence from independence of all its initial segments. -/
lemma iIndepFun_nat {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {μ : Measure Ω}
    {F : ℕ → Ω → β} (h : ∀ K, iIndepFun (fun i : Fin K => F i) μ) : iIndepFun F μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hS
  have hK : ∀ m ∈ S, m < S.sup id + 1 := fun m hm =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)
  set S' : Finset (Fin (S.sup id + 1)) := Finset.univ.filter fun i => (i : ℕ) ∈ S
  have hS' : S = S'.map Fin.valEmbedding := by
    ext m
    simp only [S', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    exact ⟨fun hm => ⟨⟨m, hK m hm⟩, hm, rfl⟩, by rintro ⟨i, hi, rfl⟩; exact hi⟩
  have key := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (h (S.sup id + 1))) S'
    (sets := fun i => sets i) (fun i hi => hS i (Finset.mem_filter.mp hi).2)
  calc μ (⋂ i ∈ S, F i ⁻¹' sets i)
      = μ (⋂ i ∈ S', F i ⁻¹' sets i) := by
        congr 1
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, S', Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨fun H i hi => H i hi, fun H m hm => H ⟨m, hK m hm⟩ hm⟩
    _ = ∏ i ∈ S', μ (F i ⁻¹' sets i) := key
    _ = ∏ i ∈ S, μ (F i ⁻¹' sets i) := by
        conv_rhs => rw [hS', Finset.prod_map]
        rfl

/-- The excerpts of all successive windows are independent. -/
theorem excerpts_indep (hc : MarkedClocks α ρ frames flags) (t : Time) :
    iIndepFun (fun i : ℕ => excerpt (cut t i) t) ρ := by
  refine iIndepFun_nat fun K => ?_
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (excerpt_meas _ _).aemeasurable]
  simp only [excerpt_law hc]
  exact wins_law hc t K

/-- Independence pulls back along a measure preserving map. -/
lemma iIndepFun_pullback {Ω S ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace β] {P : Measure Ω} {ρ : Measure S} {g : Ω → S}
    (hg : MeasurePreserving g P ρ) {F : ι → S → β} (hF : ∀ i, Measurable (F i))
    (h : iIndepFun F ρ) : iIndepFun (fun i => F i ∘ g) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S sets hS
  have hm : ∀ i ∈ S, MeasurableSet (F i ⁻¹' sets i) := fun i hi => hF i (hS i hi)
  have h1 : (⋂ i ∈ S, (F i ∘ g) ⁻¹' sets i) = g ⁻¹' ⋂ i ∈ S, F i ⁻¹' sets i := by
    ext ω; simp
  rw [h1, hg.measure_preimage (Finset.measurableSet_biInter S hm).nullMeasurableSet, h S hS]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Set.preimage_comp, hg.measure_preimage (hm i hi).nullMeasurableSet]

/-- Reversal of the first k indices. -/
def rev (k : ℕ) (i : ℕ) : ℕ := if i < k then k - 1 - i else i

lemma rev_injective (k : ℕ) : Function.Injective (rev k) := by
  intro i j h
  simp only [rev] at h
  split_ifs at h <;> omega

end Film

/-! ### Window weights -/

section Weights

open Classical

variable {f : Film}

/-- The largest path weight into y inside a window of duration s (zero if none is positive). -/
def pathTop (s : Time) (g : Film) (y : ℤ) : ℝ :=
  ⨆ x : ℤ, ⨆ q : ℤ, if probe (initialWindow s) x y q (tape g) then (q : ℝ) else 0

/-- The largest rightward reach into y inside a window of duration s. -/
def reachTop (s : Time) (g : Film) (y : ℤ) : ℝ :=
  ⨆ m : ℕ, if ∃ q : ℤ, probe (initialWindow s) (y + m) y q (tape g) then (m : ℝ) else 0

lemma probe_film_meas (w : Window) (x y q : ℤ) :
    MeasurableSet {g : Film | probe w x y q (tape g)} :=
  tape_meas (probe_meas w x y q)

lemma pathTop_meas (s : Time) (y : ℤ) : Measurable fun g => pathTop s g y := by
  unfold pathTop
  exact Measurable.iSup fun x => Measurable.iSup fun q =>
    Measurable.ite (probe_film_meas _ _ _ _) measurable_const measurable_const

lemma reachTop_meas (s : Time) (y : ℤ) : Measurable fun g => reachTop s g y := by
  unfold reachTop
  refine Measurable.iSup fun m => Measurable.ite ?_ measurable_const measurable_const
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun q => probe_film_meas _ _ _ _

lemma reachTop_nonneg (s : Time) (g : Film) (y : ℤ) : 0 ≤ reachTop s g y :=
  Real.iSup_nonneg fun m => by split_ifs <;> positivity

lemma flags_marks (f : Film) : f.val.2 = marks (flags f) := congrArg Prod.snd (tape_eq f)

/-- The window weight is the line score at slope zero over the window. -/
lemma pathTop_eq (hf : readyFilm f) (a s : Time) (y : ℤ) :
    pathTop s (excerpt a s f) y =
      lineScore (frames f) f.val.2 y ⟨(a, a + s), le_self_add⟩ .output 0 := by
  have hP := scoreLaws.{0}.1 (frames f) hf.1 hf.2 f.val.2 y ⟨(a, a + s), le_self_add⟩ .output 0
  dsimp only at hP
  obtain ⟨hG, -, h0, -⟩ := hP
  set L := lineScore (frames f) f.val.2 y ⟨(a, a + s), le_self_add⟩ .output 0
  have hterm : ∀ x q : ℤ,
      (if probe (initialWindow s) x y q (tape (excerpt a s f)) then (q : ℝ) else 0) ≤ L := by
    intro x q
    split_ifs with hp
    · rw [probe_excerpt hf] at hp
      obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp
        (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hp))
      have hmem : ((x - y, v) : ℤ × ℤ) ∈
          choices (frames f) f.val.2 y ⟨(a, a + s), le_self_add⟩ .output := by
        show passage _ _ a (a + s) (y + (x - y)) y = ↑v
        rw [show y + (x - y) = x by ring]; exact hv.symm
      have hvL := hG.2 ⟨_, hmem, rfl⟩
      simp only [pay, zero_mul, add_zero] at hvL
      rw [← hv, WithBot.coe_le_coe] at hp
      exact (Int.cast_le.mpr hp).trans hvL
    · exact h0
  have hin : ∀ x, BddAbove (Set.range fun q : ℤ =>
      if probe (initialWindow s) x y q (tape (excerpt a s f)) then (q : ℝ) else 0) :=
    fun x => ⟨L, by rintro _ ⟨q, rfl⟩; exact hterm x q⟩
  have hx : ∀ x : ℤ, (⨆ q : ℤ,
      if probe (initialWindow s) x y q (tape (excerpt a s f)) then (q : ℝ) else 0) ≤ L :=
    fun x => ciSup_le (hterm x)
  unfold pathTop
  apply le_antisymm
  · exact ciSup_le hx
  · obtain ⟨⟨i, v⟩, hc, hpay⟩ := hG.1
    have hv : passage (frames f) f.val.2 a (a + s) (y + i) y = ↑v := hc
    have hpr : probe (initialWindow s) (y + i) y v (tape (excerpt a s f)) :=
      (probe_excerpt hf a s _ _ _).mpr (le_of_eq hv.symm)
    have hL : L = v := by rw [← hpay]; simp [pay]
    refine le_ciSup_of_le ⟨L, by rintro _ ⟨x, rfl⟩; exact hx x⟩ (y + i) ?_
    refine le_ciSup_of_le (hin (y + i)) v ?_
    rw [ite_eq_left hpr, hL]

lemma reward_le_pathTop (hf : readyFilm f) {a s : Time} {x y q : ℤ}
    (h : passage (frames f) f.val.2 a (a + s) x y = ↑q) :
    (q : ℝ) ≤ pathTop s (excerpt a s f) y := by
  rw [pathTop_eq hf]
  have hP := scoreLaws.{0}.1 (frames f) hf.1 hf.2 f.val.2 y ⟨(a, a + s), le_self_add⟩ .output 0
  dsimp only at hP
  have hmem : ((x - y, q) : ℤ × ℤ) ∈
      choices (frames f) f.val.2 y ⟨(a, a + s), le_self_add⟩ .output := by
    show passage _ _ a (a + s) (y + (x - y)) y = ↑q
    rwa [show y + (x - y) = x by ring]
  have hq := hP.1.2 ⟨_, hmem, rfl⟩
  simpa [pay] using hq

lemma reachTerm_le (hf : readyFilm f) (a s : Time) (y : ℤ) (m : ℕ) :
    (if ∃ q : ℤ, probe (initialWindow s) (y + m) y q (tape (excerpt a s f)) then (m : ℝ)
      else 0) ≤ outward true (frames f) (flags f) a (a + s) y := by
  split_ifs with h
  · obtain ⟨q, hq⟩ := h
    rw [probe_excerpt hf] at hq
    have hne : passage (frames f) (marks (flags f)) a (a + s) (y + m) y ≠ ⊥ := by
      rw [← flags_marks f]; exact ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hq)
    have h2 := ((reach_interval hf.1 le_self_add).mp hne).2
    have hm : m ≤ outward true (frames f) (flags f) a (a + s) y := by omega
    exact_mod_cast hm
  · positivity

lemma reach_le (hf : readyFilm f) {a s : Time} {x y : ℤ}
    (h : passage (frames f) f.val.2 a (a + s) x y ≠ ⊥) :
    ((x - y : ℤ) : ℝ) ≤ reachTop s (excerpt a s f) y := by
  rcases le_or_gt x y with hxy | hxy
  · have h0 : ((x - y : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : x - y ≤ 0)
    exact h0.trans (reachTop_nonneg _ _ _)
  · obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp h
    have hx : y + (((x - y).toNat : ℕ) : ℤ) = x := by omega
    have hp : ∃ q : ℤ,
        probe (initialWindow s) (y + (((x - y).toNat : ℕ) : ℤ)) y q (tape (excerpt a s f)) :=
      ⟨v, by rw [hx, probe_excerpt hf, ← hv]⟩
    unfold reachTop
    refine le_ciSup_of_le ⟨_, by rintro _ ⟨m, rfl⟩; exact reachTerm_le hf a s y m⟩
      (x - y).toNat ?_
    rw [ite_eq_left hp]
    exact_mod_cast Int.self_le_toNat (x - y)

lemma reachTop_le (hf : readyFilm f) (a s : Time) (y : ℤ) :
    reachTop s (excerpt a s f) y ≤ outward true (frames f) (flags f) a (a + s) y := by
  unfold reachTop
  exact ciSup_le (reachTerm_le hf a s y)

lemma pathTop_early (hf : readyFilm f) (t : Time) (y : ℤ) :
    pathTop t (early t f) y = lineScore (frames f) f.val.2 y (initialWindow t) .output 0 := by
  have h := pathTop_eq hf 0 t y
  have he : excerpt 0 t f = early t f := by simp [excerpt, late_zero]
  have hw : (⟨(0, 0 + t), le_self_add⟩ : Window) = initialWindow t :=
    Subtype.ext (by simp [initialWindow])
  rw [he] at h
  rw [h, hw]

end Weights

/-! ### The depth bound on the variation of a chain -/

section Variation

variable {n : Counts} {b : Bits}

lemma route_of_ne_bot (hn : good n) {s t : Time} (hst : s ≤ t) {c : Marks} {x y : ℤ}
    (h : passage n c s t x y ≠ ⊥) : ∃ cs q, Route n c s y (Set.Ioc s t) cs x q := by
  obtain ⟨q, -, cs, hcs⟩ := optimal_weight hn hst h
  exact ⟨cs, q, hcs⟩

/-- A finite chain concatenates into one route whose length bounds the variation. -/
lemma chain_route (hn : good n) (t : Time) (p : ℕ → ℤ) :
    ∀ k, chainSum n (marks b) t p k ≠ ⊥ →
      ∃ cs q, Route n (marks b) 0 (p k) (Set.Ioc 0 (cut t k)) cs (p 0) q ∧
        (∑ j ∈ Finset.range k, |p j - p (j + 1)| : ℤ) ≤ cs.length
  | 0, _ => by
    have h0 : cut t 0 = 0 := by simp [cut]
    have hne : passage n (marks b) 0 0 (p 0) (p 0) ≠ ⊥ := by
      rw [passage_instant hn]; simp
    obtain ⟨cs, q, hr⟩ := route_of_ne_bot hn le_rfl hne
    exact ⟨cs, q, by rw [h0]; exact hr, by simp⟩
  | k + 1, h => by
    rw [chainSum_succ, WithBot.add_ne_bot] at h
    obtain ⟨cs, q, hr, hsum⟩ := chain_route hn t p k h.1
    obtain ⟨l, d, hl⟩ := route_of_ne_bot hn (cut_mono t (Nat.le_succ k)) h.2
    have hb := ((twoSearches.{0}.1 _ _ _ _ _ _ _ _ hl).2.2 .output).2 b rfl
    refine ⟨l ++ cs, q + d, join_route (zero_le (a := cut t k)) (cut_mono t (Nat.le_succ k)) hl hr, ?_⟩
    rw [Finset.sum_range_succ, List.length_append]
    push_cast
    linarith [hb.2.1]

/-- The total variation of a finite chain is at most the depth over the whole window. -/
theorem chain_variation (hn : good n) (he : exactDepth n) (t : Time) (p : ℕ → ℤ) (k : ℕ)
    (hq : chainSum n (marks b) t p k ≠ ⊥) :
    (∑ j ∈ Finset.range k, |p j - p (j + 1)| : ℤ) ≤
      extent (seek .output n {0} {-1, 0, 1} 0 (cut t k) (p k)) := by
  obtain ⟨cs, q, hr, hsum⟩ := chain_route hn t p k hq
  have hs := (((twoSearches.{0}.1 _ _ _ _ _ _ _ _ hr).2.2 .output).2 b rfl).1
  have hle := (he .output {0} {-1, 0, 1} 0 (cut t k) zero_le (p k) cs.length).mp hs
  exact hsum.trans (by exact_mod_cast hle)

end Variation

end TetrominoDeposition.Cell.Edge
