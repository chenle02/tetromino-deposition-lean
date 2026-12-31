/-
Le Chen. The limit in the size of the box at a fixed launch time: the expected gain D read in
a box converges below the gain read on the line. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.IncrementLine
public import TetrominoDeposition.Cell.LegBound
public import TetrominoDeposition.Cell.MeanHinge

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory ProbabilityTheory

open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open IncrementSupply

variable {n : Counts} {s t : Time} {a : ℤ} {y : ℤ}

/-! ### The two boundary terms -/

/-- D_k + D_{k+1} for a board, its cut and a reward. -/
def boundary (Z : Board) (k : ℤ) (h : Profile ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (holeTerm Z k k true h) + ENNReal.ofReal (holeTerm Z k (k+1) true h)

/-- D_k + D_{k+1} on the line at physical time s, i.e. age t − s (Chapter 15). -/
def lineGain (n : Counts) (B : Bits) (t s : Time) (y a : ℤ) : ℝ≥0∞ :=
  boundary (joint n (marks B) t s y a) (cut n (marks B) t s y a) (rest n (marks B) s)

/-- The same in the box [−q, q+1]. -/
def boxPair (y a : ℤ) (q : ℕ) (n : Counts) (B : Bits) (t s : Time) : ℝ≥0∞ :=
  boundary (score (boxRace y a q n B s t).original) (boxRace y a q n B s t).cut (boxRest q n B s)

lemma joint_support (hn : good n) (hst : s ≤ t) (b : Marks) (y a : ℤ) :
    {j | joint n b t s y a j ≠ ⊥}.Finite := by
  refine ((starts_finite (b := b) (y := 0) hn hst).union
    (starts_finite (b := b) (y := y) hn hst)).subset fun j hj => ?_
  by_contra hc
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
  refine hj ?_
  simp only [joint, left, right, hc.1, hc.2]
  change max (⊥ : Value) ((⊥ : Value) + _) = ⊥
  simp

/-- The sites near the optimum are finitely many (for `ncard`). -/
lemma near_finite (hn : good n) (hst : s ≤ t) (b : Marks) (y a : ℤ) (h : ℝ) :
    {i : ℤ | ((best n b t y a - h : ℝ) : Value) ≤ total n b t s y a i}.Finite := by
  refine (joint_support hn hst b y a).subset fun i hi hb => ?_
  simp only [mem_ofPred_eq, total] at hi
  change joint n b t s y a i = ⊥ at hb
  rw [hb, WithBot.bot_add] at hi
  exact absurd hi (not_le.mpr (WithBot.bot_lt_coe _))

lemma pair_line (hn : good n) (hst : s ≤ t) (B : Bits) (y : ℤ) (hy : 1 ≤ y) (a : ℤ) :
    ∀ᶠ q : ℕ in atTop, boxPair y a q n B t s = lineGain n B t s y a := by
  have hZ := joint_support hn hst (marks B) y a
  have hf := fun j => (rest_line hn B s j).2
  filter_upwards [race_line hn hst B y hy a,
    holeTerm_eventually hZ (cut n (marks B) t s y a) (cut n (marks B) t s y a) true hf,
    holeTerm_eventually hZ (cut n (marks B) t s y a) (cut n (marks B) t s y a + 1) true hf]
    with q h1 h2 h3
  rw [boxPair, lineGain, h1.1, h1.2.1, boundary, boundary, h2, h3]

/-! ### Bounds uniform in the box -/

lemma race_values (d : ℤ) (L : ℕ) (y : ℤ) (b : ℝ) (w : List Launch) (h : Profile ℝ) :
    ∃ v, evaluates (score (w.foldl (boxSend d L) (runPair y 0 b)).original) h v := by
  rw [original_word]
  change ∃ v, evaluates (score (applyPair (start y (b-0*y)) _)) h v
  rw [pair_entries]
  exact ⟨_, evaluate_max (evaluate_search _ 0 0 _) (evaluate_search _ y _ _)⟩

lemma boundary_le {Z : Board} {k : ℤ} {h : Profile ℝ}
    (hE : ∀ h' : Profile ℝ, ∃ v, evaluates Z h' v) (h0 : ∀ j, 0 ≤ h j) (R : ℝ≥0∞) :
    boundary Z k h - (R + R + R) ≤ (2 * ENNReal.ofReal (h k) - R) +
      (2 * ENNReal.ofReal (h (k+1)) - R) + (2 * ENNReal.ofReal (h (k+2)) - R) := by
  have hb : boundary Z k h ≤ 2 * ENNReal.ofReal (h k) + 2 * ENNReal.ofReal (h (k+1)) +
      2 * ENNReal.ofReal (h (k+2)) := by
    have hx : ∀ i, ENNReal.ofReal (holeTerm Z k i true h) ≤ ENNReal.ofReal (h k) +
        ENNReal.ofReal (h (k+1)) + ENNReal.ofReal (h (k+2)) := fun i => by
      rw [← ENNReal.ofReal_add (h0 _) (h0 _),
        ← ENNReal.ofReal_add (add_nonneg (h0 _) (h0 _)) (h0 _)]
      exact ENNReal.ofReal_le_ofReal (holeTerm_le hE h0)
    refine (add_le_add (hx k) (hx (k+1))).trans_eq ?_
    ring
  exact (tsub_le_tsub_right hb _).trans (add_tsub_add_le_tsub_add_tsub.trans
    (add_le_add add_tsub_add_le_tsub_add_tsub le_rfl))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- The mean of the excess of twice a score over R. -/
def scoreTail (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (t : Time) (R : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, (2 * ENNReal.ofReal (rest (N ω) (marks (M ω)) t 0) - R) ∂P

lemma rest_meas (h : MarkedClocks α P N M) (s : Time) (j : ℤ) :
    AEMeasurable (fun ω => 2 * ENNReal.ofReal (rest (N ω) (marks (M ω)) s j)) P :=
  ((score_int h s j 0).aemeasurable.ennreal_ofReal).const_mul 2

lemma rest_tail (h : MarkedClocks α P N M) (hst : s ≤ t) (j : ℤ) (R : ℝ≥0∞) :
    ∫⁻ ω, (2 * ENNReal.ofReal (rest (N ω) (marks (M ω)) s j) - R) ∂P ≤ scoreTail P N M t R := by
  have hm : Measurable fun x : ℝ => 2 * ENNReal.ofReal x - R := by fun_prop
  have he := ((same_score (cell_inputs h) .output 0 s j).comp hm).lintegral_eq
  refine le_trans (le_of_eq he) (lintegral_mono_ae ?_)
  filter_upwards [search_event h.1] with ω hω
  exact tsub_le_tsub_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (score_time_mono hω.1 hω.2 (marks (M ω)) .output 0 0 hst)) 2) R

lemma scoreTail_zero (h : MarkedClocks α P N M) (t : Time) :
    scoreTail P N M t 0 ≠ ∞ ∧ Tendsto (fun r : ℕ => scoreTail P N M t r) atTop (𝓝 0) := by
  have hf : ∫⁻ ω, 2 * ENNReal.ofReal (rest (N ω) (marks (M ω)) t 0) ∂P ≠ ∞ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (score_int h t 0 0).lintegral_lt_top.ne
  refine ⟨by simpa only [scoreTail, tsub_zero] using hf, ?_⟩
  have := tendsto_lintegral_of_dominated_convergence' (μ := P) (f := fun _ => 0)
    (F := fun (r : ℕ) ω => 2 * ENNReal.ofReal (rest (N ω) (marks (M ω)) t 0) - r)
    _ (fun r => (rest_meas h t 0).sub_const _) (fun r => Eventually.of_forall fun ω => tsub_le_self)
    hf (Eventually.of_forall fun ω => ?_)
  · rw [lintegral_zero] at this
    exact this
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (r := 2 * ENNReal.ofReal
      (rest (N ω) (marks (M ω)) t 0)) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
    filter_upwards [eventually_ge_atTop m] with r hr
    exact (tsub_eq_zero_of_le (hm.le.trans (Nat.cast_le.mpr hr))).symm

/-- A function of the two box words is measurable in the sample. -/
lemma words_meas (h : MarkedClocks α P N M) (d : ℤ) (L : ℕ) (hst : s ≤ t)
    (F : List Launch → List Launch → ℝ≥0∞) :
    AEMeasurable (fun ω => F (boxWord d L (N ω) (M ω) s t) (boxWord d L (N ω) (M ω) 0 s)) P := by
  have hw := fun w => words_indep d L h hst (({w} : Set (List Launch)).indicator 1) (F w)
  have hT : AEMeasurable (fun ω => ∑' w, ({w} : Set (List Launch)).indicator 1
      (boxWord d L (N ω) (M ω) s t) * F w (boxWord d L (N ω) (M ω) 0 s)) P :=
    AEMeasurable.tsum fun w => (hw w).1.mul (hw w).2.1
  refine hT.congr (Eventually.of_forall fun ω => ?_)
  change ∑' w, ({w} : Set (List Launch)).indicator 1 (boxWord d L (N ω) (M ω) s t) *
        F w (boxWord d L (N ω) (M ω) 0 s) = _
  rw [tsum_eq_single (boxWord d L (N ω) (M ω) s t)]
  · simp
  · intro w hne
    simp [hne.symm]

/-- `boxPair` as a function of the two box words. -/
def wordPair (y a : ℤ) (q : ℕ) (w v : List Launch) : ℝ≥0∞ :=
  let r := w.foldl (boxSend (-q : ℤ) (2*q+2)) (runPair y 0 a)
  boundary (score r.original) r.cut ((v.map (restore (-q : ℤ) (2*q+2))).foldr readRow flat)

lemma boxPair_word (hn : regular n) (B : Bits) (y a : ℤ) (q : ℕ) (t s : Time) :
    boxPair y a q n B t s = wordPair y a q (boxWord (-q : ℤ) (2*q+2) n B s t)
      (boxWord (-q : ℤ) (2*q+2) n B 0 s) := by
  rw [boxPair, boxRest, raw_word _ _ hn]
  rfl

lemma boxPair_meas (h : MarkedClocks α P N M) (hst : s ≤ t) (y a : ℤ) (q : ℕ) :
    AEMeasurable (fun ω => boxPair y a q (N ω) (M ω) t s) P := by
  refine (words_meas h (-q : ℤ) (2*q+2) hst (wordPair y a q)).congr ?_
  filter_upwards [regular_ae h.1] with ω hn
  exact (boxPair_word hn _ _ _ _ _ _).symm

/-- The tails of the box terms, uniformly in the box: the cut is independent
of the scores before the launch, and these have one law at all sites. -/
lemma pair_tail (h : MarkedClocks α P N M) (hst : s ≤ t) (y a : ℤ) (q : ℕ) (R : ℝ≥0∞) :
    ∫⁻ ω, (boxPair y a q (N ω) (M ω) t s - (R + R + R)) ∂P ≤ 3 * scoreTail P N M t R := by
  have e1 : ∫⁻ ω, (boxPair y a q (N ω) (M ω) t s - (R + R + R)) ∂P =
      ∫⁻ ω, (wordPair y a q (boxWord (-q : ℤ) (2*q+2) (N ω) (M ω) s t)
        (boxWord (-q : ℤ) (2*q+2) (N ω) (M ω) 0 s) - (R + R + R)) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [regular_ae h.1] with ω hn
    rw [boxPair_word hn]
  have hone := split_word (-q : ℤ) (2*q+2) h hst fun _ _ => 1
  simp only [lintegral_one, measure_univ, mul_one] at hone
  rw [e1, split_word (-q : ℤ) (2*q+2) h hst fun w v => wordPair y a q w v - (R + R + R)]
  calc _ ≤ ∑' w, (∫⁻ ω, ({w} : Set (List Launch)).indicator 1
          (boxWord (-q : ℤ) (2*q+2) (N ω) (M ω) s t) ∂P) * (3 * scoreTail P N M t R) := by
        refine tsum_le_tsum fun w => mul_le_mul_right ?_ _
        set k := (w.foldl (boxSend (-q : ℤ) (2*q+2)) (runPair y 0 a)).cut
        have hm := fun j => (rest_meas h s j).sub_const R
        calc _ ≤ ∫⁻ ω, ((2 * ENNReal.ofReal (rest (N ω) (marks (M ω)) s k) - R) +
                (2 * ENNReal.ofReal (rest (N ω) (marks (M ω)) s (k+1)) - R) +
                (2 * ENNReal.ofReal (rest (N ω) (marks (M ω)) s (k+2)) - R)) ∂P := by
              refine lintegral_mono_ae ?_
              filter_upwards [search_event h.1] with ω hω
              have hr := fun j => (rest_line hω.1 (M ω) s j).1 q
              have hx := fun j => tsub_le_tsub_right (mul_le_mul_right
                (ENNReal.ofReal_le_ofReal (hr j).2) (2:ℝ≥0∞)) R
              rw [wordPair, ← raw_word _ _ hω.1.1]
              exact (boundary_le (race_values _ _ _ _ w) (fun j => (hr j).1) R).trans
                (add_le_add (add_le_add (hx _) (hx _)) (hx _))
          _ ≤ 3 * scoreTail P N M t R := by
              have hA : AEMeasurable (fun ω =>
                  (2 * ENNReal.ofReal (rest (N ω) (marks (M ω)) s k) - R) +
                    (2 * ENNReal.ofReal (rest (N ω) (marks (M ω)) s (k+1)) - R)) P :=
                (hm k).add (hm (k+1))
              rw [lintegral_add_left' hA, lintegral_add_left' (hm k)]
              refine (add_le_add (add_le_add (rest_tail h hst _ R) (rest_tail h hst _ R))
                (rest_tail h hst _ R)).trans_eq ?_
              ring
    _ = 3 * scoreTail P N M t R := by rw [ENNReal.tsum_mul_right, ← hone, one_mul]

/-- At a fixed launch time the box terms do not exceed the line terms in the limit. -/
theorem pair_limsup (h : MarkedClocks α P N M) (hst : s ≤ t) (y : ℤ) (hy : 1 ≤ y) (a : ℤ) :
    limsup (fun q : ℕ => ∫⁻ ω, boxPair y a q (N ω) (M ω) t s ∂P) atTop ≤
      ∫⁻ ω, lineGain (N ω) (M ω) t s y a ∂P := by
  have key : ∀ r : ℕ, limsup (fun q : ℕ => ∫⁻ ω, boxPair y a q (N ω) (M ω) t s ∂P) atTop ≤
      ∫⁻ ω, lineGain (N ω) (M ω) t s y a ∂P + 3 * scoreTail P N M t r := by
    intro r
    let c : ℝ≥0∞ := r + r + r
    have hc : c ≠ ∞ := by simp [c]
    have hlim := tendsto_lintegral_of_dominated_convergence' (μ := P) (fun _ => c)
      (F := fun (q : ℕ) ω => min (boxPair y a q (N ω) (M ω) t s) c)
      (f := fun ω => min (lineGain (N ω) (M ω) t s y a) c)
      (fun q => (boxPair_meas h hst y a q).min aemeasurable_const)
      (fun q => Eventually.of_forall fun ω => min_le_right _ _) (by simpa using hc) (by
        filter_upwards [search_event h.1] with ω hω
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [pair_line hω.1 hst (M ω) y hy a] with q hq
        rw [hq])
    have hle : ∀ q : ℕ, ∫⁻ ω, boxPair y a q (N ω) (M ω) t s ∂P ≤
        ∫⁻ ω, min (boxPair y a q (N ω) (M ω) t s) c ∂P + 3 * scoreTail P N M t r := by
      intro q
      refine le_trans ?_ (add_le_add le_rfl (pair_tail h hst y a q r))
      rw [← lintegral_add_left' ((boxPair_meas h hst y a q).min aemeasurable_const)]
      refine lintegral_mono fun ω => ?_
      rcases le_total (boxPair y a q (N ω) (M ω) t s) c with hx | hx
      · simp only [min_eq_left hx]; exact le_self_add
      · simp only [min_eq_right hx]; exact le_add_tsub
    refine (limsup_le_limsup (Eventually.of_forall hle)).trans ?_
    rw [(hlim.add tendsto_const_nhds).limsup_eq]
    exact add_le_add (lintegral_mono fun ω => min_le_left _ _) le_rfl
  have ht := (ENNReal.Tendsto.const_mul (scoreTail_zero h t).2
    (Or.inr (ENNReal.ofNat_ne_top (n := 3)))).const_add (∫⁻ ω, lineGain (N ω) (M ω) t s y a ∂P)
  rw [mul_zero, add_zero] at ht
  exact ge_of_tendsto' ht key

end Competition

end TetrominoDeposition.Cell
