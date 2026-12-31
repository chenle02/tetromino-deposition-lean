/-
Le Chen. From `ZeroStationary` to `ZeroExclusion`, step 3c: the confined paths from an interval of
outputs to an interval of sites. Shifts have the same probability, and strips without a common site
are independent. With many strips one of them has such a path.
-/
module

public import TetrominoDeposition.Mix.ZeroExclude.Local
public import TetrominoDeposition.Mix.ZeroExclude.Law

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroExclude

open Graphical ZeroTails

/-! ### Shifts -/

section Move

variable {n : Counts} {w : Noise} {a s t : Time} {p x y : ℤ} {S : Set ℤ}

/-- The sites of S moved by p. -/
def moved (p : ℤ) (S : Set ℤ) : Set ℤ := {i | i - p ∈ S}

lemma keep_move (n : Counts) (S : Set ℤ) (a : Time) (p : ℤ) :
    keepClocks S (moveClocks a p n) = moveClocks a p (keepClocks (moved p S) n) := by
  funext i u
  by_cases h : i ∈ S
  · have h' : i + p ∈ moved p S := by simpa [moved] using h
    simp [keepClocks, moveClocks, h, h']
  · have h' : i + p ∉ moved p S := by simpa [moved] using h
    simp [keepClocks, moveClocks, h, h']

lemma keep_move' (w : Noise) (S : Set ℤ) (a : Time) (p : ℤ) :
    keepNoise S (moveNoise a p w) = moveNoise a p (keepNoise (moved p S) w) := by
  funext i u
  by_cases h : i ∈ S
  · have h' : i + p ∈ moved p S := by simpa [moved] using h
    simp [keepNoise, moveNoise, h, h']
  · have h' : i + p ∉ moved p S := by simpa [moved] using h
    simp [keepNoise, moveNoise, h, h']

variable {Ω : Type*} {N : Ω → Counts} {W : Ω → Noise} {τ : ℕ → Time} {B : ℕ → Set ℤ}

lemma step_move {ω : Ω} (hω : Fine (N ω) (W ω))
    (hω' : Fine (moveClocks a p (N ω)) (moveNoise a p (W ω))) (hst : s ≤ t) {c : ℝ} :
    ω ∈ step S (fun ω => moveClocks a p (N ω)) (fun ω => moveNoise a p (W ω)) s t y x c ↔
      ω ∈ step (moved p S) N W (a + s) (a + t) (y + p) (x + p) c := by
  rw [step_iff (N := fun ω => moveClocks a p (N ω)) (W := fun ω => moveNoise a p (W ω)) hω' hst,
    step_iff hω (add_le_add_right hst a)]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  rw [keep_move, keep_move']
  exact hop_move (keep_good hω.1).1 (keep_cadlag hω.2) a s t p x y q

lemma confined_move {ω : Ω} (hω : Fine (N ω) (W ω))
    (hω' : Fine (moveClocks a p (N ω)) (moveNoise a p (W ω))) (hτ : Monotone τ) (j : ℕ) (y x : ℤ)
    (c : ℝ) :
    ω ∈ confined B τ (fun ω => moveClocks a p (N ω)) (fun ω => moveNoise a p (W ω)) j y x c ↔
      ω ∈ confined (fun i => moved p (B i)) (fun i => a + τ i) N W j (y + p) (x + p) c := by
  induction j generalizing y c with
  | zero => simp [confined]
  | succ j ih =>
    simp only [confined, mem_iUnion]
    constructor
    · rintro ⟨z,hz,r,h₁,h₂⟩
      exact ⟨z + p,by simpa [moved] using hz,r,(step_move hω hω' (hτ (Nat.le_succ j))).mp h₁,
        (ih z _).mp h₂⟩
    · rintro ⟨z,hz,r,h₁,h₂⟩
      obtain ⟨z,rfl⟩ : ∃ z', z = z' + p := ⟨z - p,by ring⟩
      exact ⟨z,by simpa [moved] using hz,r,(step_move hω hω' (hτ (Nat.le_succ j))).mpr h₁,
        (ih z _).mpr h₂⟩

end Move

/-! ### Tubes -/

section Tube

variable {Ω : Type*}

/-- Confined paths over K steps from the outputs Y to the sites X with noise above a level, all
moved by a in time and by p in space. -/
def tube (B : ℕ → Set ℤ) (τ : ℕ → Time) (K : ℕ) (Y X : Set ℤ) (lev : ℤ → ℤ → ℝ) (N : Ω → Counts)
    (W : Ω → Noise) (a : Time) (p : ℤ) : Set Ω :=
  ⋃ y : ℤ, ⋃ _ : y ∈ Y, ⋃ x : ℤ, ⋃ _ : x ∈ X,
    confined (fun i => moved p (B i)) (fun i => a + τ i) N W K (y + p) (x + p) (lev y x)

variable {N : Ω → Counts} {W : Ω → Noise} {τ : ℕ → Time} {B : ℕ → Set ℤ} {K : ℕ} {Y X : Set ℤ}
  {lev : ℤ → ℤ → ℝ}

lemma tube_read (a : Time) (p : ℤ) :
    MeasurableSet[Read N W (fun i => a + τ i) (stairs fun i => moved p (B i))]
      (tube B τ K Y X lev N W a p) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => confined_read K _ _ _

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma read_le (h : ∀ a t p, Measurable (cell N W a t p)) (K : Set ((ℤ × Bool) × ℕ)) :
    Read N W τ K ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun _ _ => (h _ _ _).comap_le

lemma cell_canon (a t : Time) (p : ℤ × Bool) :
    Measurable (cell (Prod.fst : Counts × Noise → Counts) Prod.snd a t p) := by
  have ev {E : Type} [MeasurableSpace E] (i : ℤ) (u : Time) :
      Measurable fun v : ℤ → Time → E => v i u :=
    (measurable_pi_apply u).comp (measurable_pi_apply i)
  have j (u : Time) :
      Measurable (joint (Prod.fst : Counts × Noise → Counts) Prod.snd p u) := by
    rcases p with ⟨i,b⟩
    cases b
    · exact (ev i u).comp measurable_snd
    · exact (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp ((ev i u).comp measurable_fst)
  exact Measurable.of_eval fun _ => (j _).sub (j _)

omit [MeasurableSpace Ω] in
lemma confined_pre (M : Ω → Counts) (V : Ω → Noise) (B : ℕ → Set ℤ) (τ : ℕ → Time) (j : ℕ)
    (y x : ℤ) (c : ℝ) : confined B τ M V j y x c =
      (fun ω => (M ω,V ω)) ⁻¹' confined B τ Prod.fst Prod.snd j y x c := by
  induction j generalizing y c with
  | zero => rfl
  | succ j ih =>
    simp only [confined, preimage_iUnion, preimage_inter]
    refine iUnion_congr fun z => iUnion_congr fun _ => iUnion_congr fun r => ?_
    rw [ih z]
    congr 1
    simp only [step, reach, preimage_iUnion, preimage_iInter]
    rfl

omit [IsProbabilityMeasure P] in
lemma tube_meas (h : StickyNoise P N W) (a : Time) (p : ℤ) :
    MeasurableSet (tube B τ K Y X lev N W a p) := read_le (cell_meas h) _ _ (tube_read a p)

/-- **Shifts keep the probability.** -/
theorem tube_prob (h : BrownianClocks P N W) (hτ : Monotone τ) (a : Time) (p : ℤ) :
    P (tube B τ K Y X lev N W a p) = P (tube B τ K Y X lev N W 0 0) := by
  have key (a : Time) (p : ℤ) : P (tube B τ K Y X lev N W a p) =
      P (tube B τ K Y X lev (fun ω => moveClocks a p (N ω)) (fun ω => moveNoise a p (W ω)) 0
        0) := by
    refine measure_congr ?_
    filter_upwards [paths_good h,paths_good (move_clocks h a p)] with ω hω hω'
    simp only [tube, mem_iUnion, exists_prop]
    refine exists_congr fun y => and_congr_right fun _ => exists_congr fun x =>
      and_congr_right fun _ => ?_
    rw [← confined_move hω hω' hτ]
    simp [moved]
  let T : Set (Counts × Noise) := tube B τ K Y X lev Prod.fst Prod.snd 0 0
  have law (M : Ω → Counts) (V : Ω → Noise) (g : BrownianClocks P M V) :
      P (tube B τ K Y X lev M V 0 0) = P.map (fun ω => (M ω,V ω)) T := by
    rw [Measure.map_apply (g.1.1.prodMk g.2.1) (read_le cell_canon _ _ (tube_read 0 0))]
    refine congrArg P ?_
    simp only [tube, preimage_iUnion]
    exact iUnion_congr fun y => iUnion_congr fun _ => iUnion_congr fun x => iUnion_congr fun _ =>
      confined_pre M V _ _ K _ _ _
  rw [key a p, law _ _ (move_clocks h a p), law _ _ h, (env_law (move_clocks h a p) h).map_eq]

/-- **Strips without a common site are independent.** -/
theorem tube_indep (h : BrownianClocks P N W) (hτ : Monotone τ) {p p' : ℤ}
    (away : ∀ j, Disjoint (moved p (B j)) (moved p' (B j))) :
    IndepSet (tube B τ K Y X lev N W 0 p) (tube B τ K Y X lev N W 0 p') P := by
  have hs : StickyNoise P N W := (mix h).toStickyNoise
  have hτ' : Monotone fun i => 0 + τ i := fun i j hij => add_le_add_right (hτ hij) 0
  have := indep_iSup_of_disjoint (fun k => (cell_meas hs _ _ _).comap_le) (cell_indep hs hτ')
    (S := stairs fun i => moved p (B i)) (T := stairs fun i => moved p' (B i))
    (Set.disjoint_left.mpr fun k hk hk' => Set.disjoint_left.mp (away k.2) hk hk')
  exact this.indepSet_of_measurableSet (tube_read 0 p) (tube_read 0 p')

end Tube

/-! ### Many events that are independent in pairs -/

section Pairs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- m events, independent in pairs, each of probability at least r: none occurs with probability
at most 1/(m r). -/
theorem none_le {m : ℕ} {E : ℕ → Set Ω} (hE : ∀ i, MeasurableSet (E i))
    (hi : ∀ i j, i ≠ j → IndepSet (E i) (E j) P) {r : ℝ} (hr : 0 < r) (hm : 0 < m)
    (big : ∀ i, r ≤ P.real (E i)) : P.real (⋂ i ∈ Finset.range m, (E i)ᶜ) ≤ 1 / (m * r) := by
  let X (i : ℕ) : Ω → ℝ := (E i).indicator 1
  have mX (i : ℕ) : MemLp (X i) 2 P := (memLp_const 1).indicator (hE i).nullMeasurableSet
  have eX (i : ℕ) : ∫ ω, X i ω ∂P = P.real (E i) := integral_indicator_one (hE i)
  have vX (i : ℕ) : variance (X i) P ≤ P.real (E i) := by
    refine (variance_le_expectation_sq (mX i).aestronglyMeasurable).trans_eq ?_
    rw [← eX i]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ E i <;> simp [X, h]
  have iX (i j : ℕ) (hij : i ≠ j) : IndepFun (X i) (X j) P := by
    have m (i : ℕ) : MeasurableSpace.comap (X i) inferInstance ≤
        MeasurableSpace.generateFrom {E i} := by
      refine measurable_iff_comap_le.mp ?_
      exact Measurable.indicator (@measurable_const _ _ _ (MeasurableSpace.generateFrom {E i}) _)
        (MeasurableSpace.measurableSet_generateFrom rfl)
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right (hi i j hij) (m j)) (m i)
  let Z : Ω → ℝ := ∑ i ∈ Finset.range m, X i
  have mZ : MemLp Z 2 P := memLp_finsetSum' _ fun i _ => mX i
  let M : ℝ := ∑ i ∈ Finset.range m, P.real (E i)
  have eZ : ∫ ω, Z ω ∂P = M := by
    simp only [Z, Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (mX i).integrable one_le_two]
    exact Finset.sum_congr rfl fun i _ => eX i
  have vZ : variance Z P ≤ M := by
    rw [IndepFun.variance_sum (fun i _ => mX i) fun i _ j _ hij => iX i j hij]
    exact Finset.sum_le_sum fun i _ => vX i
  have hM : m * r ≤ M := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.range m) => big i
    simpa using this
  have h0 : 0 < (m : ℝ) * r := by positivity
  have hM0 : 0 < M := h0.trans_le hM
  have ch := meas_ge_le_variance_div_sq mZ hM0
  have sub : (⋂ i ∈ Finset.range m, (E i)ᶜ) ⊆ {ω | M ≤ |Z ω - ∫ ω, Z ω ∂P|} := by
    intro ω hω
    simp only [mem_iInter, mem_compl_iff] at hω
    have : Z ω = 0 := by
      simp only [Z, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i hi => by simp [X, hω i hi]
    rw [mem_ofPred_eq, this, eZ, zero_sub, abs_neg, abs_of_pos hM0]
  have := (measure_mono sub).trans ch
  have h₁ : variance Z P / M ^ 2 ≤ 1 / (m * r) := by
    calc _ ≤ M / M ^ 2 := by gcongr
      _ = 1 / M := by field_simp
      _ ≤ _ := by gcongr
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top this).trans
    ((ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))).trans_le h₁)

end Pairs

end TetrominoDeposition.Mix.ZeroExclude
