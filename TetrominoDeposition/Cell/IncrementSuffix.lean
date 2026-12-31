/-
Le Chen. The law of the ordinary step at an inserted launch: the strict prefix is independent
of the clocks before the launch, and the enlarged letters of the strict suffix have the law of
the original box letters. Book, Chapters 13 and 15.
-/
module

public import TetrominoDeposition.Cell.IncrementInserted
public import TetrominoDeposition.Cell.FreshClosure
public import TetrominoDeposition.Cell.QuietCut
public import TetrominoDeposition.Cell.RandomLength

@[expose] public section
noncomputable section

open Function Set MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {n : Counts} {s t T : Time} {x : ClockField} {J : List Key} {Λ : Finset ℤ}

/-! ### The words of a schedule -/

lemma sched_timed (hn : regular n) (B : Bits) (g : schedule n Λ s T J) :
    TimedList Λ (fieldOf n B) (Ioc s T) (J.map fun z => ((z.1, B z), stamp n T z)) := by
  refine ⟨List.pairwise_map.mpr g.2, ?_⟩
  rintro ⟨⟨i, e⟩, v⟩
  simp only [List.mem_map]
  constructor
  · rintro ⟨z, hz, he⟩
    cases he
    obtain ⟨h1, h2, h3⟩ := g.valid hn hz
    refine ⟨((g.1 z).mp hz).1, h1, (stream_ring hn B _).mpr ⟨h2, ?_⟩⟩
    exact congrArg B h3
  · rintro ⟨hi, hv, hr⟩
    obtain ⟨hr', hb⟩ := (stream_ring hn B e).mp hr
    obtain ⟨h1, h2⟩ := arrival_of_ring hn hr' hv.2
    refine ⟨(i, leftLim (n i) v), (g.1 _).mpr ⟨hi, (hn i).2.1.le_leftLim hv.1, h1⟩, ?_⟩
    exact Prod.ext (Prod.ext rfl hb) h2

variable (d : ℤ) (L : ℕ)

/-- The launches of the box on (s, T] with marks and times. -/
def boxTimed (n : Counts) (B : Bits) (s T : Time) : List (Letter × Time) :=
  (boxSched d L n s T).map fun z => ((z.1, B z), stamp n T z)

lemma boxTimed_spec (hn : regular n) (B : Bits) (s T : Time) :
    TimedList (Finset.Ico d (d+L)) (fieldOf n B) (Ioc s T) (boxTimed d L n B s T) :=
  sched_timed hn B (boxSched_spec d L hn s T)

lemma boxTimed_word (n : Counts) (B : Bits) (s T : Time) :
    wordOf d L (boxTimed d L n B s T) = boxWord d L n B s T := by
  simp only [wordOf, boxTimed, boxWord, letters, List.map_map]
  rfl

/-- At a time without a launch the test reads the box words on (s, t] and (0, s]. -/
lemma test_field (hn : regular n) (B : Bits) (hst : s ≤ t) (hq : ∀ j, ¬ ring n j s)
    (y : ℤ) (b : ℝ) (i : ℤ) (e : Bool) :
    launchTest d L y b t i e (fieldOf n B, s) = ENNReal.ofReal
      (wordTerm d L y b (boxWord d L n B s t) (boxWord d L n B 0 s) i e) := by
  have g := keys_timed d L (clean_field hn B) t
  rw [test_words, ← boxTimed_word, ← boxTimed_word,
    timed_same (g.filter fun v => s < v) (boxTimed_spec d L hn B s t) fun j e' v =>
      and_congr_left fun _ => ⟨fun h => ⟨h.2, h.1.2⟩,
        fun h => ⟨⟨bot_le.trans_lt h.1, h.2⟩, h.1⟩⟩,
    timed_same (g.filter fun v => v < s) (boxTimed_spec d L hn B 0 s) fun j e' v =>
      and_congr_left fun hr => ⟨fun h => ⟨h.1.1, h.2.le⟩, fun h => ⟨⟨h.1, h.2.trans hst⟩,
        lt_of_le_of_ne h.2 fun he => hq j (he ▸ ((stream_ring hn B e').mp hr).1)⟩⟩]

/-! ### Words as functions of the field before and after a cut -/

/-- The box word read from a field up to its horizon. -/
def fieldWord (T : Time) (x : ClockField) : List Launch := wordOf d L (keysTimed d L x T)

lemma fieldWord_meas (T : Time) : @Measurable _ _ _ ⊤ (fieldWord d L T) := by
  let _ : MeasurableSpace (List (Key × Bool × Bool × Bool)) := ⊤
  let _ : MeasurableSpace (List Launch) := ⊤
  have h : fieldWord d L T =
      (fun l : List (Key × Bool × Bool × Bool) => l.map fun q => dec d L (q.1.1, q.2.1)) ∘
        launchData d L T ∘ fun x => (x, 0) := by
    funext x
    simp only [fieldWord, wordOf, keysTimed, launchData, comp_apply, List.map_map]
    rfl
  rw [h]
  exact measurable_from_top.comp ((launchData_meas d L T).comp measurable_prodMk_right)

lemma fieldWord_box (hn : regular n) (B : Bits) (T : Time) :
    fieldWord d L T (fieldOf n B) = boxWord d L n B 0 T := by
  rw [fieldWord, ← boxTimed_word, timed_same (keys_timed d L (clean_field hn B) T)
    (boxTimed_spec d L hn B 0 T) fun _ _ _ => Iff.rfl]

lemma fieldWord_through (s : Time) (x : ClockField) :
    fieldWord d L s (through (fun _ => s) x) = fieldWord d L s x := by
  have hc : ∀ i, countsOf (through (fun _ => s) x) i = fun r => countsOf x i (min r s) := fun _ => rfl
  have hk : keyStamp (through (fun _ => s) x) s = keyStamp x s := by
    funext z; simp [keyStamp, stamp, arrival, hc]
  have ha : activeOf d L (through (fun _ => s) x) s = activeOf d L x s := by
    ext z; simp [activeOf, mem_activeSlots, hc]
  have hb : bitsOf (through (fun _ => s) x) s = bitsOf x s := by
    funext z
    have : through (fun _ => s) x ∈ markSet s z ↔ x ∈ markSet s z := by
      simp [markSet, hk, point, arrival, through]
    simp only [bitsOf]
    exact decide_eq_decide.mpr this
  have hK : keysOf d L (through (fun _ => s) x) s = keysOf d L x s := by
    have hS : SortedKeys d L (through (fun _ => s) x) s = SortedKeys d L x s := by
      funext K; simp only [SortedKeys, ha, hk]
    exact congrArg (fun S : List Key → Prop => @dite _ (∃ K, S K) (Classical.propDecidable _)
      (fun h => h.choose) fun _ => []) hS
  simp only [fieldWord, keysTimed, hK, hb, hk]

lemma restart_clean (h : Clean x) (s : Time) : Clean (restart (fun _ => s) x) ∧
    ∀ j e v, 0 < v → (ring (fun l => restart (fun _ => s) x (l,e)) j v ↔
      ring (fun l => x (l,e)) j (s+v)) := by
  have hc : countsOf (restart (fun _ => s) x) = elapsed s (countsOf x) := by
    funext i r
    have a : x (i,true) s ≤ x (i,true) (s+r) := (h.2 true i).2.1 le_self_add
    have b : x (i,false) s ≤ x (i,false) (s+r) := (h.2 false i).2.1 le_self_add
    simp only [countsOf, restart, elapsed]
    omega
  exact ⟨⟨by rw [hc]; exact elapsed_regular h.1 s, fun e => elapsed_regular (h.2 e) s⟩,
    fun j e v hv => elapsed_ring (h.2 e) hv⟩

lemma fieldWord_restart (hn : regular n) (B : Bits) (hst : s ≤ t) :
    fieldWord d L (t-s) (restart (fun _ => s) (fieldOf n B)) = boxWord d L n B s t := by
  obtain ⟨hc, hr⟩ := restart_clean (clean_field hn B) s
  have g := keys_timed d L hc (t-s)
  have g' : TimedList (Finset.Ico d (d+L)) (fieldOf n B) (Ioc s t)
      ((keysTimed d L (restart (fun _ => s) (fieldOf n B)) (t-s)).map fun q => (q.1, s+q.2)) := by
    refine ⟨List.pairwise_map.mpr (g.1.imp fun h => add_lt_add_right h s), ?_⟩
    rintro ⟨⟨i, e⟩, v⟩
    simp only [List.mem_map]
    constructor
    · rintro ⟨⟨⟨i', e'⟩, v'⟩, hq, he⟩
      cases he
      obtain ⟨h1, h2, h3⟩ := (g.2 _).mp hq
      refine ⟨h1, ⟨lt_add_of_pos_right s h2.1, ?_⟩, (hr _ _ _ h2.1).mp h3⟩
      exact (add_le_add_right h2.2 s).trans_eq (add_tsub_cancel_of_le hst)
    · rintro ⟨h1, h2, h3⟩
      have hv : s + (v-s) = v := add_tsub_cancel_of_le h2.1.le
      have h0 : 0 < v-s := tsub_pos_of_lt h2.1
      refine ⟨((i,e),v-s), (g.2 _).mpr ⟨h1, ⟨h0, tsub_le_tsub_right h2.2 s⟩, ?_⟩, by rw [hv]⟩
      exact (hr _ _ _ h0).mpr (by rw [hv]; exact h3)
  rw [← boxTimed_word, ← timed_same g' (boxTimed_spec d L hn B s t) fun _ _ _ => Iff.rfl]
  simp only [fieldWord, wordOf, List.map_map]
  rfl

/-! ### Independence and the law of the suffix -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- The box words on (s, t] and on (0, s] are independent. -/
theorem words_indep (h : MarkedClocks α P N M) (hst : s ≤ t) (f g : List Launch → ℝ≥0∞) :
    AEMeasurable (fun ω => f (boxWord d L (N ω) (M ω) s t)) P ∧
    AEMeasurable (fun ω => g (boxWord d L (N ω) (M ω) 0 s)) P ∧
    IndepFun (fun ω => f (boxWord d L (N ω) (M ω) s t))
      (fun ω => g (boxWord d L (N ω) (M ω) 0 s)) P := by
  let _ : MeasurableSpace (List Launch) := ⊤
  let X := fun ω => fieldOf (N ω) (M ω)
  obtain ⟨mX, _, hf⟩ := freshRegions α Ω P N M h
  obtain ⟨mt, mr, hi, _⟩ := hf fun _ => s
  have mf : Measurable (f ∘ fieldWord d L (t-s)) := measurable_from_top.comp (fieldWord_meas d L _)
  have mg : Measurable (g ∘ fieldWord d L s) := measurable_from_top.comp (fieldWord_meas d L _)
  have ef : (f ∘ fieldWord d L (t-s)) ∘ (restart (fun _ => s) ∘ X) =ᵐ[P]
      fun ω => f (boxWord d L (N ω) (M ω) s t) := by
    filter_upwards [regular_ae h.1] with ω hn
    exact congrArg f (fieldWord_restart d L hn (M ω) hst)
  have eg : (g ∘ fieldWord d L s) ∘ (through (fun _ => s) ∘ X) =ᵐ[P]
      fun ω => g (boxWord d L (N ω) (M ω) 0 s) := by
    filter_upwards [regular_ae h.1] with ω hn
    exact congrArg g ((fieldWord_through d L s _).trans (fieldWord_box d L hn (M ω) s))
  exact ⟨(mf.comp (mr.comp mX)).aemeasurable.congr ef, (mg.comp (mt.comp mX)).aemeasurable.congr eg,
    (hi.symm.comp mf mg).congr ef eg⟩

variable [NeZero L]

/-- D at the inserted launch, with the original letters R before it: the
race on the prefix word, and the reward of R. -/
def freshTerm (y : ℤ) (b : ℝ) (pre : List Launch) (R : List Letter) (i : ℤ) (e : Bool) : ℝ :=
  let r := pre.foldl (boxSend d L) (runPair y 0 b)
  holeTerm (score r.original) r.cut i e (R.foldr readRow flat)

/-- For a fixed prefix word the moved suffix may be replaced by the raw one. -/
lemma suffix_law (h : MarkedClocks α P N M) (y : ℤ) (b : ℝ) (s : Time) (i : ℤ) (e : Bool)
    (w : List Launch) :
    ∫⁻ ω, ENNReal.ofReal (wordTerm d L y b w (boxWord d L (N ω) (M ω) 0 s) i e) ∂P =
      ∫⁻ ω, ENNReal.ofReal (freshTerm d L y b w (raw d L (N ω) (M ω) s) i e) ∂P := by
  let r := w.foldl (boxSend d L) (runPair y 0 b)
  have hl := (supplied_law h d L (boxSend d L r (some i, e)) s fun l =>
    holeTerm (score r.original) r.cut i e (l.foldr readRow flat)).comp ENNReal.measurable_ofReal
  refine Eq.trans (lintegral_congr_ae ?_) hl.lintegral_eq
  filter_upwards [regular_ae h.1] with ω hn
  rw [← supplied_boxWord d L hn]
  rfl

omit [NeZero L] in
/-- Split an expectation over the values of an independent word. -/
lemma split_word (h : MarkedClocks α P N M) (hst : s ≤ t) (F : List Launch → List Launch → ℝ≥0∞) :
    ∫⁻ ω, F (boxWord d L (N ω) (M ω) s t) (boxWord d L (N ω) (M ω) 0 s) ∂P =
      ∑' w, (∫⁻ ω, ({w} : Set (List Launch)).indicator 1 (boxWord d L (N ω) (M ω) s t) ∂P) *
        ∫⁻ ω, F w (boxWord d L (N ω) (M ω) 0 s) ∂P := by
  have hw := fun w => words_indep d L h hst (({w} : Set (List Launch)).indicator 1) (F w)
  have hp : ∀ ω, F (boxWord d L (N ω) (M ω) s t) (boxWord d L (N ω) (M ω) 0 s) =
      ∑' w, ({w} : Set (List Launch)).indicator 1 (boxWord d L (N ω) (M ω) s t) *
        F w (boxWord d L (N ω) (M ω) 0 s) := by
    intro ω
    rw [tsum_eq_single (boxWord d L (N ω) (M ω) s t)]
    · simp
    · intro w hne
      simp [hne.symm]
  simp_rw [hp]
  rw [lintegral_tsum (f := fun w ω => ({w} : Set (List Launch)).indicator 1
    (boxWord d L (N ω) (M ω) s t) * F w (boxWord d L (N ω) (M ω) 0 s))
    fun w => (hw w).1.mul (hw w).2.1]
  exact tsum_congr fun w =>
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (hw w).1 (hw w).2.1 (hw w).2.2

/-- Give the extra clock back its site. -/
def restore (z : Launch) : Letter := (z.1.getD (d+L-1), z.2)

/-- The original letters are the box word with the last site restored. -/
lemma raw_word (hn : regular n) (B : Bits) (s : Time) :
    raw d L n B s = (boxWord d L n B 0 s).map (restore d L) := by
  obtain ⟨J, g, hJ⟩ := raw_schedule hn d L B s
  rw [boxWord, boxSched_eq d L hn g, ← hJ, letters, List.map_map, List.map_map]
  refine List.map_congr_left fun z hz => ?_
  have hi := Finset.mem_Ico.mp ((g.1 z).mp hz).1
  simp only [comp_apply, restore, dec]
  split_ifs with hc
  · rfl
  · exact Prod.ext (show z.1 = d+L-1 by omega) rfl

/-- The expected test at a launch inserted at time s, in the original clocks:
the race on (s, t] and the reward of the original letters on (0, s]. -/
theorem fresh_law (h : MarkedClocks α P N M) (hs : 0 < s) (hst : s ≤ t)
    (y : ℤ) (b : ℝ) (i : ℤ) (e : Bool) :
    ∫⁻ ω, launchTest d L y b t i e (insertAt (i,e) s (fieldOf (N ω) (M ω)), s) ∂P =
      ∫⁻ ω, ENNReal.ofReal (freshTerm d L y b (boxWord d L (N ω) (M ω) s t)
        (raw d L (N ω) (M ω) s) i e) ∂P := by
  have h1 : ∫⁻ ω, launchTest d L y b t i e (insertAt (i,e) s (fieldOf (N ω) (M ω)), s) ∂P =
      ∫⁻ ω, ENNReal.ofReal (wordTerm d L y b (boxWord d L (N ω) (M ω) s t)
        (boxWord d L (N ω) (M ω) 0 s) i e) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [regular_ae h.1, ae_all_iff.mpr fun j => quiet_at h.1 j s] with ω hn hq
    rw [test_insert d L (clean_field hn (M ω)) hs (by rw [countsOf_field hn]; exact hq),
      test_field d L hn (M ω) hst hq]
  have h2 : ∫⁻ ω, ENNReal.ofReal (freshTerm d L y b (boxWord d L (N ω) (M ω) s t)
        (raw d L (N ω) (M ω) s) i e) ∂P =
      ∫⁻ ω, ENNReal.ofReal (freshTerm d L y b (boxWord d L (N ω) (M ω) s t)
        ((boxWord d L (N ω) (M ω) 0 s).map (restore d L)) i e) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [regular_ae h.1] with ω hn
    rw [raw_word d L hn]
  rw [h1, h2, split_word d L h hst fun w v => ENNReal.ofReal (wordTerm d L y b w v i e),
    split_word d L h hst fun w v => ENNReal.ofReal (freshTerm d L y b w (v.map (restore d L)) i e)]
  refine tsum_congr fun w => ?_
  rw [suffix_law d L h y b s i e w]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [regular_ae h.1] with ω hn
  rw [raw_word d L hn]

/-- Step 3 of 2b: the expected ordinary steps at one tag of the box, as an
integral over the launch time of D read in the original clocks. -/
theorem launch_fresh (h : MarkedClocks α P N M) (y : ℤ) (b : ℝ) (t : Time) {i : ℤ} (e : Bool)
    (hd : d ≤ i) (hi : i < d+L-1) :
    let X := fun ω => fieldOf (N ω) (M ω)
    (∫⁻ ω, ∑ k ∈ Finset.range (X ω (i,e) t),
        ENNReal.ofReal (launchTerm d L y b (N ω) (M ω) t (point (X ω) (i,e) t k) i e) ∂P) =
      (intensity α e : ℝ≥0∞) * ∫⁻ s in Ioc (0:ℝ) (t:ℝ), ∫⁻ ω,
        ENNReal.ofReal (freshTerm d L y b (boxWord d L (N ω) (M ω) s.toNNReal t)
          (raw d L (N ω) (M ω) s.toNNReal) i e) ∂P := by
  intro X
  rw [launch_insertion d L h y b t e hd hi]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  exact fresh_law d L h (Real.toNNReal_pos.mpr hs.1) (Real.toNNReal_le_iff_le_coe.mpr hs.2) y b i e

end Competition

end TetrominoDeposition.Cell
