/-
Le Chen. Proof of D9 of plan (c), for L:mix-cut-radii, Step 2 at one origin. At each dyadic
radius the clocks in a box are drawn anew. The boxes are any functions of the radius. The
shell variables of the refilled fields are independent over the shells. After division by a
power of the ratio of scales they have one exponential tail for all radii. So, for all but a
few fields, at most a small fraction of the radii is likely to be bad under the fresh clocks.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutRecords
public import TetrominoDeposition.Mix.CutWeights
public import TetrominoDeposition.Mix.DiameterTarget
public import TetrominoDeposition.Exchange.OptionsBands
public import TetrominoDeposition.Exchange.OptionsFresh

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Cell (RecordZ AxisZ Copies stored)
open Exchange (fillBox filled filled_law boxCuts freshCountSupply)
open Shells.Selected (PatchCut patchChain patchHorizon patchChain_meas)
open Shells.Variables (Band side span inner radius Trace indices side_law indep_pull together_indep)
open Shell (onClocks Full ageCrop_meas ageRead_meas ageHalf_meas ageHalf)

universe v

section Bands

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- Cropping to a shell turns a cut at b into a cut at b minus the start of the shell. -/
lemma ageCrop_splice (I : Band) (b : Cell.Horizon) (x y : RecordZ) :
    ageCrop X I (Cell.splice b x y) =
      Cell.splice (fun p => b p - X.physical (inner I)) (ageCrop X I x) (ageCrop X I y) := by
  funext p t
  simp only [ageCrop,Cell.splice]
  set a := X.physical (inner I)
  set s := X.physical (span I)
  rcases le_total (b p) a with h | h
  · have h1 : min (a + min t s) (b p) = b p := min_eq_right (h.trans le_self_add)
    have h2 : min a (b p) = b p := min_eq_right h
    simp only [h1,h2,tsub_eq_zero_of_le h,min_zero,zero_min,add_zero]
    ring
  · obtain ⟨c,hc⟩ := le_iff_exists_add.mp h
    have h1 : min (a + min t s) (b p) = a + min (min t c) s := by
      rw [hc,min_add_add_left,min_right_comm]
    have h2 : min a (b p) = a := min_eq_left h
    have h3 : b p - a = c := by rw [hc,add_tsub_cancel_left]
    simp only [h1,h2,h3]
    ring

/-- The cuts seen from the start of a shell. -/
def ageShift (I : Band) (bs : List PatchCut) : List PatchCut :=
  bs.map fun b i => b i - X.physical (inner I)

lemma ageCrop_chain (I : Band) (bs : List PatchCut) (z : RecordZ × RecordZ) :
    Prod.map (ageCrop X I) (ageCrop X I) (patchChain bs z) =
      patchChain (ageShift X I bs) (Prod.map (ageCrop X I) (ageCrop X I) z) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change Prod.map (ageCrop X I) (ageCrop X I)
        (Cell.halfSwap (patchHorizon b) (patchChain bs z)) =
      Cell.halfSwap (patchHorizon fun i => b i - X.physical (inner I))
        (patchChain (ageShift X I bs) (Prod.map (ageCrop X I) (ageCrop X I) z))
    rw [← ih]
    exact Prod.ext (ageCrop_splice X I _ _ _) (ageCrop_splice X I _ _ _)

/-- The cuts of the box on the half of a shell, seen from its start. -/
def ageCuts (lo hi : ℝ) (F : Set ℤ) (I : Band) : List PatchCut :=
  ageShift X I (if I.1 then boxCuts lo hi F else boxCuts (-hi) (-lo) F)

/-- One shell of three fields. -/
def ageThree (I : Band) (w : Copies × AxisZ) : (RecordZ × RecordZ) × RecordZ :=
  (ageRead X I w.1,ageHalf X I w.2)

/-- The shell I of the refilled field is a function of the shell I of the three fields. -/
theorem ageRead_filled (lo hi : ℝ) (F : Set ℤ) (I : Band) (w : Copies × AxisZ) :
    ageRead X I (filled lo hi F w) =
      ((patchChain (ageCuts X lo hi F I) (ageThree X I w).1).1,(ageThree X I w).2) := by
  obtain ⟨i,k⟩ := I
  cases i
  · have h := congrArg Prod.fst (ageCrop_chain X (false,k) (boxCuts (-hi) (-lo) F)
      (w.1.1.2,w.1.2.2))
    exact Prod.ext h rfl
  · have h := congrArg Prod.fst (ageCrop_chain X (true,k) (boxCuts lo hi F)
      (w.1.1.1,w.1.2.1))
    exact Prod.ext h rfl

lemma ageThree_meas (I : Band) : Measurable (ageThree X I) :=
  ((ageRead_meas X I).comp measurable_fst).prodMk ((ageHalf_meas X I).comp measurable_snd)

/-- The shells of three independent fields are independent. -/
theorem ageThree_independent :
    let Q := X.law.map (stored X.N X.B)
    iIndepFun (ageThree X) ((copiesLaw X).prod (Q.prod Q)) := by
  intro Q
  have : IsProbabilityMeasure Q := Cell.stored_prob X.clocks
  have := Shell.copies_prob X
  have hp : MeasurePreserving (Prod.map id Prod.fst : Copies × Copies → Copies × AxisZ)
      ((copiesLaw X).prod (copiesLaw X)) ((copiesLaw X).prod (Q.prod Q)) :=
    (MeasurePreserving.id _).prod measurePreserving_fst
  refine (indep_pull hp (ageThree_meas X)).mp ?_
  exact (together_indep (ageRead_meas X) (Shell.reads_independent X)).comp
    (fun _ t => (t.1,t.2.1)) fun _ => measurable_fst.prodMk (measurable_fst.comp measurable_snd)

/-! ### Three samples: the old clocks, the fresh clocks and the partner -/

/-- The samples behind the old field, the fresh field and the partner of the refilled field. -/
abbrev ThreeSamples (S : Type*) := (S × S) × ((S × S) × (S × S))

abbrev threeLaw : Measure (ThreeSamples S) :=
  (X.law.prod X.law).prod ((X.law.prod X.law).prod (X.law.prod X.law))

/-- A field φ made from two samples, with the law of the film and with regular clocks. The film is
one, and so is the film seen from another origin. -/
structure FilmCopy (φ : S × S → AxisZ) : Prop where
  law : MeasurePreserving φ (X.law.prod X.law)
    ((X.law.map (stored X.N X.B)).prod (X.law.map (stored X.N X.B)))
  trace : ∀ᵐ s ∂X.law.prod X.law, Trace (φ s).1 ∧ Trace (φ s).2

/-- The three fields of the samples. The old field is made by φ, and the fresh one and the partner
by χ, which may be another copy of the film. -/
def threeFilms (φ χ : S × S → AxisZ) (w : ThreeSamples S) : Copies × AxisZ :=
  ((φ w.1,χ w.2.1),χ w.2.2)

/-- The refilled field with its partner. -/
def refilledPair (φ χ : S × S → AxisZ) (lo hi : ℝ) (F : Set ℤ) (w : ThreeSamples S) : Copies :=
  filled lo hi F (threeFilms φ χ w)

lemma film_pair_law : MeasurePreserving (film X) (X.law.prod X.law)
    ((X.law.map (stored X.N X.B)).prod (X.law.map (stored X.N X.B))) := by
  have := Cell.stored_prob X.clocks
  have hs : MeasurePreserving (stored X.N X.B) X.law (X.law.map (stored X.N X.B)) :=
    ⟨Cell.stored_meas X.clocks,rfl⟩
  exact hs.prod hs

lemma film_isCopy : FilmCopy X (film X) := by
  have ht : ∀ᵐ s ∂X.law, Trace (stored X.N X.B s) :=
    (Graphical.regular_ae X.clocks.1).mono fun s hs => Shells.Variables.trace_store hs (X.B s)
  exact ⟨film_pair_law X,
    (Measure.quasiMeasurePreserving_fst.ae ht).and (Measure.quasiMeasurePreserving_snd.ae ht)⟩

variable {X} {φ χ : S × S → AxisZ} (hφ : FilmCopy X φ) (hχ : FilmCopy X χ)
include hφ hχ

lemma threeFilms_law :
    let Q := X.law.map (stored X.N X.B)
    MeasurePreserving (threeFilms φ χ) (threeLaw X) ((copiesLaw X).prod (Q.prod Q)) := by
  intro Q
  have : IsProbabilityMeasure Q := Cell.stored_prob X.clocks
  have h := hφ.law
  have h' := hχ.law
  have ha : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : ThreeSamples S ≃ᵐ _) (threeLaw X)
      (((X.law.prod X.law).prod (X.law.prod X.law)).prod (X.law.prod X.law)) :=
    (measurePreserving_prodAssoc _ _ _).symm _
  exact ((h.prod h').prod h').comp ha

lemma refilled_law (lo hi : ℝ) (F : Set ℤ) :
    MeasurePreserving (refilledPair φ χ lo hi F) (threeLaw X) (copiesLaw X) :=
  (filled_law X.clocks lo hi F).comp (threeFilms_law hφ hχ)

omit hφ hχ in
lemma trace_chain {x y : RecordZ} (hx : Trace x) (hy : Trace y) (bs : List PatchCut) :
    Trace (patchChain bs (x,y)).1 ∧ Trace (patchChain bs (x,y)).2 := by
  induction bs with
  | nil => exact ⟨hx,hy⟩
  | cons b bs ih =>
    exact ⟨Shells.Variables.trace_splice ih.1 ih.2 _,Shells.Variables.trace_splice ih.2 ih.1 _⟩

/-- Both halves of the refilled field and of its partner are those of regular clocks. -/
lemma refilled_full (lo hi : ℝ) (F : Set ℤ) :
    ∀ᵐ w ∂threeLaw X, ∀ i b, Full (side b (side i (refilledPair φ χ lo hi F w))) := by
  have := Cell.stored_prob X.clocks
  have hh := hφ.trace
  have hc := hχ.trace
  have h2 : ∀ᵐ s ∂(X.law.prod X.law).prod (X.law.prod X.law),
      (Trace (χ s.1).1 ∧ Trace (χ s.1).2) ∧ Trace (χ s.2).1 ∧ Trace (χ s.2).2 :=
    (Measure.quasiMeasurePreserving_fst.ae hc).and (Measure.quasiMeasurePreserving_snd.ae hc)
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun b => ?_
  refine (Shell.quiet_ae X ((side_law _ b).comp ((side_law _ i).comp (refilled_law hφ hχ lo hi F)))
    ?_).mono fun w hw => hw.full
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh,
    Measure.quasiMeasurePreserving_snd.ae h2] with w ho hn
  cases i <;> cases b
  · exact hn.2.2
  · exact hn.2.1
  · exact (trace_chain ho.2 hn.1.2 _).1
  · exact (trace_chain ho.1 hn.1.1 _).1

/-! ### The shell variables of the refilled fields -/

omit hφ hχ
variable (X φ χ) (U : Band → ℕ → RecordZ × RecordZ → ℝ) (lo hi : ℕ → ℝ) (F : ℕ → Set ℤ)

/-- The variable of the shell I for the field refilled at the radius 2^j. -/
def refilledRead (I : Band) (j : ℕ) (w : ThreeSamples S) : ℝ :=
  U I 0 (ageRead X I (refilledPair φ χ (lo j) (hi j) (F j) w))

/-- The same variable divided by its weight. -/
def refilledLight (κ : ℝ) (I : Band) (j : ℕ) (w : ThreeSamples S) : ℝ :=
  refilledRead X φ χ U lo hi F I j w / shellWeight κ (span I) j

variable {X φ χ U} {A : ℝ → ℝ} {t₀ D G : ℝ} (hU : ShellReaders X A t₀ D G U)
include hU hφ hχ

lemma refilledRead_meas (I : Band) (j : ℕ) : Measurable (refilledRead X φ χ U lo hi F I j) :=
  (hU.measurable I 0).comp ((ageRead_meas X I).comp (refilled_law hφ hχ _ _ _).measurable)

lemma refilledLight_meas (κ : ℝ) (I : Band) (j : ℕ) :
    Measurable (refilledLight X φ χ U lo hi F κ I j) :=
  (refilledRead_meas hφ hχ lo hi F hU I j).div_const _

/-- Independent over the shells, all radii together. -/
theorem refilledLight_indep (κ : ℝ) :
    iIndepFun (fun I w j => refilledLight X φ χ U lo hi F κ I j w) (threeLaw X) := by
  have := Cell.stored_prob X.clocks
  have := Shell.copies_prob X
  let g : Band → (RecordZ × RecordZ) × RecordZ → ℕ → ℝ := fun I t j =>
    U I 0 ((patchChain (ageCuts X (lo j) (hi j) (F j) I) t.1).1,t.2) / shellWeight κ (span I) j
  have hg (I) : Measurable (g I) := Measurable.of_eval fun j =>
    ((hU.measurable I 0).comp ((measurable_fst.comp ((patchChain_meas _).comp
      measurable_fst)).prodMk measurable_snd)).div_const _
  have e : (fun I w j => refilledLight X φ χ U lo hi F κ I j w) =
      fun I => (g I ∘ ageThree X I) ∘ threeFilms φ χ := by
    funext I w j
    exact congrArg (fun q => U I 0 q / shellWeight κ (span I) j) (ageRead_filled X _ _ _ I _)
  rw [e]
  exact (indep_pull (threeFilms_law hφ hχ) fun I => (hg I).comp (ageThree_meas X I)).mpr
    ((ageThree_independent X).comp g hg)

/-- At one radius the refilled field has the tail of the shell variables. -/
theorem refilledRead_tail (I : Band) (j : ℕ) (y : ℝ) (hy : 1 ≤ y) :
    (threeLaw X).real {w | y < refilledRead X φ χ U lo hi F I j w} ≤ G * Real.exp (-y) := by
  have := Shell.copies_prob X
  have hm : MeasurableSet {z | y < U I 0 (ageRead X I z)} :=
    measurableSet_lt measurable_const ((hU.measurable I 0).comp (ageRead_meas X I))
  refine (((refilled_law hφ hχ (lo j) (hi j) (F j)).measureReal_preimage
    hm.nullMeasurableSet).le.trans ?_).trans (hU.tail I y hy)
  exact measureReal_mono fun z hz => ⟨0,hz⟩

end Bands

lemma allowance_split {κ Z s : ℝ} (hs : 0 < s) (j : ℕ) :
    shellAllowance (κ/2) Z (radius j) s * shellWeight (κ/2) s j =
      shellAllowance κ Z (radius j) s := by
  have hr := Shells.Variables.radius_pos j
  have : 0 < max (s / radius j) (radius j / s) := lt_max_of_lt_left (div_pos hs hr)
  unfold shellAllowance shellWeight
  rw [mul_assoc,← Real.rpow_add this,add_halves]

open scoped Classical in
/-- **Few radii are likely to be bad.** The constant Z₀ and the first size serve all fractions, all
boxes and all variables with the tail G exp(-y). -/
theorem refilled_count (hc : UniformShellCount.{v}) {G κ ξ e p η J : ℝ} (hG : 1 ≤ G) (hκ : 0 < κ)
    (hξ : 0 < ξ) (hξe : ξ < e) (hp : 0 < p) (hp1 : p ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) (hJ : 0 < J) :
    ∃ Z₀ n₀ : ℝ, 1 ≤ Z₀ ∧ 2 ≤ n₀ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S)
      (A : ℝ → ℝ) (t₀ D : ℝ) (U : Band → ℕ → RecordZ × RecordZ → ℝ), ShellReaders X A t₀ D G U →
        ∀ φ χ : S × S → AxisZ, FilmCopy X φ → FilmCopy X χ →
        ∀ Z n : ℝ, Z₀ ≤ Z → n₀ ≤ n → ∀ (lo hi : ℕ → ℝ) (F : ℕ → Set ℤ),
          let R := indices ξ e n
          (X.law.prod X.law).real {ω | η * (R.card : ℝ) < ((R.filter fun j =>
            p < ((X.law.prod X.law).prod (X.law.prod X.law)).real {ω' | ∃ I,
              shellAllowance κ Z (radius j) (span I) <
                refilledRead X φ χ U lo hi F I j (ω,ω')}).card : ℝ)} ≤ 2/(p*η) * n ^ (-J) := by
  obtain ⟨H,hH,ht⟩ := weighted_tail.{v} (half_pos hκ)
  have hη' : p*η/2 < 1 := by nlinarith
  obtain ⟨Z₀,n₀,hZ,hn,hcount⟩ := (hc (G*H) (κ/2) (one_le_mul_of_one_le_of_one_le hG hH)
    (half_pos hκ)).1 ξ e (p*η/2) J hξ hξe (by positivity) hη' hJ
  refine ⟨Z₀,n₀,hZ,hn,fun S _ X A t₀ D U hU φ χ hφ hχ Z n hZZ hnn lo hi F => ?_⟩
  intro R
  have hw (I : Band) (j : ℕ) : 0 < shellWeight (κ/2) (span I) j :=
    zero_lt_one.trans_le (one_le_shellWeight (half_pos hκ).le (Shell.span_pos I) j)
  let E : ℕ → Set (ThreeSamples S) := fun j =>
    {w | ∃ I, shellAllowance κ Z (radius j) (span I) < refilledRead X φ χ U lo hi F I j w}
  have hE (j) : MeasurableSet (E j) := by
    simp only [E,ofPred_exists]
    exact MeasurableSet.iUnion fun I =>
      measurableSet_lt measurable_const (refilledRead_meas hφ hχ lo hi F hU I j)
  have hf := freshCountSupply (S × S) ((S × S) × (S × S)) (X.law.prod X.law)
    ((X.law.prod X.law).prod (X.law.prod X.law)) R E hE p η hp hη
  refine hf.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (measureReal_mono ?_).trans (hcount (ThreeSamples S) (threeLaw X)
    (fun I j => refilledLight X φ χ U lo hi F (κ/2) I j) (refilledLight_meas hφ hχ lo hi F hU _)
    (refilledLight_indep hφ hχ lo hi F hU _) (fun I y hy => ht (threeLaw X) _ G (span I)
      (zero_le_one.trans hG) (Shell.span_pos I) (refilledRead_tail hφ hχ lo hi F hU I) y hy)
    Z n hZZ hnn)
  rintro w hw' ⟨J₀,-,hcard,hgood⟩
  refine (not_le.mpr hw') (le_trans (Nat.cast_le.mpr (Finset.card_le_card fun j hj => ?_)) hcard)
  obtain ⟨hj,I,hI⟩ := Finset.mem_filter.mp hj
  by_contra hn'
  have := (div_le_iff₀ (hw I j)).mp (hgood j hj hn' I)
  rw [allowance_split (Shell.span_pos I)] at this
  exact absurd hI (not_lt.mpr this)

/-- For almost every sample ω, at every radius: if the refilled fields are bad with probability
above p, then some shell variable is above its allowance with probability above p. -/
lemma refilled_transfer {S : Type v} [MeasurableSpace S] (X : Diagram S) {A : ℝ → ℝ}
    {t₀ qs lam ε C G H D : ℝ} {k : ℕ} {U : Band → ℕ → RecordZ × RecordZ → ℝ}
    (hA : ∀ s, t₀ ≤ s → 0 ≤ A s) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hU : ShellReaders (onClocks X) A t₀ D H U)
    (hs : ∀ᵐ w ∂((onClocks X).law.prod (onClocks X).law).prod
      ((onClocks X).law.prod (onClocks X).law), ShellsHold (onClocks X) A t₀ qs lam ε C G D k U
        (Shells.Variables.sampled (stored (onClocks X).N (onClocks X).B) w))
    {φ χ : S × S → AxisZ} (hφ : FilmCopy X φ) (hχ : FilmCopy X χ)
    (lo hi : ℕ → ℝ) (F : ℕ → Set ℤ) (κ Z p : ℝ) :
    ∀ᵐ ω ∂X.law.prod X.law, ∀ j,
      p < (X.law.prod X.law).real {ω' | ¬ GoodField X A t₀ qs lam ε C G k κ Z (radius j)
        (fillBox (lo j) (hi j) (F j) (φ ω) (χ ω'))} →
      p < ((X.law.prod X.law).prod (X.law.prod X.law)).real {ω' | ∃ I,
        shellAllowance κ Z (radius j) (span I) < refilledRead X φ χ U lo hi F I j (ω,ω')} := by
  have hall : ∀ᵐ w ∂threeLaw X, ∀ j, (∀ I, refilledRead X φ χ U lo hi F I j w ≤
      shellAllowance κ Z (radius j) (span I)) → GoodField X A t₀ qs lam ε C G k κ Z (radius j)
        (refilledPair φ χ (lo j) (hi j) (F j) w).1 := ae_all_iff.mpr fun j => by
    filter_upwards [good_of_reads X hA hC hG hU hs (refilled_law hφ hχ (lo j) (hi j) (F j))
      (refilled_full hφ hχ (lo j) (hi j) (F j))] with w hw using hw κ Z (radius j)
  filter_upwards [Measure.ae_ae_of_ae_prod hall] with ω hω j hj
  refine hj.trans_le ?_
  set T := X.law.prod X.law
  set B := {ω' | ¬ GoodField X A t₀ qs lam ε C G k κ Z (radius j)
    (fillBox (lo j) (hi j) (F j) (φ ω) (χ ω'))}
  have e : T.real B = (T.prod T).real (B ×ˢ univ) := by
    rw [measureReal_def,measureReal_def,Measure.prod_prod,measure_univ,mul_one]
  rw [e]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hω] with ω' h' hb
  by_contra hno
  refine hb.1 (h' j fun I => ?_)
  by_contra hI
  exact hno ⟨I,not_le.mp hI⟩

open scoped Classical in
/-- **The refilled fields are good.** For all samples ω outside an event of probability at most
2 n^(-J) / (p η), at most a fraction η of the radii 2^j in [n^ξ, n^e] has the following defect: with
probability above p over the fresh clocks ω', the field φ ω refilled in the box of j from χ ω' is
not good at the radius 2^j. Here φ and χ are films seen from any origins. Both
probabilities are for samples of the clocks. -/
theorem refilled_good (hs : UniformShell.{v}) (hc : UniformShellCount.{v}) :
    ∃ t₀ G : ℝ, 1 ≤ t₀ ∧ 1 ≤ G ∧ ∀ ε : ℝ, 0 < ε → ε < 1/4 → ∃ (k : ℕ) (r₀ : ℝ), 1 ≤ k ∧ t₀ ≤ r₀ ∧
      ∀ rs : ℝ, r₀ ≤ rs → ∃ C : ℝ, 1 ≤ C ∧ ∀ κ ξ e p η J : ℝ, 0 < κ → 0 < ξ → ξ < e → 0 < p →
        p ≤ 1 → 0 < η → η ≤ 1 → 0 < J → ∃ Z₀ n₀ : ℝ, 1 ≤ Z₀ ∧ 2 ≤ n₀ ∧
          ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), (∃ A, ScaleFrom X t₀ A) ∧
            ∀ A : ℝ → ℝ, ScaleFrom X t₀ A →
            let qs := A rs ^ 2 / rs
            (∃ lam, Supports X qs lam) ∧ ∀ lam : ℝ, Supports X qs lam →
              ∀ φ χ : S × S → AxisZ, FilmCopy X φ → FilmCopy X χ → ∀ Z n : ℝ, Z₀ ≤ Z → n₀ ≤ n →
                ∀ (lo hi : ℕ → ℝ) (F : ℕ → Set ℤ),
                let R := indices ξ e n
                (X.law.prod X.law).real {ω | η * (R.card : ℝ) < ((R.filter fun j =>
                  p < (X.law.prod X.law).real {ω' | ¬ GoodField X A t₀ qs lam ε C G k κ Z (radius j)
                    (fillBox (lo j) (hi j) (F j) (φ ω) (χ ω'))}).card : ℝ)} ≤
                  2/(p*η) * n ^ (-J) := by
  obtain ⟨t₀,G,h1,h2,h⟩ := hs
  refine ⟨t₀,G,h1,h2,fun ε h3 h4 => ?_⟩
  obtain ⟨k,r₀,h5,h6,h⟩ := h ε h3 h4
  refine ⟨k,r₀,h5,h6,fun rs h7 => ?_⟩
  obtain ⟨C,H,h8,h9,h⟩ := h rs h7
  refine ⟨C,h8,fun κ ξ e p η J hκ hξ hξe hp hp1 hη hη1 hJ => ?_⟩
  obtain ⟨Z₀,n₀,hZ,hn,hcount⟩ := refilled_count hc h9 hκ hξ hξe hp hp1 hη hη1 hJ
  refine ⟨Z₀,n₀,hZ,hn,fun S _ X => ⟨(h S X).1,fun A hA => ?_⟩⟩
  intro qs
  refine ⟨((h S X).2 A hA).1,fun lam hlam φ χ hφ hχ Z n hZZ hnn lo hi F => ?_⟩
  intro R
  obtain ⟨U,hU,hsh⟩ := ((h _ (onClocks X)).2 A (onClocks_scale X hA)).2 lam
    (onClocks_supports X hlam) 1 le_rfl
  have hU' := onClocks_readers X hU
  refine le_trans ?_ (hcount S X A t₀ 1 U hU' φ χ hφ hχ Z n hZZ hnn lo hi F)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [refilled_transfer X (fun s hs => zero_le_one.trans (hA s hs).1)
    (zero_le_one.trans h8) (zero_le_one.trans h2) hU hsh hφ hχ lo hi F κ Z p] with ω hω hbad
  refine lt_of_lt_of_le hbad (Nat.cast_le.mpr (Finset.card_le_card fun j hj => ?_))
  obtain ⟨hj,hjp⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hj,hω j hjp⟩

/-- Nothing is drawn anew in an empty box. -/
lemma fillBox_empty (lo hi : ℝ) (Y Y' : AxisZ) : fillBox lo hi ∅ Y Y' = Y := by
  refine Prod.ext ?_ ?_ <;> funext p t <;>
    simp [fillBox,Exchange.swapBox,Ordered.rearrange,boxCuts,patchChain,patchHorizon,Cell.halfSwap,
      Cell.splice]

end TetrominoDeposition.Mix
