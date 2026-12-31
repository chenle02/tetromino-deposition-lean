/-
Le Chen. Outputs of a kernel as maxima over rational sites. For a continuous kernel and input
they are the outputs of the target file, and they are measurable functions of the kernel and
the input without any condition. A current computed in a window depends only on the input
increments there. Pairs (copy, block) are independent when the copies are and the blocks are.
Book, Chapter 18 (restriction and independent copies).
-/
module

public import TetrominoDeposition.Goe.JumpTarget
public import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function

namespace TetrominoDeposition.Goe.Jump

/-! ### Rational sites -/

/-- The supremum of a set and of a dense part of it agree, bounded or not. -/
lemma sSup_dense {A C : Set ℝ} (h₁ : A ⊆ C) (h₂ : C ⊆ closure A) : sSup C = sSup A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp only [closure_empty, subset_empty_iff] at h₂
    rw [h₂]
  by_cases b : BddAbove A
  · refine le_antisymm (csSup_le (hA.mono h₁) fun x hx => ?_)
      (csSup_le_csSup (b.closure.mono h₂) hA h₁)
    exact (isClosed_Iic (a := sSup A)).closure_subset_iff.2 (fun y hy => le_csSup b hy) (h₂ hx)
  · rw [Real.sSup_of_not_bddAbove b, Real.sSup_of_not_bddAbove fun h => b (h.mono h₁)]

/-- The output computed on the rational sites of the window W. -/
def ratOutput (k : ℝ → ℝ → ℝ) (W : Set ℝ) (H : ℝ → ℝ) (y : ℝ) : ℝ :=
  ⨆ x : {q : ℚ // (q : ℝ) ∈ W}, H x.1 + k x.1 y

/-- Windows in which the rational sites are dense. -/
def Fine (W : Set ℝ) : Prop := W ⊆ closure {x | x ∈ W ∧ ∃ q : ℚ, (q : ℝ) = x}

lemma fine_univ : Fine univ := by
  intro x _
  have := Rat.isDenseEmbedding_coe_real.dense x
  refine closure_mono ?_ this
  rintro _ ⟨q, rfl⟩
  exact ⟨mem_univ _, q, rfl⟩

lemma fine_Icc {a b : ℝ} (h : a < b) : Fine (Icc a b) := by
  have h1 : Icc a b = closure (Ioo a b) := (closure_Ioo h.ne).symm
  have h2 : Ioo a b ⊆ closure {x | x ∈ Icc a b ∧ ∃ q : ℚ, (q : ℝ) = x} := by
    intro x hx
    have d := (Rat.isDenseEmbedding_coe_real.dense).open_subset_closure_inter
      (isOpen_Ioo (a := a) (b := b)) hx
    refine closure_mono ?_ d
    rintro y ⟨hy, q, rfl⟩
    exact ⟨Ioo_subset_Icc_self hy, q, rfl⟩
  intro x hx
  rw [h1] at hx
  exact closure_minimal h2 isClosed_closure hx

/-- For continuous data the rational sites give the output. -/
theorem window_eq_rat {k : ℝ → ℝ → ℝ} {W : Set ℝ} {H : ℝ → ℝ} (hW : Fine W)
    (hk : Continuous (uncurry k)) (hH : Continuous H) (y : ℝ) :
    windowOutput k W H y = ratOutput k W H y := by
  have c : Continuous fun x => H x + k x y := by
    have : Continuous fun x => k x y := hk.comp (by fun_prop : Continuous fun x => (x, y))
    exact hH.add this
  refine sSup_dense ?_ ?_
  · rintro _ ⟨q, rfl⟩
    exact ⟨⟨q.1, q.2⟩, rfl⟩
  · rintro _ ⟨x, rfl⟩
    have := image_closure_subset_closure_image c (mem_image_of_mem _ (hW x.2))
    refine closure_mono ?_ this
    rintro _ ⟨z, ⟨hz, q, rfl⟩, rfl⟩
    exact ⟨⟨q, hz⟩, rfl⟩

lemma full_eq_window (k : ℝ → ℝ → ℝ) (H : ℝ → ℝ) (y : ℝ) :
    fullOutput k H y = windowOutput k univ H y := by
  refine congrArg sSup ?_
  ext z
  simp

theorem full_eq_rat {k : ℝ → ℝ → ℝ} {H : ℝ → ℝ} (hk : Continuous (uncurry k)) (hH : Continuous H)
    (y : ℝ) : fullOutput k H y = ratOutput k univ H y := by
  rw [full_eq_window, window_eq_rat fine_univ hk hH]

/-- The rational output is measurable in the kernel, the input and the parameters. -/
lemma rat_measurable {α : Type*} [MeasurableSpace α] {k : α → ℝ → ℝ → ℝ} {H : α → ℝ → ℝ}
    (hk : Measurable k) (hH : Measurable H) (W : Set ℝ) (y : ℝ) :
    Measurable fun p => ratOutput (k p) W (H p) y := by
  refine Measurable.iSup fun x => ?_
  have h1 : Measurable fun p => H p x.1 := (measurable_pi_apply _).comp hH
  have h2 : Measurable fun p => k p x.1 y :=
    (measurable_pi_apply y).comp ((measurable_pi_apply (x.1 : ℝ)).comp hk)
  exact h1.add h2

lemma rat_measurable_pi {α ι : Type*} [MeasurableSpace α] {k : α → ℝ → ℝ → ℝ} {H : α → ℝ → ℝ}
    (hk : Measurable k) (hH : Measurable H) (W : Set ℝ) (s : ι → ℝ) :
    Measurable fun p i => ratOutput (k p) W (H p) (s i) :=
  measurable_pi_iff.2 fun i => rat_measurable hk hH W (s i)

/-! ### Input windows -/

/-- On a compact window with continuous data the maxima are finite. -/
lemma window_bdd {k : ℝ → ℝ → ℝ} {H : ℝ → ℝ} (hk : Continuous (uncurry k)) (hH : Continuous H)
    (a b y : ℝ) : BddAbove (range fun x : {q : ℚ // (q : ℝ) ∈ Icc a b} => H x.1 + k x.1 y) := by
  have c : Continuous fun x => H x + k x y := by
    have : Continuous fun x => k x y := hk.comp (by fun_prop : Continuous fun x => (x, y))
    exact hH.add this
  refine ((isCompact_Icc (a := a) (b := b)).image c).bddAbove.mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x.1, x.2, rfl⟩

/-- Inputs that differ by a constant on the window give outputs that differ by it. -/
theorem rat_add {k : ℝ → ℝ → ℝ} {W : Set ℝ} {H H' : ℝ → ℝ} {c y : ℝ}
    (hne : Nonempty {q : ℚ // (q : ℝ) ∈ W})
    (hb : BddAbove (range fun x : {q : ℚ // (q : ℝ) ∈ W} => H x.1 + k x.1 y))
    (h : ∀ x ∈ W, H' x = H x + c) : ratOutput k W H' y = ratOutput k W H y + c := by
  have e : ratOutput k W H' y =
      ⨆ x : {q : ℚ // (q : ℝ) ∈ W}, (H x.1 + k x.1 y) + c :=
    iSup_congr fun x => by rw [h _ x.2]; ring
  rw [e, ratOutput]
  exact ((OrderIso.addRight c).map_ciSup hb).symm

lemma rat_nonempty {a b : ℝ} (h : a < b) : Nonempty {q : ℚ // (q : ℝ) ∈ Icc a b} := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
  exact ⟨⟨q, h1.le, h2.le⟩⟩

/-- The current at y computed on the rational sites of W. -/
def current (k : ℝ → ℝ → ℝ) (W : Set ℝ) (H : ℝ → ℝ) (y : ℝ) : ℝ := ratOutput k W H y - H y

/-- A window current depends on the input increments in the window alone. -/
theorem current_congr {k : ℝ → ℝ → ℝ} {H H' : ℝ → ℝ} {a b c y : ℝ} (hab : a < b)
    (hk : Continuous (uncurry k)) (hH : Continuous H) (hy : y ∈ Icc a b)
    (h : ∀ x ∈ Icc a b, H' x = H x + c) :
    current k (Icc a b) H' y = current k (Icc a b) H y := by
  rw [current, current, rat_add (rat_nonempty hab) (window_bdd hk hH a b y) h, h y hy]
  ring

lemma current_measurable {α : Type*} [MeasurableSpace α] {k : α → ℝ → ℝ → ℝ} {H : α → ℝ → ℝ}
    (hk : Measurable k) (hH : Measurable H) (W : Set ℝ) (y : ℝ) :
    Measurable fun p => current (k p) W (H p) y :=
  (rat_measurable hk hH W y).sub ((measurable_pi_apply y).comp hH)

/-! ### Independent pairs -/

/-- Copies on one space and blocks on another give independent pairs on the product. -/
theorem pairs_independent {T S ι : Type} [MeasurableSpace T] [MeasurableSpace S] [Fintype ι]
    {U : Measure T} {Q : Measure S} [IsProbabilityMeasure U] [IsProbabilityMeasure Q]
    {κ β : ι → Type} [∀ i, MeasurableSpace (κ i)] [∀ i, MeasurableSpace (β i)]
    {f : ∀ i, T → κ i} {g : ∀ i, S → β i} (mf : ∀ i, Measurable (f i))
    (mg : ∀ i, Measurable (g i)) (hf : iIndepFun f U) (hg : iIndepFun g Q) :
    iIndepFun (fun i (p : T × S) => (f i p.1, g i p.2)) (U.prod Q) := by
  classical
  rw [iIndepFun_iff_iIndep]
  let R : ∀ i, Set (Set (κ i × β i)) := fun i => image2 (· ×ˢ ·) {s | MeasurableSet s}
    {t | MeasurableSet t}
  have m (i : ι) : Measurable fun p : T × S => (f i p.1, g i p.2) :=
    ((mf i).comp measurable_fst).prodMk ((mg i).comp measurable_snd)
  refine iIndepSets.iIndep (fun i => (m i).comap_le)
    (fun i => {A | ∃ r ∈ R i, (fun p : T × S => (f i p.1, g i p.2)) ⁻¹' r = A}) (fun i => ?_)
    (fun i => ?_) ?_
  · exact isPiSystem_prod.comap _
  · rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]
    rfl
  · rw [iIndepSets_iff]
    intro s A hA
    choose! r hr hrA using hA
    choose! u hu v hv huv using hr
    have e (i : ι) (hi : i ∈ s) : A i = (f i ⁻¹' u i) ×ˢ (g i ⁻¹' v i) := by
      rw [← hrA i hi, ← huv i hi]
      rfl
    have eI : (⋂ i ∈ s, A i) = (⋂ i ∈ s, f i ⁻¹' u i) ×ˢ (⋂ i ∈ s, g i ⁻¹' v i) := by
      ext p
      simp only [mem_iInter, mem_prod]
      refine ⟨fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩, fun h i hi => ?_⟩
      · have := h i hi
        rw [e i hi] at this
        exact this.1
      · have := h i hi
        rw [e i hi] at this
        exact this.2
      · rw [e i hi]
        exact ⟨h.1 i hi, h.2 i hi⟩
    rw [eI, Measure.prod_prod, hf.measure_inter_preimage_eq_mul s hu,
      hg.measure_inter_preimage_eq_mul s hv, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => by rw [e i hi, Measure.prod_prod]

end TetrominoDeposition.Goe.Jump
