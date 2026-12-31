/- Le Chen. J1–J3. The true departure stream and the depth test on all clocks. -/
module

public import TetrominoDeposition.Sh.AnchorExchangeTarget
public import TetrominoDeposition.Sh.VacancyWindowsClosure
public import TetrominoDeposition.Exchange.Radii.Catch
public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

lemma regular_counts (x : Clock) : regular (counts x) := by
  rcases x with ⟨X,n,m,b,c,hn,hm,rfl⟩
  have eq : counts ⟨(Cell.storeField (Cell.fieldOf n b), Cell.storeField (Cell.fieldOf m c)),
      ⟨n,m,b,c,hn,hm,rfl⟩⟩ = Cell.stream true m c := by
    funext i s
    simp [counts, Cell.storeField, Cell.fieldOf]
  rw [eq]
  exact ((Cell.decomposition m hm c).2 true).1

lemma true_launch (x : Clock) (i : ℤ) {s : ℝ} (hs : s ≤ 0) :
    Launch x.1 s (i,true) ↔ ring (counts x) i (-s).toNNReal := by
  simp only [Launch,ite_eq_right (not_lt.mpr hs),abs_of_nonpos hs]
  rfl

lemma good_test {M : Space} (hM : M.Law) : MeasurableSet {x | good (counts x)} := by
  let J := Finset.Icc (0 : ℤ) 3
  let F := Finset.Icc (-1 : ℤ) 4
  have eq : {x | good (counts x)} =
      {x | ∀ i : ℤ, ∀ t : ℕ, ∃ k : ℕ, ¬ series (counts x) 0 J F (k+1) i (Ioc 0 t)} := by
    ext x
    constructor
    · intro hx i t
      simpa only [chain_series] using hx.2 0 t bot_le i
    intro h
    refine ⟨regular_counts x, fun s t _ i => ?_⟩
    obtain ⟨m,hm⟩ := exists_nat_ge t
    obtain ⟨k,hk⟩ := h i m
    refine ⟨k, fun he => hk (series_widen (chain_series .. |>.mp he) bot_le ?_)⟩
    exact fun u hu => ⟨lt_of_le_of_lt bot_le hu.1, hu.2.trans hm⟩
  rw [eq]
  refine test_forall fun i => test_forall fun t => test_exists fun k => ?_
  change MeasurableSet ({x | series (counts x) 0 J F (k+1) i (Ioc 0 t)}ᶜ)
  apply MeasurableSet.compl
  have eq' : {x | series (counts x) 0 J F (k+1) i (Ioc 0 t)} =
      {x | ∃ l : ℕ, ∀ m : ℕ, l ≤ m → x ∈ ordered counts 0 (mesh 0 t m) J F (k+1) i m} := by
    ext x
    exact (series_iff_grids (N := counts) (ω := x) (regular_counts x) bot_le).trans
      eventually_atTop
  rw [eq']
  exact test_exists fun l => test_forall fun m => test_imp (test_const (l ≤ m))
    (measurable_ordered hM.2.1 0 _ J F (k+1) i m)

variable {E : Type*} [MeasurableSpace E]

/-- Countably many possible scores, including records of unbounded depth. -/
structure Scores (S : E → Set ℝ) : Prop where
  read : ∃ (I : Type) (_ : Countable I) (P : E → I → Prop) (r : I → ℝ),
    (∀ i, MeasurableSet {x | P x i}) ∧ ∀ x a, a ∈ S x ↔ ∃ i, P x i ∧ r i = a

namespace Scores

variable {S : E → Set ℝ} (h : Scores S)
include h

lemma present : MeasurableSet {x | (S x).Nonempty} := by
  obtain ⟨I,_,P,r,hm,he⟩ := h.read
  have eq : {x | (S x).Nonempty} = {x | ∃ i, P x i} := by
    ext x
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨i,hi,_⟩ := (he x a).mp ha
      exact ⟨i,hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨r i,(he x _).mpr ⟨i,hi,rfl⟩⟩
  rw [eq]
  exact test_exists hm

lemma upper (a : ℝ) : MeasurableSet {x | a ∈ upperBounds (S x)} := by
  obtain ⟨I,_,P,r,hm,he⟩ := h.read
  have eq : {x | a ∈ upperBounds (S x)} = {x | ∀ i, P x i → r i ≤ a} := by
    ext x
    constructor
    · exact fun hx i hi => hx ((he x _).mpr ⟨i,hi,rfl⟩)
    · intro hx v hv
      obtain ⟨i,hi,rfl⟩ := (he x _).mp hv
      exact hx i hi
  rw [eq]
  exact test_forall fun i => test_imp (hm i) (test_const _)

lemma price : Measurable fun x => sSup (S x) := by
  have hb : MeasurableSet {x | BddAbove (S x)} := by
    have eq : {x | BddAbove (S x)} = {x | ∃ k : ℕ, (k : ℝ) ∈ upperBounds (S x)} := by
      ext x
      constructor
      · rintro ⟨a,ha⟩
        obtain ⟨k,hk⟩ := exists_nat_ge a
        exact ⟨k,fun _ hv => (ha hv).trans hk⟩
      · rintro ⟨k,hk⟩
        exact ⟨k,hk⟩
    rw [eq]
    exact test_exists fun k => h.upper k
  apply measurable_of_Iic
  intro a
  let F := {x | (S x).Nonempty ∧ BddAbove (S x)}
  have hf : MeasurableSet F := h.present.inter hb
  have eq : (fun x => sSup (S x)) ⁻¹' Iic a =
      (F ∩ {x | a ∈ upperBounds (S x)}) ∪ (Fᶜ ∩ {x | 0 ≤ a}) := by
    ext x
    change sSup (S x) ≤ a ↔ (_ ∧ _) ∨ (_ ∧ _)
    by_cases h1 : (S x).Nonempty
    · by_cases h2 : BddAbove (S x)
      · simp only [F,mem_ofPred_eq,mem_compl_iff,h1,h2,true_and,not_true_eq_false,
          false_and,or_false]
        exact ⟨fun hl _ hv => (le_csSup h2 hv).trans hl, fun hr => csSup_le h1 fun _ hv => hr hv⟩
      · simp [F,h2]
    · simp [F,Set.not_nonempty_iff_eq_empty.mp h1]
  rw [eq]
  exact (hf.inter (h.upper a)).union (hf.compl.inter (test_const _))

end Scores

end TetrominoDeposition.Sh.Swap
