/-
Le Chen. Square IV.2. A measurable threshold at each shell for a single assignment. Book,
Chapter 20. The first passing index and exponential comparison specialize
Shells.Variables.{Windows,FirstPass, WindowTail,Threshold}.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Payment

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.Square

open Cell (AxisZ RecordZ Copies)

structure Supplied (Q : Measure RecordZ) (S : Scales) (v : ℝ) (F : Shape) (ε C : ℝ)
    (m : ℕ) (E : Tests) : Prop where
  one : 1 ≤ C
  degree : 1 ≤ m
  meas : ∀ I n k, MeasurableSet (E I n k)
  tail : ∀ I n k,
    Q.real {x | crop I x ∉ E I n k} ≤ C * Real.exp (-precision n k)
  paths : ∀ I n k X, RegularAxis X → Clear I X → readHalf I X ∈ E I n k →
    Slab S v F ε C m I (precision n k) X

lemma supply {Q S v F ε} (h : OneSlab Q S v F ε) :
    ∃ C m E, Supplied Q S v F ε C m E := by
  obtain ⟨C,m,hC,hm,h⟩ := h
  choose E h1 h2 h3 using fun I n k => h I (precision n k) (precision_ge n k)
  exact ⟨C,m,E,hC,hm,h1,h2,h3⟩

variable {Q : Measure RecordZ} {S : Scales} {v : ℝ} {F : Shape}
  {ε C : ℝ} {m : ℕ} {E : Tests}

/-- The first copy is the actual (possibly filled) axis. Every
spatial window can take that axis itself as its representative. -/
def accepts (E : Tests) (I : Band) (n : ℕ) : Set (RecordZ × RecordZ) :=
  {x | ∀ k, x.1 ∈ E I n k}

def index (E : Tests) (I : Band) (x : RecordZ × RecordZ) :=
  least fun n => x ∈ accepts E I n

def reader (E : Tests) : Readers := fun _ I _ x => (index E I x : ℝ) + 1

def passes (E : Tests) : Set Copies :=
  {z | ∀ I, ∃ n, readBand I z ∈ accepts E I n}

lemma accepts_meas (he : Supplied Q S v F ε C m E) (I : Band) (n : ℕ) :
    MeasurableSet (accepts E I n) := by
  unfold accepts
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => measurable_fst (he.meas I n k)

lemma passes_meas (he : Supplied Q S v F ε C m E) : MeasurableSet (passes E) := by
  unfold passes
  simp only [Set.ofPred_forall,Set.ofPred_exists]
  exact MeasurableSet.iInter fun I => MeasurableSet.iUnion fun n =>
    band_meas I (accepts_meas he I n)

lemma reader_meas (he : Supplied Q S v F ε C m E) (D : ℝ) (I : Band) (j : ℕ) :
    Measurable (reader E D I j) := by
  have hm : Measurable (index E I) := least_meas (p := fun x n =>
    x ∈ accepts E I n) (accepts_meas he I)
  exact (measurable_of_countable (fun n : ℕ => (n:ℝ) + 1)).comp hm

lemma windows_of_passes (he : Supplied Q S v F ε C m E) {z : Copies}
    (hr : RegularAxis z.1) (hc : ∀ I, Clear I z.1) (hz : z ∈ passes E)
    {ρ Z : ℝ} {j : ℕ} (hg : z ∈ good (reader E) ρ Z 1 j) (I : Band) :
    Windows S v F ε C m I (allowance ρ Z I j) z.1 := by
  let n := index E I (readBand I z)
  have hn : readBand I z ∈ accepts E I n :=
    least_spec (p := fun k => readBand I z ∈ accepts E I k) (hz I)
  exact ⟨hr,hc I,n,hg I,fun k =>
    ⟨z.1,hr,hc I,fun _ _ => rfl,he.paths I n k _ hr (hc I) (hn k)⟩⟩

variable [IsProbabilityMeasure Q]

lemma band_tail (he : Supplied Q S v F ε C m E) (I : Band) (n : ℕ) :
    (pairLaw Q).real {z | readBand I z ∉ accepts E I n} ≤
      2 * (C * Real.exp (-((n:ℝ)+1))) := by
  have hC := zero_le_one.trans he.one
  let T := fun k => {z : Copies | readHalf I z.1 ∉ E I n k}
  have hs : {z | readBand I z ∉ accepts E I n} ⊆ ⋃ k, T k := by
    intro z hz
    by_contra hn
    exact hz fun k => Classical.byContradiction fun hk => hn (mem_iUnion.mpr ⟨k,hk⟩)
  refine (measureReal_mono hs).trans (geometric_union (by positivity) ?_)
  intro k
  have hp : MeasurePreserving (fun z : Copies => side I.1 z.1) (pairLaw Q) Q :=
    (side_law Q I.1).comp measurePreserving_fst
  have hq := hp.measureReal_preimage ((crop_meas I (he.meas I n k)).compl.nullMeasurableSet)
  refine le_trans (b := C * Real.exp (-precision n k)) ?_ ?_
  · exact le_trans (le_of_eq hq) (he.tail I n k)
  · rw [← price_signatures]
    have hk : 1 ≤ (Fintype.card (Signature k × Bool) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Signature k × Bool)
    exact le_mul_of_one_le_left (by positivity) hk

lemma reader_exponential (he : Supplied Q S v F ε C m E) :
    Exponential (pairLaw Q) (reader E) := by
  have hC : 0 < C := zero_lt_one.trans_le he.one
  refine ⟨2*C * Real.exp 1,1,by positivity,one_pos,?_⟩
  intro D _ I y hy
  let n := ⌊y⌋₊ - 1
  have hn : (n:ℝ)+1 = ⌊y⌋₊ := by
    rw [show n = ⌊y⌋₊ - 1 from rfl, Nat.cast_sub (Nat.floor_pos.mpr hy)]
    simp
  have hs : {z | ∃ j, y < value (reader E) D I j z} ⊆
      {z | readBand I z ∉ accepts E I n} := by
    rintro z ⟨j,hj⟩ hz
    have hl : index E I (readBand I z) ≤ n :=
      least_le (p := fun k => readBand I z ∈ accepts E I k) hz
    apply hj.not_ge
    exact (add_le_add_left (Nat.cast_le (α := ℝ) |>.mpr hl) 1).trans
      (hn.le.trans (Nat.floor_le (by linarith)))
  apply ((measureReal_mono hs).trans (band_tail he I n)).trans
  rw [← mul_assoc, mul_assoc (2*C), ← Real.exp_add, hn]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Nat.lt_floor_add_one y]))
    (by positivity)

lemma passes_ae (he : Supplied Q S v F ε C m E) : ∀ᵐ z ∂pairLaw Q, z ∈ passes E := by
  change ∀ᵐ z ∂pairLaw Q, ∀ I, ∃ n, readBand I z ∈ accepts E I n
  rw [ae_all_iff]
  intro I
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ht' := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  have hl := (ht'.const_mul C).const_mul (2:ℝ)
  simp only [mul_zero] at hl
  refine ge_of_tendsto hl (Eventually.of_forall fun n => ?_)
  refine (measureReal_mono ?_).trans (band_tail he I n)
  exact fun z hz h' => hz ⟨n,h'⟩

end TetrominoDeposition.Shells.Variables.Square
