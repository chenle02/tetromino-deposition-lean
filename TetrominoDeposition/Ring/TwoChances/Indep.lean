/-
Le Chen. Two chances (row 4, unit 4F): under splitting the paths missing I₁ read only the
lines of I₀ and the paths missing I₀ only the lines of I₁, so the two events are independent
and, by the twin relabelling, equal in law. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.TwoChances.Dup
public import TetrominoDeposition.Graphical.Regular

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function

namespace TetrominoDeposition.Ring

open Graphical Confined Lift Crossing Exterior

namespace TwoChances

lemma real_mono_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {S T : Set Ω} (h : S ≤ᵐ[P] T) : P.real S ≤ P.real T :=
  ENNReal.toReal_mono (measure_ne_top P T) (measure_mono_ae h)

/-- The record restricted to the lines of A. -/
def rstRec {Ω : Type*} (A : Set ℤ) (N : Ω → Counts) (K : Ω → Cell.Bits) (ω : Ω) :
    Counts × Cell.Bits :=
  (rst A (N ω), rstB A (K ω))

lemma rstRec_meas_gen {Ω : Type*} [MeasurableSpace Ω] (A : Set ℤ) (N : Ω → Counts)
    (K : Ω → Cell.Bits) (hN : ∀ z ∈ A, Measurable fun ω => N ω z)
    (hK : ∀ p : ℤ × ℕ, p.1 ∈ A → Measurable fun ω => K ω p) : Measurable (rstRec A N K) := by
  refine Measurable.prodMk ?_ ?_
  · refine Measurable.of_eval fun z => ?_
    by_cases hz : z ∈ A
    · have e : (fun ω => rst A (N ω) z) = fun ω => N ω z := funext fun ω => by rw [rst_in hz]
      rw [e]
      exact hN z hz
    · have e : (fun ω => rst A (N ω) z) = fun _ => fun _ => 0 := funext fun ω => by rw [rst_out hz]
      rw [e]
      exact measurable_const
  · refine Measurable.of_eval fun p => ?_
    by_cases hp : p.1 ∈ A
    · have e : (fun ω => rstB A (K ω) p) = fun ω => K ω p := funext fun ω => by simp [rstB, hp]
      rw [e]
      exact hK p hp
    · have e : (fun ω => rstB A (K ω) p) = fun _ => false := funext fun ω => by simp [rstB, hp]
      rw [e]
      exact measurable_const

/-! ### Independence of the records restricted to disjoint lines -/

section Joint

variable {α : unitInterval} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Counts} {K : Ω → Cell.Bits}

/-- The σ-algebras of the lines and of the bits, side by side. -/
@[instance_reducible]
def joint (N : Ω → Counts) (K : Ω → Cell.Bits) : ℤ ⊕ (ℤ × ℕ) → MeasurableSpace Ω
  | Sum.inl i => MeasurableSpace.comap (fun ω => N ω i) inferInstance
  | Sum.inr p => MeasurableSpace.comap (fun ω => K ω p) inferInstance

omit [IsProbabilityMeasure P] in
lemma joint_le (hmc : MarkedClocks α P N K) : ∀ j, joint N K j ≤ mΩ
  | Sum.inl _ => hmc.1.1.eval.comap_le
  | Sum.inr _ => hmc.2.1.eval.comap_le

omit mΩ in
lemma comap_line_le (i : ℤ) :
    MeasurableSpace.comap (fun ω => N ω i) inferInstance ≤ MeasurableSpace.comap N inferInstance := by
  rw [show (fun ω => N ω i) = (fun n : Counts => n i) ∘ N from rfl, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le

omit mΩ in
lemma comap_bit_le (p : ℤ × ℕ) :
    MeasurableSpace.comap (fun ω => K ω p) inferInstance ≤ MeasurableSpace.comap K inferInstance := by
  rw [show (fun ω => K ω p) = (fun c : Cell.Bits => c p) ∘ K from rfl, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply p).comap_le

omit [IsProbabilityMeasure P] in
/-- The lines and the bits of a marked record are jointly independent. -/
lemma joint_iIndep (hmc : MarkedClocks α P N K) : iIndep (joint N K) P := by
  rw [iIndep_iff]
  intro s f hf
  have hsplit : (⋂ j ∈ s, f j) =
      (⋂ i ∈ s.toLeft, f (Sum.inl i)) ∩ (⋂ p ∈ s.toRight, f (Sum.inr p)) := by
    ext ω
    simp only [mem_iInter, mem_inter_iff, Finset.mem_toLeft, Finset.mem_toRight]
    constructor
    · intro h; exact ⟨fun i hi => h _ hi, fun p hp => h _ hp⟩
    · rintro ⟨h1, h2⟩ j hj
      cases j with
      | inl i => exact h1 i hj
      | inr p => exact h2 p hj
  rw [hsplit, Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  have hfl : ∀ i ∈ s.toLeft,
      MeasurableSet[MeasurableSpace.comap (fun ω => N ω i) inferInstance] (f (Sum.inl i)) :=
    fun i hi => hf _ (Finset.mem_toLeft.mp hi)
  have hfr : ∀ p ∈ s.toRight,
      MeasurableSet[MeasurableSpace.comap (fun ω => K ω p) inferInstance] (f (Sum.inr p)) :=
    fun p hp => hf _ (Finset.mem_toRight.mp hp)
  have hN : P (⋂ i ∈ s.toLeft, f (Sum.inl i)) = ∏ i ∈ s.toLeft, P (f (Sum.inl i)) :=
    hmc.1.2.2.1.meas_biInter hfl
  have hK : P (⋂ p ∈ s.toRight, f (Sum.inr p)) = ∏ p ∈ s.toRight, P (f (Sum.inr p)) :=
    hmc.2.2.2.1.meas_biInter hfr
  have hA : MeasurableSet[MeasurableSpace.comap N inferInstance] (⋂ i ∈ s.toLeft, f (Sum.inl i)) :=
    @Finset.measurableSet_biInter _ _ (MeasurableSpace.comap N inferInstance) _ _
      fun i hi => comap_line_le i _ (hfl i hi)
  have hB : MeasurableSet[MeasurableSpace.comap K inferInstance] (⋂ p ∈ s.toRight, f (Sum.inr p)) :=
    @Finset.measurableSet_biInter _ _ (MeasurableSpace.comap K inferInstance) _ _
      fun p hp => comap_bit_le p _ (hfr p hp)
  rw [(IndepFun_iff _ _ _).mp hmc.2.2.1 _ _ hA hB, hN, hK]

/-- The lines of A and the bits of the lines of A. -/
def lineSet (A : Set ℤ) : Set (ℤ ⊕ (ℤ × ℕ)) := {j | Sum.elim (· ∈ A) (fun p => p.1 ∈ A) j}

lemma lineSet_disjoint {A B : Set ℤ} (h : Disjoint A B) : Disjoint (lineSet A) (lineSet B) := by
  rw [Set.disjoint_left]
  rintro (i | p) h1 h2
  · exact Set.disjoint_left.mp h h1 h2
  · exact Set.disjoint_left.mp h h1 h2

omit mΩ in
lemma rstRec_meas (A : Set ℤ) :
    Measurable[⨆ j ∈ lineSet A, joint N K j] (rstRec A N K) := by
  have hle : ∀ j ∈ lineSet A, joint N K j ≤ ⨆ j ∈ lineSet A, joint N K j :=
    fun j hj => le_iSup₂ (f := fun j (_ : j ∈ lineSet A) => joint N K j) j hj
  exact @rstRec_meas_gen Ω (⨆ j ∈ lineSet A, joint N K j) A N K
    (fun z hz => (comap_measurable (fun ω => N ω z)).mono (hle (Sum.inl z) hz) le_rfl)
    (fun p hp => (comap_measurable (fun ω => K ω p)).mono (hle (Sum.inr p) hp) le_rfl)

omit [IsProbabilityMeasure P] in
/-- Records restricted to disjoint sets of lines are independent. -/
lemma rst_indep (hmc : MarkedClocks α P N K) {A B : Set ℤ} (hAB : Disjoint A B) :
    IndepFun (rstRec A N K) (rstRec B N K) P := by
  rw [IndepFun_iff_Indep]
  have h := indep_iSup_of_disjoint (joint_le hmc) (joint_iIndep hmc) (lineSet_disjoint hAB)
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left h (rstRec_meas A).comap_le)
    (rstRec_meas B).comap_le

end Joint

/-! ### The filtered split words read only the restricted records -/

variable {L : ℕ} [NeZero L]

lemma fam_rst {r : Time} {D : List (Background (2*L))} (hs : Standing L r D) {n : Counts}
    (hn : regular n) (A : Set ℤ) (q : Letter (2*L) → Bool)
    (hq : ∀ ℓ : Letter (2*L), ((ℓ.1.val : ℕ) : ℤ) ∉ A → (emit (arcs L) ((ℓ.1, true), ℓ.2)).filter q = [])
    (b : Cell.Bits) (T : Time) :
    (fam L D true n b T).filter q = (fam L D true (rst A n) (rstB A b) T).filter q := by
  rw [fam, fam, paired_eq, paired_eq, filter_fillE, filter_fillE, fillE_asm _ _ hn _ hs.out.2.1,
    fillE_asm _ _ (rst_regular A hn) _ hs.out.2.1]
  have hP : props L (fun s => (emit (arcs L) s).filter q) n (slots L true n b) =
      props L (fun s => (emit (arcs L) s).filter q) (rst A n) (slots L true (rst A n) (rstB A b)) := by
    funext t
    have := rst_word A hn (fun ℓ => (emit (arcs L) ((ℓ.1, true), ℓ.2)).filter q) hq b t
    simpa only [props, slots, word, List.flatMap_map] using this
  rw [hP]

/-- The lines whose letters lie in I₀, and in I₁. -/
def lines0 (L : ℕ) : Set ℤ := {z | 0 ≤ z ∧ z < 2*L ∧ (z : ZMod (2*L)) ∈ I0 L}
def lines1 (L : ℕ) : Set ℤ := {z | 0 ≤ z ∧ z < 2*L ∧ (z : ZMod (2*L)) ∈ I1 L}

lemma lines_disjoint : Disjoint (lines0 L) (lines1 L) := by
  rw [Set.disjoint_left]
  rintro z ⟨-, -, h0⟩ ⟨-, -, h1⟩
  exact I0_I1 h0 h1

lemma val_lines {i : ZMod (2*L)} {I : Set (ZMod (2*L))} (h : i ∈ I) :
    0 ≤ ((i.val : ℕ) : ℤ) ∧ ((i.val : ℕ) : ℤ) < 2*L ∧ ((((i.val : ℕ) : ℤ)) : ZMod (2*L)) ∈ I := by
  refine ⟨Int.natCast_nonneg _, ?_, by rw [val_cast]; exact h⟩
  have := ZMod.val_lt i
  exact_mod_cast this

/-- Under splitting the paths missing I₁ read only the lines of I₀. -/
lemma missBelow_rst {r : Time} {D : List (Background (2*L))} (hs : Standing L r D) {n : Counts}
    (hn : regular n) (b : Cell.Bits) (T : Time) (hh : ℝ) :
    missBelow (fam L D true n b T) hh ↔
      missBelow (fam L D true (rst (lines0 L) n) (rstB (lines0 L) b) T) hh := by
  rw [missBelow_filter (fam_cells hs true _ _ T), missBelow_filter (fam_cells hs true _ _ T),
    fam_rst hs hn (lines0 L) (keepOut (I1 L)) (fun ℓ hℓ => by
      rw [emit_true]
      split_ifs with h0
      · exact absurd (val_lines h0) hℓ
      · rfl) b T]

/-- Under splitting the paths missing I₀ read only the lines of I₁. -/
lemma miss0_rst {r : Time} {D : List (Background (2*L))} (hs : Standing L r D) {n : Counts}
    (hn : regular n) (b : Cell.Bits) (T : Time) (hh : ℝ) :
    miss0 (fam L D true n b T) hh ↔
      miss0 (fam L D true (rst (lines1 L) n) (rstB (lines1 L) b) T) hh := by
  rw [miss0_filter (fam_cells hs true _ _ T), miss0_filter (fam_cells hs true _ _ T),
    fam_rst hs hn (lines1 L) (keepOut (I0 L)) (fun ℓ hℓ => by
      rw [emit_true_zero]
      split_ifs with h1
      · exact absurd (val_lines h1) hℓ
      · rfl) b T]

/-- Under splitting, all paths below h has probability at most the square of
the probability that the paths missing I₁ stay below h. -/
lemma split_side {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {K : Ω → Cell.Bits} (hmc : MarkedClocks α P N K)
    (hL : 2 ≤ L) {r : Time} {D : List (Background (2*L))} (hs : Standing L r D) (hh : ℝ) :
    P.real {ω | allBelow (fam L D true (N ω) (K ω) r) hh} ≤
      P.real {ω | missBelow (fam L D true (N ω) (K ω) r) hh} ^ 2 := by
  let S0 := {p : Counts × Cell.Bits | missBelow (fam L D true p.1 p.2 r) hh}
  let S1 := {p : Counts × Cell.Bits | miss0 (fam L D true p.1 p.2 r) hh}
  have hS0 : MeasurableSet S0 := fam_event D true r (fun w => missBelow w hh)
  have hS1 : MeasurableSet S1 := fam_event D true r (fun w => miss0 w hh)
  let X0 := rstRec (lines0 L) N K
  let X1 := rstRec (lines1 L) N K
  have hreg := regular_ae hmc.1
  have e0 : X0 ⁻¹' S0 =ᵐ[P] {ω | missBelow (fam L D true (N ω) (K ω) r) hh} := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hreg] with ω hω
    exact (missBelow_rst hs hω (K ω) r hh).symm
  have e1 : X1 ⁻¹' S1 =ᵐ[P] {ω | miss0 (fam L D true (N ω) (K ω) r) hh} := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hreg] with ω hω
    exact (miss0_rst hs hω (K ω) r hh).symm
  let Y := fun ω => ((reCounts (twinLines L) ∘ N) ω, (reBits (twinLines L) ∘ K) ω)
  have e2 : {ω | miss0 (fam L D true (N ω) (K ω) r) hh} =ᵐ[P] Y ⁻¹' S0 := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hreg] with ω hω
    exact miss0_twin hL hs hω (K ω) r hh
  have hid : IdentDistrib Y (fun ω => (N ω, K ω)) P P :=
    Cell.input_law (relabel_inputs (twinLines L) hmc) hmc
  have hY : P.real (Y ⁻¹' S0) = P.real {ω | missBelow (fam L D true (N ω) (K ω) r) hh} := by
    rw [measureReal_def, measureReal_def, hid.measure_mem_eq hS0]
    rfl
  have hsub : {ω | allBelow (fam L D true (N ω) (K ω) r) hh} ≤ᵐ[P] X0 ⁻¹' S0 ∩ X1 ⁻¹' S1 := by
    have h0 := e0.symm
    have h1 := e1.symm
    rw [Filter.eventuallyEqSet_iff] at h0 h1
    filter_upwards [h0, h1] with ω hω0 hω1
    intro ha
    have ha' : allBelow (fam L D true (N ω) (K ω) r) hh := ha
    exact ⟨hω0.mp fun x y q V ht _ => ha' x y q V ht, hω1.mp fun x y q V ht _ => ha' x y q V ht⟩
  have hprod : P.real (X0 ⁻¹' S0 ∩ X1 ⁻¹' S1) = P.real (X0 ⁻¹' S0) * P.real (X1 ⁻¹' S1) := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      (rst_indep hmc lines_disjoint).measure_inter_preimage_eq_mul _ _ hS0 hS1, ENNReal.toReal_mul]
  calc P.real {ω | allBelow (fam L D true (N ω) (K ω) r) hh}
      ≤ P.real (X0 ⁻¹' S0 ∩ X1 ⁻¹' S1) := real_mono_ae hsub
    _ = P.real (X0 ⁻¹' S0) * P.real (X1 ⁻¹' S1) := hprod
    _ = P.real {ω | missBelow (fam L D true (N ω) (K ω) r) hh} ^ 2 := by
      rw [measureReal_congr e0, measureReal_congr e1, measureReal_congr e2, hY, sq]

end TwoChances

end TetrominoDeposition.Ring
