/-
Le Chen. Unit (iii) AffineTails lower tail: first-crossing partition on a finite
grid, its probability sum and stop comparison bounds (following `Ages.FirstOn`
and `Ages.StopSum`), and the integer-start disjoint-partition restart bound
on clock-field `Reads` (following `Ages.PickedPrefix`). The independence input
is `Diagram.clock_cut lineInput t` at the deterministic clock cut `t`, i.e.
`MarkedClocks` past/future independence through `hread_eq` and `LineInput`.
-/

module

public import TetrominoDeposition.Speed.AffineTails.LTWinReads
public import TetrominoDeposition.Speed.AffineTails.LTRestartProof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped ENNReal
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

variable {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
variable {G : Finset ℝ} {A : G → Set S}

def gFirst (A : G → Set S) (p : G) : Set S :=
  {ω | ω ∈ A p ∧ ∀ q : G, q < p → ω ∉ A q}

lemma gFirst_cover (A : G → Set S) : (⋃ p, gFirst A p) = ⋃ p, A p := by
  classical
  ext ω
  simp only [mem_iUnion]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, hp.1⟩
  · rintro ⟨p, hp⟩
    let S := Finset.univ.filter fun q : G => ω ∈ A q
    have hs : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    refine ⟨S.min' hs, (Finset.mem_filter.mp (S.min'_mem hs)).2, ?_⟩
    intro q hq hω
    exact hq.not_ge (S.min'_le q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩))

lemma gFirst_disjoint (A : G → Set S) : Pairwise (Disjoint on gFirst A) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  intro ω hp hq
  rcases lt_or_gt_of_ne hpq with h | h
  · exact hq.2 p h hp.1
  · exact hp.2 q h hq.1

lemma gFirst_reads {X : Diagram S} {Y : S → ClockField}
    (p : G) (h : ∀ q ≤ p, X.Reads Y (A q)) : X.Reads Y (gFirst A p) := by
  have he : gFirst A p = A p ∩ (⋃ q : {q : G // q < p}, A q.val)ᶜ := by
    ext ω
    simp [gFirst]
  rw [he]
  exact (h p le_rfl).inter (Diagram.reads_iUnion
    (S := fun q : {q : G // q < p} => A q.val) fun q => h q.val q.property.le).compl

lemma gFirst_sum (P : Measure S) [IsFiniteMeasure P]
    (h : ∀ p, NullMeasurableSet (gFirst A p) P) :
    ∑ p, P.real (gFirst A p) = P.real (⋃ p, A p) := by
  have hU : (⋃ p, gFirst A p) = ⋃ p, A p := gFirst_cover A
  have hd : Pairwise (Function.onFun Disjoint (gFirst A)) := gFirst_disjoint A
  unfold Measure.real
  rw [← hU, measure_iUnion₀ (fun _ _ hd' => (hd hd').aedisjoint) h,
    tsum_fintype, ENNReal.toReal_sum (fun _ _ => measure_ne_top P _)]

lemma gStop_sum {A' : G → Set S} {D : Set S} {C : ℝ}
    (hm : ∀ p, NullMeasurableSet (gFirst A' p) P)
    (hd : ∀ᵐ ω ∂P, ω ∈ D → ∃ p, ω ∈ gFirst A' p)
    (hp : ∀ p, P.real (gFirst A' p ∩ D) ≤ C * P.real (gFirst A' p)) :
    P.real D ≤ C * P.real (⋃ p, A' p) := by
  have hle : P.real D ≤ P.real (⋃ p, gFirst A' p ∩ D) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hd] with ω h hω
    obtain ⟨p, hs⟩ := h hω
    exact mem_iUnion.mpr ⟨p, hs, hω⟩
  have hsum : ∑ p, P.real (gFirst A' p) = P.real (⋃ p, A' p) := gFirst_sum P hm
  rw [← hsum, Finset.mul_sum]
  exact hle.trans ((measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun p _ => hp p))

lemma gStop_compare {A' : G → Set S} {D : Set S} {C : ℝ}
    (hm : ∀ p, NullMeasurableSet (gFirst A' p) P)
    (hp : ∀ p, P.real (gFirst A' p ∩ Dᶜ) ≤ C * P.real (gFirst A' p)) :
    P.real (⋃ p, A' p) ≤ P.real D + C * P.real (⋃ p, A' p) := by
  let U := ⋃ p, A' p
  have hd : ∀ᵐ ω ∂P, ω ∈ U ∩ Dᶜ → ∃ p, ω ∈ gFirst A' p := by
    refine Filter.Eventually.of_forall fun ω hω => mem_iUnion.mp ?_
    rw [gFirst_cover A']
    exact hω.1
  have hc := gStop_sum (C := C) hm hd (fun p =>
    (measureReal_mono (inter_subset_inter_right _ inter_subset_right)).trans (hp p))
  have hs : U ⊆ D ∪ U ∩ Dᶜ := fun ω hω => or_iff_not_imp_left.mpr fun hn => ⟨hω, hn⟩
  exact (measureReal_mono hs).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hc))

lemma reads_disjointed_aux {X : Diagram S} {Y : S → ClockField} {D : ℕ → Set S}
    (h : ∀ i, X.Reads Y (D i)) (n : ℕ) : X.Reads Y (disjointed D n) := by
  rw [disjointed_eq_inter_compl]
  refine (h n).inter ?_
  have hm := Diagram.reads_iUnion (S := fun j : Set.Iio n => D j) (fun j => h j)
  rw [show (⋂ j < n, (D j)ᶜ) = (⋃ j : Set.Iio n, D j)ᶜ by ext; simp]
  exact hm.compl

lemma picked_prefix_reads {α : unitInterval} {hα : 0 < (α : ℝ)} {N : S → Counts} {B : S → Bits}
    (hM : MarkedClocks α P N B) {t : ℝ} {A D : Set S} {R L : ℤ → Set S} {ε : ℝ}
    (ha : (ltDiagram α hα P N B hM).Reads
      ((ltDiagram α hα P N B hM).future t) A)
    (hr : ∀ i, (ltDiagram α hα P N B hM).Reads
      ((ltDiagram α hα P N B hM).future t) (R i))
    (hl : ∀ i, (ltDiagram α hα P N B hM).Reads
      ((ltDiagram α hα P N B hM).past t) (L i))
    (hc : ∀ᵐ ω ∂P, ω ∈ A → ∃ i, ω ∈ R i)
    (hd : ∀ᵐ ω ∂P, ω ∈ A → ω ∈ D → ∀ i, ω ∈ R i → ω ∈ L i)
    (hp : ∀ i, P.real (L i) ≤ ε) :
    P.real (A ∩ D) ≤ ε * P.real A := by
  let X := ltDiagram α hα P N B hM
  obtain ⟨f, hf⟩ := exists_surjective_nat ℤ
  let S' := fun n => A ∩ R (f n)
  let T := disjointed S'
  have hm : ∀ n, X.Reads (X.future t) (T n) :=
    reads_disjointed_aux fun n => ha.inter (hr (f n))
  have he : (⋃ n, T n) =ᵐ[P] A := by
    unfold T
    rw [iUnion_disjointed]
    filter_upwards [hc] with ω hω
    rw [mem_iUnion]
    refine ⟨fun ⟨_, h'⟩ => h'.1, fun h' => ?_⟩
    obtain ⟨i, hi⟩ := hω h'
    obtain ⟨n, rfl⟩ := hf i
    exact ⟨n, h', hi⟩
  obtain ⟨_, hy, hi⟩ := X.clock_cut lineInput.{v} t
  have hmY : Measurable (X.future t) := hy
  have hs := real_partition_aux (P := P) (A := T) (disjoint_disjointed S')
    (fun n => (hm n).nullSet hmY)
  have he' : P.real (⋃ n, T n) = P.real A := congrArg ENNReal.toReal (measure_congr he)
  change HasSum (fun n => P.real (T n)) (P.real (⋃ n, T n)) at hs
  rw [he'] at hs
  refine real_cover_aux (P := P) (A := fun n => L (f n) ∩ T n) ?_ ?_ (hs.mul_left ε)
  · filter_upwards [he, hd] with ω hω hD h'
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hω.mpr h'.1)
    exact ⟨n, hD h'.1 h'.2 _ (disjointed_subset S' n hn).2, hn⟩
  · intro n
    have hin := (hl (f n)).indep (hm n) hi
    change P.real (L (f n) ∩ T n) = P.real (L (f n)) * P.real (T n) at hin
    rw [hin]
    exact mul_le_mul_of_nonneg_right (hp _) measureReal_nonneg

end AffineTails
end TetrominoDeposition.Speed
