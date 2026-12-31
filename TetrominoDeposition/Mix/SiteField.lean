/-
Le Chen. Units B3 and B4 of plan (c): the near sites of one source as events of the clock
field, for the clocks and for a redrawn field. The event that all winners lie within D of a
site i holds for at most 2 D + 1 sites i; this replaces the choice of one winner. Book,
Chapter 19, L:mix-count.
-/
module

public import TetrominoDeposition.Mix.SiteRise
public import TetrominoDeposition.Mix.FieldTouch
public import TetrominoDeposition.Cell.SiteRedrawCount

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell (ClockField Bits marks clocksOf fieldOf)
open Cell.Competition (siteSet siteSet_set field_siteSet)
open Cell.BoxRedraw

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {T r a b : Time} {y i : ℤ} {h : ℝ}

variable {X} in
/-- The near sites of the paths are the counted sites of the library, scaled. -/
lemma site_same {ω : S} (hω : Read X ω) (hr : r ≤ T) (y : ℤ) (h : ℝ) (i : ℤ) :
    siteNear X.d (eClocks X ω) (sNoise X ω) T r y h i ↔
      i ∈ Cell.FixedCount.sites (X.N ω) (marks (X.B ω)) (X.physical T) (X.physical r) y
        (h / X.d) := by
  have hd := unit_pos X
  unfold siteNear
  rw [best_passage hω hr, rest_score hω, rest_score hω]
  change _ ↔ ((Cell.IncrementSupply.rest _ _ _ _ - h / X.d : ℝ) : WithBot ℝ) ≤
    Cell.IncrementSupply.lift _ + _
  unfold Cell.IncrementSupply.rest
  generalize Cell.IncrementSupply.lift (Cell.passage (X.N ω) (marks (X.B ω)) (X.physical r)
    (X.physical T) i y) = J
  generalize Cell.lineScore (X.N ω) (marks (X.B ω)) y _ .output 0 = u
  generalize Cell.lineScore (X.N ω) (marks (X.B ω)) i _ .output 0 = c
  induction J using WithBot.recBotCoe with
  | bot => simp
  | coe x =>
    rw [scaled_coe, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe, WithBot.coe_le_coe,
      NNReal.coe_sub hr]
    have hb : X.d * (h / X.d) = h := mul_div_cancel₀ _ hd.ne'
    constructor
    · intro hh
      refine le_of_mul_le_mul_left ?_ hd
      rw [mul_sub, hb, mul_add]
      linarith
    · intro hh
      have := mul_le_mul_of_nonneg_left hh hd.le
      rw [mul_sub, hb, mul_add] at this
      linarith

/-- The field reads the near sites of every source as the paths of the sticky layer do. -/
def SiteReads (x : ClockField) : Prop :=
  ∀ T r : Time, r ≤ T → ∀ (y : ℤ) (h : ℝ) (i : ℤ),
    i ∈ siteSet x (X.physical r) (X.physical T) y (h / X.d) ↔
      siteNear X.d (fieldE X x) (fieldS X x) T r y h i

lemma site_reads : ∀ᵐ ω ∂X.law, SiteReads X (clocksOf X.N X.B ω) := by
  filter_upwards [read_all X, Cell.search_event X.clocks.1] with ω hω hg T r hr y h i
  change i ∈ siteSet (fieldOf (X.N ω) (X.B ω)) _ _ _ _ ↔ _
  rw [field_siteSet hg.1 (phys_mono X hr)]
  exact (site_same hω hr y h i).symm

/-- What almost every field of marked clocks satisfies, a redrawn field satisfies too. -/
theorem redraw_transfer (hab : a ≤ b) (Z : Set ℤ) {Q : ClockField → Prop}
    (hQ : ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks X.α P N B → ∀ᵐ ω ∂P, Q (clocksOf N B ω)) :
    ∀ᵐ w ∂(X.law.prod X.law),
      Q (boxRedraw X Z a b (clocksOf X.N X.B w.1) (clocksOf X.N X.B w.2)) := by
  have hφ := phys_mono X hab
  obtain ⟨V,hV,hV0,hc⟩ := Cell.field_hull.{v} X.clocks
    (Bad := fun n B => ¬ Q (fieldOf n B)) (e := 0) (by
      intro Ω' _ P' _ N' B' h'
      exact le_of_eq (ae_iff.1 (hQ Ω' P' N' B' h')))
  have m := Cell.clocks_meas X.clocks
  have mX : Measurable fun w : S × S => boxRedraw X Z a b (clocksOf X.N X.B w.1)
      (clocksOf X.N X.B w.2) :=
    (redraw_meas _ _ _).comp ((m.comp measurable_fst).prodMk (m.comp measurable_snd))
  have z : (X.law.prod X.law) ((fun w : S × S => boxRedraw X Z a b (clocksOf X.N X.B w.1)
      (clocksOf X.N X.B w.2)) ⁻¹' V) = 0 := by
    rw [← Measure.map_apply mX hV]
    change (X.law.prod X.law).map (fun w => redraw _ _ _ _ _) V = 0
    rw [redraw_law X.clocks Z hφ, Measure.map_apply m hV]
    exact le_antisymm hV0 zero_le
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 z, Cell.Slab.redraw_real X.clocks Z hφ 0]
    with w hw hreal
  obtain ⟨n',B',hn,-,e⟩ := hreal
  have e' : boxRedraw X Z a b (clocksOf X.N X.B w.1) (clocksOf X.N X.B w.2) = fieldOf n' B' := e
  have hw' : fieldOf n' B' ∉ V := fun q => hw (by
    change boxRedraw X Z a b (clocksOf X.N X.B w.1) (clocksOf X.N X.B w.2) ∈ V
    rw [e']
    exact q)
  rw [e']
  have k := not_not.1 (mt (hc _ (Cell.field_sites hn.1 B')) hw')
  have r : fieldOf (Cell.Competition.countsOf (fieldOf n' B')) (Cell.markOf (fieldOf n' B')) =
    fieldOf n' B' := Cell.Slab.reread_field hn.1 B'
  rwa [r] at k

/-- The redrawn field reads the near sites in the same way. -/
theorem redraw_site_reads (hab : a ≤ b) (Z : Set ℤ) : ∀ᵐ w ∂(X.law.prod X.law),
    SiteReads X (boxRedraw X Z a b (clocksOf X.N X.B w.1) (clocksOf X.N X.B w.2)) :=
  redraw_transfer X hab Z fun _ _ P _ N B h => site_reads ⟨X.α,X.pos,P,inferInstance,N,B,h⟩

/-- The fields with contact at the cut r and the site i near, both with the allowance h. -/
def nearField (T r : Time) (m : ℕ) (p : ℤ) (h : ℝ) (i : ℤ) : Set ClockField :=
  Cell.Competition.countedField (X.physical T) (X.physical r) m p i (h / X.d)

lemma nearField_meas (T r : Time) (m : ℕ) (p : ℤ) (h : ℝ) (i : ℤ) :
    MeasurableSet (nearField X T r m p h i) :=
  Cell.Competition.countedField_meas _ _ _ _ _ _

/-- The field reads contact and near sites of two sources as the paths do. -/
def NearReads (x : ClockField) : Prop :=
  ∀ T r : Time, r ≤ T → ∀ m : ℕ, 1 ≤ m → ∀ (p : ℤ) (h : ℝ) (i : ℤ),
    x ∈ nearField X T r m p h i ↔
      PathContact X.d (fieldE X x) (fieldS X x) T r m (X.d * p) h ∧
        pathNear X.d (fieldE X x) (fieldS X x) T r m (X.d * p) h i

lemma near_reads : ∀ᵐ ω ∂X.law, NearReads X (clocksOf X.N X.B ω) := by
  filter_upwards [read_all X, touchPaths S X, Cell.search_event X.clocks.1]
    with ω hω ht hg T r hr m hm p h i
  refine (Cell.Competition.counted_field hg.1 (phys_mono X hr) (X.B ω) m (by exact_mod_cast hm)
    p i _).symm.trans ?_
  exact and_congr ((ht T r hr m p).2 h).1 (near_same hω hr h i).symm

theorem redraw_near_reads (hab : a ≤ b) (Z : Set ℤ) : ∀ᵐ w ∂(X.law.prod X.law),
    NearReads X (boxRedraw X Z a b (clocksOf X.N X.B w.1) (clocksOf X.N X.B w.2)) :=
  redraw_transfer X hab Z fun _ _ P _ N B h => near_reads ⟨X.α,X.pos,P,inferInstance,N,B,h⟩

/-- The fields for which the source y has a winner at the cut r, and all its winners lie within D
of the site i. -/
def winnersAt (T r : Time) (y : ℤ) (D : ℕ) (i : ℤ) : Set ClockField :=
  {x | (∃ k, k ∈ siteSet x (X.physical r) (X.physical T) y (0 / X.d)) ∧
    ∀ k, k ∈ siteSet x (X.physical r) (X.physical T) y (0 / X.d) → |i - k| ≤ (D:ℤ)}

lemma winnersAt_meas (T r : Time) (y : ℤ) (D : ℕ) (i : ℤ) :
    MeasurableSet (winnersAt X T r y D i) := by
  have m := siteSet_set (X.physical r) (X.physical T) y (0 / X.d)
  have e : winnersAt X T r y D i =
      (⋃ k, {x | k ∈ siteSet x (X.physical r) (X.physical T) y (0 / X.d)}) ∩
        ⋂ k, ({x | k ∈ siteSet x (X.physical r) (X.physical T) y (0 / X.d)}ᶜ ∪
          {_x | |i - k| ≤ (D:ℤ)}) := by
    ext x
    simp only [winnersAt, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, mem_union,
      mem_compl_iff, imp_iff_not_or]
  rw [e]
  exact (MeasurableSet.iUnion m).inter
    (MeasurableSet.iInter fun k => (m k).compl.union (MeasurableSet.const _))

/-- At most 2 D + 1 sites are within D of all winners. -/
lemma winnersAt_sum (T r : Time) (y : ℤ) (D : ℕ) (x : ClockField) :
    ∑' i : ℤ, (winnersAt X T r y D i).indicator (1 : ClockField → ℝ≥0∞) x ≤ (2 * D + 1 : ℕ) := by
  classical
  by_cases hx : ∃ k, k ∈ siteSet x (X.physical r) (X.physical T) y (0 / X.d)
  · obtain ⟨k,hk⟩ := hx
    have out : ∀ i ∉ Finset.Icc (k - D) (k + D),
        (winnersAt X T r y D i).indicator (1 : ClockField → ℝ≥0∞) x = 0 := fun i hi =>
      indicator_of_notMem (fun h => hi (by
        have := abs_le.1 (h.2 k hk)
        rw [Finset.mem_Icc]
        constructor <;> omega)) _
    rw [tsum_eq_sum out]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ =>
      indicator_le_self' (fun _ _ => zero_le) x).trans (le_of_eq ?_)
    rw [Int.card_Icc, nsmul_eq_mul, mul_one]
    congr 1
    omega
  · have out : ∀ i, (winnersAt X T r y D i).indicator (1 : ClockField → ℝ≥0∞) x = 0 := fun i =>
      indicator_of_notMem (fun h : x ∈ winnersAt X T r y D i => hx h.1) _
    rw [tsum_congr out, tsum_zero]
    exact zero_le

end TetrominoDeposition.Mix
