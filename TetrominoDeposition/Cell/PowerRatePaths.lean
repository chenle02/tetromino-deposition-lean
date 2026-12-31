/-
Le Chen. The field with added launches is clean almost surely: both marked streams and their
sum are regular. The proof excludes the null events of PowerRateTies and reads the regularity
from the paths. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerRateTies
public import TetrominoDeposition.Cell.PowerRateSum
public import TetrominoDeposition.Cell.PowerRateMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Extra

open Graphical Competition

/-! ### The cell of the grid at a time -/

lemma grid_cell (T : Time) (m : ℕ) {t : Time} (ht : 0 < t) (htT : t ≤ T) :
    ∃ j, j < m + 1 ∧ grid T m j < t ∧ t ≤ grid T m (j + 1) := by
  classical
  have top : grid T m (m + 1) = T := by
    unfold grid
    push_cast
    exact mul_div_cancel_left₀ T (by positivity)
  have ex : ∃ k, t ≤ grid T m k := ⟨m + 1, by rw [top]; exact htT⟩
  have hk := Nat.find_spec ex
  have h0 : Nat.find ex ≠ 0 := by
    intro e
    rw [e] at hk
    simp only [grid, Nat.cast_zero, zero_mul, zero_div] at hk
    exact ht.not_ge hk
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨j, ?_, ?_, ?_⟩
  · have := Nat.find_min' ex (show t ≤ grid T m (m + 1) by rw [top]; exact htT)
    omega
  · exact not_le.mp (Nat.find_min ex (show j < Nat.find ex by omega))
  · have e : j + 1 = Nat.find ex := by omega
    rw [e]
    exact hk

lemma incr_ge {f : Time → ℕ} (hf : Monotone f) {τ : ℕ → Time} {j : ℕ} {t : Time}
    (h1 : τ j < t) (h2 : t ≤ τ (j + 1)) : f t - leftLim f t ≤ increments τ f j := by
  have a := hf h2
  have b := hf.le_leftLim h1
  unfold increments
  omega

lemma left_zero (f : Time → ℕ) : leftLim f 0 = f 0 :=
  leftLim_eq_of_isBot fun _ => zero_le

lemma left_add {f g : Time → ℕ} (hf : Monotone f) (hg : Monotone g) (t : Time) :
    leftLim (fun s => f s + g s) t = leftLim f t + leftLim g t := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [left_zero, left_zero, left_zero]
  · have := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    exact leftLim_eq_of_tendsto ((hf.tendsto_leftLim t).add (hg.tendsto_leftLim t))

/-! ### From the events to the paths -/

lemma unit_of_twice {x : ClockField} {p : Tag} (hm : Monotone (x p))
    (h : ∀ T : ℕ, x ∉ Twice p T) (t : Time) : x p t ≤ leftLim (x p) t + 1 := by
  by_contra hc
  rcases eq_zero_or_pos t with rfl | ht
  · rw [left_zero] at hc
    omega
  · obtain ⟨T, hT⟩ := exists_nat_ge t
    refine h T (Set.mem_iInter.mpr fun m => ?_)
    obtain ⟨j, hj, h1, h2⟩ := grid_cell T m ht hT
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩
    have := incr_ge hm (τ := grid T m) h1 h2
    show 2 ≤ increments (grid (T : Time) m) (x p) j
    omega

lemma apart_of_tie {x : ClockField} {p q : Tag} (hp : Monotone (x p)) (hq : Monotone (x q))
    (h : ∀ T : ℕ, x ∉ Tie p q T) (t : Time) (jp : leftLim (x p) t < x p t) :
    ¬ leftLim (x q) t < x q t := by
  intro jq
  rcases eq_zero_or_pos t with rfl | ht
  · rw [left_zero] at jp
    omega
  · obtain ⟨T, hT⟩ := exists_nat_ge t
    refine h T (Set.mem_iInter.mpr fun m => ?_)
    obtain ⟨j, hj, h1, h2⟩ := grid_cell T m ht hT
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩
    have a := incr_ge hp (τ := grid T m) h1 h2
    have b := incr_ge hq (τ := grid T m) h1 h2
    show 1 ≤ increments (grid (T : Time) m) (x p) j ∧ 1 ≤ increments (grid (T : Time) m) (x q) j
    omega

/-- A field whose streams start at zero, are nondecreasing and
right-continuous, jump by one, and never jump together, is clean. -/
lemma clean_of {x : ClockField} (h0 : ∀ p, x p 0 = 0) (hm : ∀ p, Monotone (x p))
    (hc : ∀ p, IsRightContinuous (x p)) (unit : ∀ p t, x p t ≤ leftLim (x p) t + 1)
    (nt : ∀ p q t, p ≠ q → leftLim (x p) t < x p t → ¬ leftLim (x q) t < x q t) : Clean x := by
  have jump : ∀ k t, leftLim (countsOf x k) t < countsOf x k t →
      ∃ e, leftLim (x (k, e)) t < x (k, e) t := by
    intro k t hk
    have e1 : leftLim (countsOf x k) t = leftLim (x (k, true)) t + leftLim (x (k, false)) t :=
      left_add (hm (k, true)) (hm (k, false)) t
    have e2 : countsOf x k t = x (k, true) t + x (k, false) t := rfl
    by_contra hne
    push Not at hne
    have a := hne true
    have b := hne false
    omega
  refine ⟨regular_of ?_ ?_ ?_ ?_ ?_, fun e => regular_of (fun i => h0 (i, e))
    (fun i => hm (i, e)) (fun i => hc (i, e)) (fun i t => unit (i, e) t)
    fun i l t hl hi hl' => nt (i, e) (l, e) t (fun h => hl (congrArg Prod.fst h).symm) hi.2 hl'.2⟩
  · intro i
    simp [countsOf, h0]
  · intro i s t hst
    exact add_le_add (hm _ hst) (hm _ hst)
  · intro i t
    exact (hc (i, true) t).add (hc (i, false) t)
  · intro i t
    have e1 : leftLim (countsOf x i) t = leftLim (x (i, true)) t + leftLim (x (i, false)) t :=
      left_add (hm (i, true)) (hm (i, false)) t
    have e2 : countsOf x i t = x (i, true) t + x (i, false) t := rfl
    have a := unit (i, true) t
    have b := unit (i, false) t
    have c := nt (i, true) (i, false) t (by simp)
    have l1 := (hm (i, true)).leftLim_le (le_refl t)
    have l2 := (hm (i, false)).leftLim_le (le_refl t)
    by_cases g : leftLim (x (i, true)) t < x (i, true) t
    · have := c g
      omega
    · omega
  · intro i l t hl hi hl'
    obtain ⟨e, he⟩ := jump i t hi.2
    obtain ⟨e', he'⟩ := jump l t hl'.2
    exact nt (i, e) (l, e') t (fun h => hl (congrArg Prod.fst h).symm) he he'

/-! ### The null event -/

/-- Some tag rises by two at once, or two tags rise together. -/
def Bad : Set ClockField :=
  (⋃ p : Tag, ⋃ T : ℕ, Twice p T) ∪ ⋃ p : Tag, ⋃ q : Tag, ⋃ (_ : p ≠ q), ⋃ T : ℕ, Tie p q T

lemma bad_meas : MeasurableSet Bad :=
  (MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun T : ℕ => twice_meas p T).union
    (MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun T : ℕ => tie_meas p q T)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {N' : Ω' → Counts} {B' : Ω' → Bits}

lemma bad_null (h : MarkedClocks α P N B) : P {ω | clocksOf N B ω ∈ Bad} = 0 := by
  show P (clocksOf N B ⁻¹' Bad) = 0
  simp only [Bad, Set.preimage_union, Set.preimage_iUnion]
  exact measure_union_null
    (measure_iUnion_null fun p => measure_iUnion_null fun T => twice_null h p T)
    (measure_iUnion_null fun p => measure_iUnion_null fun q => measure_iUnion_null fun hpq =>
      measure_iUnion_null fun T => tie_null h hpq T)

lemma elapsed_cont (O : Finset Observation) (p : Tag) : Continuous (elapsed O p) := by
  unfold elapsed
  refine continuous_finsetSum _ fun o _ => ?_
  by_cases g : o.1 = p
  · simp only [g, ite_true]
    fun_prop
  · simp only [g, ite_false]
    exact continuous_const

lemma added_right {O : Finset Observation} (hO : Proper O) (lam : Time) {y : ClockField} {p : Tag}
    (hy : IsRightContinuous (y p)) : IsRightContinuous (added lam O y p) := by
  intro u
  have c : Continuous fun u => lam * elapsed O p u := continuous_const.mul (elapsed_cont O p)
  exact ContinuousWithinAt.comp (g := y p) (f := fun u => lam * elapsed O p u) (t := Ici _)
    (continuousWithinAt_Ioi_iff_Ici.mp (hy _)) c.continuousWithinAt
    fun v hv => mul_le_mul_right (elapsed_mono hO p (le_of_lt hv)) lam

/-- From the paths of the sum: the added field is clean, and the two fields
never jump together. -/
lemma split_of {x a : ClockField} (xm : ∀ p, Monotone (x p)) (a0 : ∀ p, a p 0 = 0)
    (am : ∀ p, Monotone (a p)) (ac : ∀ p, IsRightContinuous (a p))
    (unit : ∀ p t, (x + a) p t ≤ leftLim ((x + a) p) t + 1)
    (nt : ∀ p q t, p ≠ q → leftLim ((x + a) p) t < (x + a) p t →
      ¬ leftLim ((x + a) q) t < (x + a) q t) :
    Clean a ∧ ∀ p q v, leftLim (x p) v < x p v → ¬ leftLim (a q) v < a q v := by
  have la : ∀ p t, leftLim ((x + a) p) t = leftLim (x p) t + leftLim (a p) t :=
    fun p t => left_add (xm p) (am p) t
  have xl : ∀ p t, leftLim (x p) t ≤ x p t := fun p t => (xm p).leftLim_le le_rfl
  have al : ∀ p t, leftLim (a p) t ≤ a p t := fun p t => (am p).leftLim_le le_rfl
  have val : ∀ p t, (x + a) p t = x p t + a p t := fun _ _ => rfl
  have up : ∀ p t, leftLim (a p) t < a p t → leftLim ((x + a) p) t < (x + a) p t := by
    intro p t g
    rw [la, val]
    have := xl p t
    omega
  have upx : ∀ p t, leftLim (x p) t < x p t → leftLim ((x + a) p) t < (x + a) p t := by
    intro p t g
    rw [la, val]
    have := al p t
    omega
  refine ⟨clean_of a0 am ac (fun p t => ?_) (fun p q t hpq jp jq => ?_), fun p q v jx ja => ?_⟩
  · have := unit p t
    rw [la, val] at this
    have := xl p t
    omega
  · exact nt p q t hpq (up p t jp) (up q t jq)
  · by_cases hpq : p = q
    · subst hpq
      have := unit p v
      rw [la, val] at this
      omega
    · exact nt p q v hpq (upx p v jx) (up q v ja)

/-- Almost surely the field, the added launches and their sum are clean, and
no added launch is at the time of a launch of the field. -/
theorem added_merged (h : MarkedClocks α P N B) (h' : MarkedClocks α P' N' B') (lam : Time)
    {O : Finset Observation} (hO : Proper O) :
    ∀ᵐ z ∂(P.prod P'),
      Clean (fieldOf (N z.1) (B z.1)) ∧ Clean (added lam O (fieldOf (N' z.2) (B' z.2))) ∧
      Clean (fieldOf (N z.1) (B z.1) + added lam O (fieldOf (N' z.2) (B' z.2))) ∧
      ∀ p q v, leftLim (fieldOf (N z.1) (B z.1) p) v < fieldOf (N z.1) (B z.1) p v →
        ¬ leftLim (added lam O (fieldOf (N' z.2) (B' z.2)) q) v <
          added lam O (fieldOf (N' z.2) (B' z.2)) q v := by
  have null := added_null h h' lam hO bad_meas (bad_null h)
  have r1 : ∀ᵐ z ∂(P.prod P'), regular (N z.1) :=
    Measure.quasiMeasurePreserving_fst.ae (regular_ae h.1)
  have r2 : ∀ᵐ z ∂(P.prod P'), regular (N' z.2) :=
    Measure.quasiMeasurePreserving_snd.ae (regular_ae h'.1)
  filter_upwards [r1, r2, measure_eq_zero_iff_ae_notMem.mp null] with z hn hn' hb
  have cx := clean_field hn (B z.1)
  have cy := clean_field hn' (B' z.2)
  set x := fieldOf (N z.1) (B z.1)
  set y := fieldOf (N' z.2) (B' z.2)
  have hx : ∀ p, x p 0 = 0 ∧ Monotone (x p) := fun p => ⟨(cx.2 p.2 p.1).1, (cx.2 p.2 p.1).2.1⟩
  have hy : ∀ p, y p 0 = 0 ∧ Monotone (y p) := fun p => ⟨(cy.2 p.2 p.1).1, (cy.2 p.2 p.1).2.1⟩
  have px := added_paths hO lam hx hy
  have pa : ∀ p, added lam O y p 0 = 0 ∧ Monotone (added lam O y p) := fun p =>
    ⟨by simp [added, elapsed_zero, (hy p).1],
      fun _ _ hab => (hy p).2 (mul_le_mul_right (elapsed_mono hO p hab) lam)⟩
  have ar : ∀ p, IsRightContinuous (added lam O y p) := fun p =>
    added_right hO lam (cy.2 p.2 p.1).2.2.1.isRightContinuous
  have hb1 : ∀ p (T : ℕ), x + added lam O y ∉ Twice p T := fun p T hc =>
    hb (Or.inl (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨T, hc⟩⟩))
  have hb2 : ∀ p q, p ≠ q → ∀ T : ℕ, x + added lam O y ∉ Tie p q T := fun p q hpq T hc =>
    hb (Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hpq,
      Set.mem_iUnion.mpr ⟨T, hc⟩⟩⟩⟩))
  have unit : ∀ p t, (x + added lam O y) p t ≤ leftLim ((x + added lam O y) p) t + 1 :=
    fun p t => unit_of_twice (px p).2 (hb1 p) t
  have nt : ∀ p q t, p ≠ q → leftLim ((x + added lam O y) p) t < (x + added lam O y) p t →
      ¬ leftLim ((x + added lam O y) q) t < (x + added lam O y) q t :=
    fun p q t hpq => apart_of_tie (px p).2 (px q).2 (hb2 p q hpq) t
  obtain ⟨ca, ap⟩ := split_of (fun p => (hx p).2) (fun p => (pa p).1) (fun p => (pa p).2) ar
    unit nt
  refine ⟨cx, ca, clean_of (fun p => (px p).1) (fun p => (px p).2) (fun p u => ?_) unit nt, ap⟩
  exact ((cx.2 p.2 p.1).2.2.1.isRightContinuous u).add (ar p u)

end TetrominoDeposition.Cell.Extra
