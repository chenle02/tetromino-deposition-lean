/-
Recover the event of ordered hits from arbitrarily fine regular grids.
The grid tests are measurable even on exceptional count records.
-/
module

public import TetrominoDeposition.Graphical.Ordered
public import TetrominoDeposition.Graphical.Arrivals

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}
  {s t u r : Time} {a : ℤ} {i m : ℕ} {ω : Ω}

lemma locate (hs : s < u) (hu : u ≤ tick s r m) :
    ∃ i < m, tick s r i < u ∧ u ≤ tick s r (i+1) := by
  have hex : ∃ j, u ≤ tick s r j := ⟨m, hu⟩
  have hj := Nat.find_spec hex
  have hm := Nat.find_min' hex hu
  cases he : Nat.find hex with
  | zero =>
    rw [he, tick_zero] at hj
    exact (hs.not_ge hj).elim
  | succ i =>
    have hmin := Nat.find_min hex (show i < Nat.find hex by rw [he]; exact Nat.lt_succ_self i)
    rw [he] at hm hj
    exact ⟨i, hm, lt_of_not_ge hmin, hj⟩

omit [MeasurableSpace Ω] in
lemma occupied_iff (h : regular (N ω)) :
    ω ∈ occupied N s r (a,i) ↔ ∃ u ∈ Ioc (tick s r i) (tick s r (i+1)), ring (N ω) a u := by
  change N ω a (tick s r (i+1)) - N ω a (tick s r i) ≠ 0 ↔ _
  rw [← Nat.pos_iff_ne_zero, Nat.sub_pos_iff_lt]
  constructor
  · intro hi
    exact ⟨_, ⟨before_arrival h hi le_rfl, arrival_horizon _ _ _ _⟩, (arrival_spec h hi).1⟩
  · rintro ⟨u, ⟨hl, hu⟩, hr⟩
    have hm := (h a).2.1
    exact ((hm.le_leftLim hl).trans_lt hr.2).trans_le (hm hu)

/-- A mesh-independent upper bound passes to the event of eventual success.
The event itself need only agree almost everywhere with the measurable tests. -/
lemma limit_bound [IsProbabilityMeasure P] (E : Set Ω) (B : ℕ → Set Ω) (b : ℝ)
    (hm : ∀ m, MeasurableSet (B m)) (hb : ∀ m, 0 < m → P.real (B m) ≤ b)
    (he : ∀ᵐ ω ∂P, ω ∈ E ↔ ∀ᶠ m in atTop, ω ∈ B m) :
    NullMeasurableSet E P ∧ P.real E ≤ b := by
  let K (k : ℕ) := ⋂ m ≥ k, B m
  have mono : Monotone K := by
    intro k l h ω hω
    exact mem_iInter₂.mpr fun m hm => mem_iInter₂.mp hω m (h.trans hm)
  have eq : E =ᵐ[P] ⋃ k, K k := by
    filter_upwards [he] with ω hw
    simpa only [K, mem_iUnion, mem_iInter, eventually_atTop] using hw
  have hmeas : MeasurableSet (⋃ k, K k) :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => hm _
  refine ⟨hmeas.nullMeasurableSet.congr eq.symm, ?_⟩
  rw [measureReal_congr eq, measureReal_def, mono.measure_iUnion]
  have hb₀ := measureReal_nonneg.trans (hb 1 Nat.zero_lt_one)
  apply ENNReal.toReal_le_of_le_ofReal hb₀
  refine iSup_le fun k => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb₀).mpr ?_
  exact (measureReal_mono (show K k ⊆ B (k+1) from fun _ h =>
    mem_iInter₂.mp h _ (Nat.le_succ k))).trans (hb _ (Nat.succ_pos _))

def mesh (s t : Time) (m : ℕ) := (t-s) / m

lemma mesh_small (s t : Time) : Tendsto (mesh s t) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat _

lemma tick_end (hst : s ≤ t) (hm : 0 < m) : tick s (mesh s t m) m = t := by
  rw [tick, mesh, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'), add_tsub_cancel_of_le hst]

theorem grid_bound [IsProbabilityMeasure P] (h : Clocks P N) (hst : s ≤ t)
    (J C : Finset ℤ) (k : ℕ) (x : ℤ) (E : Set Ω)
    (he : ∀ ω, regular (N ω) →
      (ω ∈ E ↔ ∀ᶠ m in atTop, ω ∈ ordered N s (mesh s t m) J C k x m)) :
    NullMeasurableSet E P ∧
      P.real E ≤ (J.card * C.card * ((t : ℝ) - s))^k / k.factorial := by
  refine limit_bound E (fun m => ordered N s (mesh s t m) J C k x m) _
    (fun _ => measurable_ordered h _ _ _ _ _ _ _) (fun m hm => ?_)
    ((regular_ae h).mono he)
  have bound := ordered_bound h s (mesh s t m) J C k x m
  rw [mesh, NNReal.coe_div, NNReal.coe_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'),
    NNReal.coe_sub hst] at bound
  exact bound

end TetrominoDeposition.Graphical
