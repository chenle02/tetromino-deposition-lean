/-
Le Chen. At all but a small fraction of the radii the system filled in the box
of that radius passes the tests of S1. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsBands
public import TetrominoDeposition.Exchange.OptionsBandCount
public import TetrominoDeposition.Exchange.OptionsFresh

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Exchange

open Cell (Copies AxisZ)
open Shells
open Shells.Variables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Graphical.Counts} {B : Ω → Cell.Bits}

open scoped Classical in
/-- The boxes are any functions of the radius, chosen after Z₀ and K. -/
theorem filled_count (h : MarkedClocks α P N B) {b : ℝ → ℝ} {U : Readers} {r d e : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hde : d < e) :
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    LocalTests b (μ.prod μ) U → Exponential (μ.prod μ) U →
    ∀ ε J : ℝ, 0 < ε → 0 < J → ∃ Z₀ K : ℝ, 1 ≤ Z₀ ∧ 0 < K ∧ ∀ᶠ n : ℝ in atTop,
      ∀ Z, Z₀ ≤ Z → ∀ D, 1 ≤ D → ∀ (lo hi : ℕ → ℝ) (F : ℕ → Set ℤ),
        let R := indices d e n
        ((μ.prod μ).prod μ).real {w | ε * (R.card : ℝ) <
          ((R.filter fun j => filled (lo j) (hi j) (F j) w ∉ good U r Z D j).card : ℝ)} ≤
        K * n ^ (-J) := by
  intro Q μ hl he ε J hε hJ
  have : IsProbabilityMeasure Q := stored_probability h
  obtain ⟨C,c,hC,hc,ht⟩ := filled_tail h he
  obtain ⟨Z₀,K,hZ,hK,hn⟩ := bandCountSupply C c r d e ε J hC hc hr hd hde hε hJ
  refine ⟨Z₀,K,hZ,hK,?_⟩
  filter_upwards [hn] with n hn Z hz D hD lo hi F R
  have hv := hn (Copies × AxisZ) ((μ.prod μ).prod μ)
    (fun I j w => value U D I j (filled (lo j) (hi j) (F j) w))
    (fun I j => (hl.read D hD I j).comp (filled_law h _ _ _).measurable)
    (filled_independent h (hl.measurable D hD) lo hi F)
    (fun I j y hy => ht D hD (hl.read D hD) _ _ _ I j y hy) Z hz
  have e (w : Copies × AxisZ) (j : ℕ) : filled (lo j) (hi j) (F j) w ∉ good U r Z D j ↔
      ∃ I, allowance r Z I j < value U D I j (filled (lo j) (hi j) (F j) w) := by
    simp only [good,test,Set.mem_ofPred_eq,not_forall,not_le]
  simp only [e]
  exact hv

open scoped Classical in
/-- Given the original system X, a radius is bad when the filled system, paired with a third
one, fails the tests of S1 with probability above p under the fresh clocks. Outside an event
of small probability at most a fraction η of the radii is bad. -/
theorem filled_fresh (h : MarkedClocks α P N B) {b : ℝ → ℝ} {U : Readers} {r d e : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hde : d < e) :
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    LocalTests b (μ.prod μ) U → Exponential (μ.prod μ) U →
    ∀ p η J : ℝ, 0 < p → 0 < η → 0 < J → ∃ Z₀ K : ℝ, 1 ≤ Z₀ ∧ 0 < K ∧ ∀ᶠ n : ℝ in atTop,
      ∀ Z, Z₀ ≤ Z → ∀ D, 1 ≤ D → ∀ (lo hi : ℕ → ℝ) (F : ℕ → Set ℤ),
        let R := indices d e n
        μ.real {X | η * (R.card : ℝ) < ((R.filter fun j => p < (μ.prod μ).real
          {w | (fillBox (lo j) (hi j) (F j) X w.1,w.2) ∉ good U r Z D j}).card : ℝ)} ≤
        K * n ^ (-J) := by
  intro Q μ hl he p η J hp hη hJ
  have : IsProbabilityMeasure Q := stored_probability h
  obtain ⟨Z₀,K,hZ,hK,hn⟩ := filled_count h hr hd hde hl he (p*η/2) J (by positivity) hJ
  refine ⟨Z₀,2/(p*η)*K,hZ,by positivity,?_⟩
  filter_upwards [hn] with n hn Z hz D hD lo hi F R
  let E : ℕ → Set (AxisZ × (AxisZ × AxisZ)) := fun j =>
    {z | (fillBox (lo j) (hi j) (F j) z.1 z.2.1,z.2.2) ∉ good U r Z D j}
  have ha : MeasurePreserving (MeasurableEquiv.prodAssoc : (AxisZ × AxisZ) × AxisZ ≃ᵐ _)
      ((μ.prod μ).prod μ) (μ.prod (μ.prod μ)) := measurePreserving_prodAssoc μ μ μ
  have hE (j) : MeasurableSet (E j) := by
    have hg := (hl.split D hD r Z 1 j).2.2.2.1.compl
    have := (filled_law h (lo j) (hi j) (F j)).measurable hg
    exact (MeasurableEquiv.prodAssoc (α := AxisZ) (β := AxisZ) (γ := AxisZ)).symm.measurable this
  have hf := freshCountSupply AxisZ (AxisZ × AxisZ) μ (μ.prod μ) R E hE p η hp hη
  refine hf.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (le_of_eq ?_) (hn Z hz D hD lo hi F)
  have e := (congrArg ENNReal.toReal (ha.measure_preimage_equiv
    {z | p*η/2 * (R.card : ℝ) < ((R.filter fun j => z ∈ E j).card : ℝ)})).symm
  have hs : (MeasurableEquiv.prodAssoc : (AxisZ × AxisZ) × AxisZ ≃ᵐ _) ⁻¹'
      {z | p*η/2 * (R.card : ℝ) < ((R.filter fun j => z ∈ E j).card : ℝ)} =
      {w | p*η/2 * (R.card : ℝ) <
        ((R.filter fun j => filled (lo j) (hi j) (F j) w ∉ good U r Z D j).card : ℝ)} := by
    ext w
    have hc : (R.filter fun j => MeasurableEquiv.prodAssoc w ∈ E j) =
        R.filter fun j => filled (lo j) (hi j) (F j) w ∉ good U r Z D j := by
      ext j
      rw [Finset.mem_filter,Finset.mem_filter]
      rfl
    change _ < ((R.filter fun j => MeasurableEquiv.prodAssoc w ∈ E j).card : ℝ) ↔ _
    rw [hc]
    rfl
  rw [hs] at e
  unfold Measure.real
  convert e

end TetrominoDeposition.Exchange
