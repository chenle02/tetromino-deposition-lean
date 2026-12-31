/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Clock model and
the estimates required on one line. Adapted from Shells, Diameter.Data, Joint, TallyBase and
Interior.Hypotheses, InteriorLine, SlabCost.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofEvents
public import TetrominoDeposition.Sh.UprightDiameter.PartsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

universe u

/-- A pair of samples and the line estimates on it. The proof uses
only the cutting and search parts of the S0 supplier boundary. -/
structure Data (Ω : Type u) [MeasurableSpace Ω] where
  law : Measure Ω
  prob : IsProbabilityMeasure law
  read : Ω → AxisZ
  meas : Measurable read
  vel : ℝ → ℝ
  S : Scales
  physical : S.Physical vel
  clocks : ClockLaw (law.map read)
  bins : Sh.Upright.Priced.Bins law read S (vel 0)
  support : ∀ᵐ ω ∂law, RegularAxis (read ω) ∧ FiniteSearch (read ω)
  cut : ∀ X, RegularAxis X → Cutting X

namespace Data

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)

attribute [instance] prob

abbrev v : ℝ := D.vel 0
abbrev μ := D.law.map D.read
abbrev B : ℝ → ℝ := D.S.B
abbrev W : ℝ → ℝ := D.S.W

instance : IsProbabilityMeasure D.μ := (Measure.isProbabilityMeasure_map_iff D.meas.aemeasurable).mpr inferInstance

lemma transport {E : Set AxisZ} (h : MeasurableSet E) :
    D.μ.real E = D.law.real {ω | D.read ω ∈ E} :=
  congrArg ENNReal.toReal (Measure.map_apply D.meas h)

variable {Z : Type} [MeasurableSpace Z] {c : ℝ} {E : Z → AxisZ → Prop}

lemma uniform (he : Joint E) (hc : 0 ≤ c)
    (h : ∀ z, D.law.real {ω | E z (D.read ω)} ≤ c) : Uniform D.μ c E := by
  obtain ⟨A,hA,ha⟩ := he
  have hu (z : Z) : D.μ.real {X | (z,X) ∈ A} ≤ c := by
    have hm : MeasurableSet {X | (z,X) ∈ A} := hA.preimage measurable_prodMk_left
    rw [D.transport hm]
    refine le_trans ?_ (h z)
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [D.support] with ω hω
    exact (ha (D.read ω) hω.1 hω.2 z).mp
  exact ⟨A,hA,ha,hu,fun ν _ => joint_product hA hc hu ν⟩

end Data

variable {Ω : Type*} [MeasurableSpace Ω]

section Tally

variable {ι : Type} (I : Finset ι) (E : ι → Set AxisZ)

lemma Data.tally_expect (D : Data Ω) (he : ∀ i ∈ I, MeasurableSet (E i)) :
    Integrable (fun ω => tallyCount I E (D.read ω)) D.law ∧
    (∫ ω, tallyCount I E (D.read ω) ∂D.law) = ∑ i ∈ I, D.μ.real (E i) := by
  have hi (i) (h : i ∈ I) : Integrable
      (fun ω => (E i).indicator (fun _ => (1:ℝ)) (D.read ω)) D.law :=
    (integrable_const (1:ℝ)).indicator (D.meas (he i h))
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold tallyCount
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i h => ?_
  rw [D.transport (he i h)]
  exact integral_indicator_one (D.meas (he i h))

end Tally

def Quiet (D : Data Ω) : Prop :=
  ∀ t : ℝ, ∀ᵐ ω ∂D.law, ∀ z : Cell.Tag, ¬ Launch (D.read ω) t z

def CenteredLayers (μ : Measure AxisZ) (S : Scales) (K : ℝ) : Prop :=
  ∀ ρ δ : ℝ, 0 < ρ → 0 < δ →
    ∀ᶠ M : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      ∀ a : ℝ, ∀ y : ℤ, ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ,
        (∀ i, (ends i).1 ∈ siteWindow y (K*S.W T) ∧ (ends i).2 ∈ siteWindow y (K*S.W T)) →
        Uniform μ δ (Wide a T ((M:ℝ)^(-(1:ℝ)/2)*S.B T) (ρ*S.W T) (.pairs ends))

abbrev RangeCost := Sh.Upright.Portions
abbrev BoxCrossing := BarBand.BoxCrossing
abbrev Crossing := BarBand.Crossing
abbrev Light := BarBand.Light

/-- Use the ordinary lemma at cutoff t/8, for all pairs simultaneously.
The path is tested against its own endpoints, with no interior box. -/
def PairControl (P : Measure Ω) (f : Ω → AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ δ : ℝ, 0 < δ → ∃ D : ℝ, 1 ≤ D ∧
    ∀ᶠ t : ℝ in Filter.atTop, ∀ a : ℝ, ∀ y : ℤ,
      P.real {ω | ∃ p, Own a t y (K*S.W t) (S.B t) (f ω) p ∧
        ¬ RangeCost S v (t/8) D p} ≤ δ

/-- Both estimates of P:tt-cost on the original slab. Only the
upper estimate requires a cone and a lower bound on the duration. -/
def CostComparison (S : Scales) (v : ℝ) (F : Shape) (ε C : ℝ) (k : ℕ)
    (a T y u : ℝ) (X : AxisZ) : Prop :=
  ∀ c d, IsLayer none c → IsLayer none d →
    a ≤ time c → time d ≤ a+T → time c < time d →
    ∀ i j : ℤ,
      let h := time d - time c
      let z := (j:ℝ) - i
      let A := allowance S T y u h i j
      (∀ p, Endpoints X none c d i j p →
        (1-ε) * F.Φ h z - C * S.errB h * A^k ≤ p.bandCost v) ∧
      (|z| ≤ F.q * h → C * A^k ≤ h → ∃ p, Endpoints X none c d i j p ∧
        p.bandCost v ≤ (1+ε) * F.Φ h z + C * S.errB h * A^k)

def Costs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (S : Scales) (v : ℝ → ℝ) : Prop :=
  ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ ε : ℝ, ε ∈ Ioo (0:ℝ) (1/4) →
    ∃ (F : Shape) (C : ℝ) (k : ℕ), F.Valid S v B₀ ∧ 1 ≤ C ∧ 1 ≤ k ∧
      ∀ T : ℝ, S.t₀ ≤ T → ∀ a : ℝ, ∀ y : ℤ, ∀ u : ℝ, 1 ≤ u →
        P.real {ω | ¬ CostComparison S (v 0) F ε C k a T y u (f ω)} ≤ C * Real.exp (-u)

end TetrominoDeposition.Shells.Interior.BarIn
