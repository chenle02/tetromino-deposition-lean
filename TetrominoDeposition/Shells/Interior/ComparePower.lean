/-
Le Chen. Bound finite disjoint certificates by one path in each position. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Interior.Transfers
public import TetrominoDeposition.Shells.Selected.PatchLimit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)

open Cell (Certificate Succeeds Accepts Separate)
open scoped ENNReal

variable {ι : Type} [Fintype ι] {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure AxisZ} {f : Ω → AxisZ}

abbrev Indicators (ι : Type) := ι → Bool
abbrev Requirement (ι : Type) := Certificate (fun _ : ι => Bool)

def commonTest (A : Set (Fin k → Requirement ι)) (g : AxisZ → Indicators ι) : Set AxisZ :=
  {X | Succeeds true A (fun _ => g X)}

lemma common_meas (A : Set (Fin k → Requirement ι)) {g : AxisZ → Indicators ι}
    (hg : Measurable g) : MeasurableSet (commonTest A g) :=
  (Set.to_countable {x : Indicators ι | Succeeds true A (fun _ => x)}).measurableSet.preimage hg

lemma compare_power (hc : Cell.CertificateComparison) (hf : MeasurePreserving f P μ)
    {g : AxisZ → Indicators ι} (hg : Measurable g)
    {ρ : ι → Measure Bool} [∀ i, IsProbabilityMeasure (ρ i)]
    (hp : μ.map g = Measure.pi ρ)
    {A : Set (Fin k → Requirement ι)} (hs : ∀ c ∈ A, Separate c)
    {B : Set AxisZ} (hb : MeasurableSet B)
    (ht : ∀ᵐ ω ∂P, ∀ c ∈ A, ∀ i, Accepts true (c i) (g (f ω)) → f ω ∈ B) :
    μ (commonTest A g) ≤ (μ B)^k := by
  let E := {x : Indicators ι | Succeeds true A (fun _ => x)}
  let F := {x : Indicators ι | ∃ c ∈ A, ∃ i, Accepts true (c i) x}
  have he : Measure.pi ρ E = μ (commonTest A g) := by
    rw [← hp,Measure.map_apply hg (Set.to_countable E).measurableSet]
    rfl
  have hF : Measure.pi ρ F ≤ μ B := by
    have hm := (Set.to_countable F).measurableSet
    rw [← hp,Measure.map_apply hg hm,← hf.measure_preimage (hg hm).nullMeasurableSet,
      ← hf.measure_preimage hb.nullMeasurableSet]
    apply measure_mono_ae
    filter_upwards [ht] with ω hω hw
    obtain ⟨c,h,c',hx⟩ := hw
    exact hω c h c' hx
  have h := (hc ι (Fin k) (fun _ => Bool) ρ true A hs).2.2 F
    (fun c h i x hx => ⟨c,h,i,hx⟩)
  rw [Fintype.card_fin] at h
  rw [← he]
  exact h.trans (pow_le_pow_left₀ bot_le hF k)

end TetrominoDeposition.Shells.Interior
