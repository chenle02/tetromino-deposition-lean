/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ApplyTrimPrice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable {J : Ω → Film} {Φ : Catalogue → ℝ} {X : FilmL ρ}
  {K : Catalogue → Catalogue → Catalogue} {L' : Film × Film → Film}
  (hc : MarkedClocks α ρ frames flags)

lemma RecordModel.slot (hp : RecordModel P ρ J D Φ X)
    (hl : (n:Time)*l = s) (hk : k < n) (t : Time) (B : ℝ) :
    RecordModel P ρ J D (clippedChild P D Φ t s ((k:Time)*l) l B)
      (slotChild hc t l B n k X) := by
  rw [← hl,← sub_times hk l]
  exact hp.center hc _ _ _ _ _

lemma RecordModel.slot_energy (hp : RecordModel P ρ J D Φ X)
    (hb : 0 ≤ B)
    (hf : freshEnergy P D Φ (t+(k:Time)*l) l ≤ D₀*π*B^2) (n : ℕ) :
    ‖slotChild hc t l B n k X‖^2 ≤ D₀*π*B^2 :=
  (centered_small hc _ _ _ _ hb X).trans (hp.energy_cap hc _ hf)

include hc in
lemma RecordModel.slot_small (hp : RecordModel P ρ J D Φ X)
    (hl : (n:Time)*l = s) (hk : k < n) (t : Time) (hb : 0 ≤ B)
    (W L : ℕ) :
    let h := (k:Time)*l
    let Z := clippedChild P D Φ t s h l B
    let V := averageSlide Z (t+h) l W L ∘ D
    MemLp (Z ∘ D) 2 P ∧ MemLp V 2 P ∧
      (∀ᵐ ω ∂P, |(Z ∘ D) ω| ≤ 2*B ∧ |V ω| ≤ 2*B) := by
  intro h Z V
  have hz := hp.slot hc hl hk t B
  have ha := clip_uniform P D Φ t s h l hb
  exact ⟨hz.mem,hz.average_two hc (t+h) l W L,Eventually.of_forall fun ω =>
    ⟨ha (D ω),slide_bound ha _ _ _ _ (D ω)⟩⟩

end Chord

end TetrominoDeposition.Cell
