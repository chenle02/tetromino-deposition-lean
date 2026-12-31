/-
Le Chen. The join J6: one event of the given clocks for all rounded cuts. Off it, at each
rounded cut, the given half has a second half with the estimates of S1 before and after new
clocks, at all but a few radii. The same second half avoids one more bad set, counted once.
Book, Chapter 16. A lemma of the proof of P:tt-many, not a statement.
-/
module

public import TetrominoDeposition.Exchange.OptionsBadCut
public import TetrominoDeposition.Exchange.OptionsFilmPremise
public import TetrominoDeposition.Exchange.OptionsMove
public import TetrominoDeposition.Exchange.CommonSlab

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Exchange

open Cell (AxisZ Copies)
open Cell.Chord (Film frames flags)
open Shells
open Shells.Variables

/-- Seen from the cut (t,x) the system Y has a partner for which the tests of S1 at the radius
with index j hold, and the pair is in the good set G. -/
def Sound (U : Readers) (G : Set Copies) (r Z D : ℝ) (j : ℕ) (t : ℝ) (x : ℤ) (Y : AxisZ) : Prop :=
  ∃ Y₀ z, RegularAxis Y₀ ∧ SeenFrom t x Y₀ Y ∧ (Y₀,z) ∈ G ∧ (Y₀,z) ∈ good U r Z D j

open scoped Classical in
/-- I is the set of rounded cuts, at most n^A of them. The system Y has the given clocks on the
slab [0,H], as in `FailureSupply`. The cuts and the boxes are in its coordinates; the boxes are
functions of the cut and the radius alone. The set T₀ is counted once. R is any almost sure
property of a system, for the steps that follow. The new clocks are drawn on films, where no
measurability of G is needed. -/
def RoundedSupply.{u} : Prop :=
  ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Graphical.Counts) (B : Ω → Cell.Bits) (ρ : Measure Film) [IsProbabilityMeasure ρ],
    MarkedClocks α P N B → MarkedClocks α ρ frames flags →
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    ∀ (b : ℝ → ℝ) (U : Readers) (G : ℝ → Set Copies) (r d e : ℝ), 0 < r → 0 < d → d < e →
      LocalTests b (μ.prod μ) U → Exponential (μ.prod μ) U → Frequency (μ.prod μ) U r d e →
      (∀ D, 1 ≤ D → ∀ᵐ w ∂(ρ.prod ρ).prod (ρ.prod ρ), (axis w.1,axis w.2) ∈ G D) →
      ∀ p η A : ℝ, 0 < p → p < 1 → 0 < η → 0 ≤ A → ∃ Z₀ K : ℝ, 1 ≤ Z₀ ∧ 0 ≤ K ∧
        ∀ᶠ n : ℕ in atTop, ∀ Z, Z₀ ≤ Z → ∀ D, 1 ≤ D →
          ∀ (I : Finset (ℝ × ℤ)) (lo hi : ℝ × ℤ → ℕ → ℝ) (F : ℝ × ℤ → ℕ → Set ℤ)
            (T₀ : Set AxisZ) (R : AxisZ → Prop) (H : ℝ),
            (∀ᵐ x ∂ρ.prod ρ, R (axis x)) → 0 ≤ H → (I.card : ℝ) ≤ (n:ℝ)^A →
            (∀ i j, lo i j ≤ hi i j) →
            ∃ E : Set Ω, MeasurableSet E ∧
              P E ≤ 2 * (μ T₀ + ENNReal.ofReal (K * (n:ℝ)^(-(1:ℝ)))) ∧
              ∀ ω ∉ E, ∀ i ∈ I, ∃ Y : AxisZ,
                Shifted (N ω) (B ω) H.toNNReal Y ∧ RegularAxis Y ∧ R Y ∧ Y ∉ T₀ ∧
                (((indices d e n).filter fun j => ¬ (Sound U (G D) r Z D j i.1 i.2 Y ∧
                  (ρ.prod ρ) {y | ¬ Sound U (G D) r Z D j i.1 i.2
                    (fillBox (lo i j) (hi i j) (F i j) Y (axis y))} ≤ ENNReal.ofReal p)).card : ℝ) ≤
                  η * ((indices d e n).card : ℝ)

end TetrominoDeposition.Exchange
