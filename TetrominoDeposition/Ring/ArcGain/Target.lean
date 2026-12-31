/-
Le Chen. The gain with endpoint prices (row 4, unit 4G): splitting the two arcs raises the
expected priced maximum by c_K A, averaged over the exterior. Book, Chapter 17 (L:rc-gain, its
proof).
-/
module

public import TetrominoDeposition.Ring.ExteriorModel.Target

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring

open Graphical Confined Lift Crossing Exterior TwoChances ExteriorModel

namespace ArcGain

/-- The priced maximum Y = max over paths of f x + R + g y, written as the
least level that is not won. -/
def top {L : ℕ} (f g : Surface (2*L)) (u : List (Letter (2*L))) : ℝ :=
  sInf {s : ℝ | ¬ wins none f g s u}

/-- The counts of the record after time t, restarted at zero. -/
def shiftCounts (t : Time) (n : Counts) : Counts :=
  fun i s => n i (t + s) - n i t

/-- The bits of the record after time t: line i continues at its ordinal n i t. -/
def shiftBits (t : Time) (n : Counts) (k : Cell.Bits) : Cell.Bits :=
  fun p => k (p.1, n p.1 t + p.2)

end ArcGain

open ArcGain

/-- 4G · ArcGain (L:rc-gain). Line inputs of 4D (L:rc-box, line shortfall, L:rc-join at D = 1) and
the strict upper ratio of 4C. Given the price factor Kp ≥ 1 choose c > 0, the integer d and
the width cutoff L₀ before the model. For L ≥ L₀, a match T ≥ t₀ with B(T)² = L, A = √L, h =
T/d, m = ⌈(A/B(h))^{3/2}⌉ and r = m h ≤ T, every start t of the window (t, t+r] (the record
restarted at t) and any two prices with values in [−Kp A, 0]: on two independent copies
(exterior from the first, interior from the second, as in 4D2), the priced maxima of the split
and duplicated paired words are integrable, the duplicated mean is that of the duplicated word
of one record, and the means differ by at least c A. -/
def ArcGainBound.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a b R : ℝ), Box.firstRatios B t₀ a R →
    a < b → b < 1/2 → (∀ s t, t₀ ≤ s → s ≤ t → B t / B s ≤ R * (t/s)^b) →
    ∀ (Ap cp : ℝ), 0 < Ap → 0 < cp →
    ∀ (δ t₁ : ℝ) (p : ℝ → ℝ), 0 < δ → (∀ D, 1 ≤ D → 0 < p D) →
    ∀ Cj pj : ℝ, 0 < Cj → 0 < pj →
    ∀ Kp : ℝ, 1 ≤ Kp →
    ∃ (c : ℝ) (d L₀ : ℕ), 0 < c ∧ 1 ≤ d ∧ 6 ≤ L₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (K : Ω → Cell.Bits), MarkedClocks α P N K →
        let v := Cell.velocity P N (Cell.marks ∘ K) 0
        Box.fullPenalty P N K v B t₀ Ap cp → Box.lineShortfall P N K v B δ t₁ p →
        Box.fullJoin P N K v B 1 Cj pj →
        ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L : ℝ) →
          let A := Real.sqrt (L : ℝ)
          let h := T / d
          let m := ⌈(A / B h) ^ (3/2 : ℝ)⌉₊
          let r : Time := Real.toNNReal (m * h)
          (r : ℝ) ≤ T ∧
          ∀ t : Time,
          let Nt := fun ω => shiftCounts t (N ω)
          let Kt := fun ω => shiftBits t (N ω) (K ω)
          let D := fun ω => launches L r (Nt ω) (Kt ω)
          let pw := fun (e : Bool) (q : Ω × Ω) =>
            paired (D q.1) r (Nt q.2) (bitsOf e) (rowsFor (2*L) e (Kt q.2))
          ∀ f g : Surface (2*L), (∀ z, f z ∈ Icc (-(Kp * A)) 0) →
            (∀ z, g z ∈ Icc (-(Kp * A)) 0) →
            (∀ e : Bool, Integrable (fun q => top f g (pw e q)) (P.prod P)) ∧
            ∫ q, top f g (pw false q) ∂(P.prod P) =
              ∫ ω, top f g (doubled (word L (Nt ω) (Kt ω) r)) ∂P ∧
            c * A ≤ (∫ q, top f g (pw true q) ∂(P.prod P)) -
              ∫ q, top f g (pw false q) ∂(P.prod P)

end TetrominoDeposition.Ring
