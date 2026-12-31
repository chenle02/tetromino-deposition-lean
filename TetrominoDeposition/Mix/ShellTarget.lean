/-
Le Chen. Statement only: L:mix-shell (E:mix-57 and E:mix-58, one variable
for each shell after every exchange) and L:mix-nesting (E:mix-59, comparison between scales),
with constants common to all fractions 0 < α ≤ 1. Ages are in sticky units, the records in
physical time. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CostTarget
public import TetrominoDeposition.Shells.Variables.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Cell (RecordZ AxisZ Copies Horizon)
open Shells (History Layer ZeroOption IsLayer Launch RegularAxis Endpoints time)
open Shells.Variables (Band side span inner left right radius sampled)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- lam attains φ at the speed qs. -/
def Supports (qs lam : ℝ) : Prop :=
  lam * qs - (X.speed lam - X.speed 0) = Shells.Dual.phi X.speed qs

/-- The sticky duration from the layer a to the layer b. -/
def ageBetween (a b : Layer) : ℝ := X.α * (time b - time a)

/-- The cost of a history in sticky units, as in `pathCost`. -/
def historyCost (p : History) : ℝ := pathCost X (ageBetween X p.first p.last) p.reward

/-! ### Exchanges and shells in sticky units -/

/-- The cylinder of time radius 2^l and spatial radius D A², with A below t₀. -/
def ageCylinder (A : ℝ → ℝ) (t₀ D : ℝ) (l : ℕ) : Horizon :=
  fun p => if |(p.1:ℝ)| ≤ D * A (max (radius l) t₀) ^ 2 then X.physical (radius l) else 0

/-- Exchange both clocks of the two fields in each cylinder of the list. -/
def ageAssign (A : ℝ → ℝ) (t₀ D : ℝ) (L : List ℕ) : Copies → Copies :=
  Cell.assignment (L.map (ageCylinder X A t₀ D))

/-- The increments of half a record in the shell I. -/
def ageCrop (I : Band) (x : RecordZ) : RecordZ := fun p t =>
  x p (X.physical (inner I) + min t (X.physical (span I))) - x p (X.physical (inner I))

/-- What the two fields show in the shell I. -/
def ageRead (I : Band) (z : Copies) : RecordZ × RecordZ :=
  (ageCrop X I (side I.1 z.1), ageCrop X I (side I.1 z.2))

/-- No launch at either end of the shell. -/
def ageClear (I : Band) (Y : AxisZ) : Prop :=
  ∀ z, ¬ Launch Y (left I / X.α) z ∧ ¬ Launch Y (right I / X.α) z

/-- The law of two independent fields. -/
def copiesLaw : Measure Copies :=
  let Q := X.law.map (Cell.stored X.N X.B)
  (Q.prod Q).prod (Q.prod Q)

/-- From the layer a to the later layer b within the shell I. -/
def InShell (I : Band) (a b : Layer) : Prop :=
  left I ≤ X.α * time a ∧ X.α * time b ≤ right I ∧ time a < time b

/-- E:mix-57 and E:mix-58 for the ordinary paths of one field in the shell I, with the budget u. The
book's Φ is `costShape X lam`, with lam a maximizing slope at the speed qs. -/
structure ShellBound (A : ℝ → ℝ) (t₀ qs lam ε C G : ℝ) (k : ℕ) (I : Band) (u : ℝ) (Y : AxisZ) :
    Prop where
  lower : ∀ p : History, p.Valid Y none → InShell X I p.first p.last →
    let h := ageBetween X p.first p.last
    (1 - ε) * costShape X lam h ((p.finish:ℝ) - p.start) -
      C * A (max h t₀) * costBudget A t₀ (span I) u 0 h p.start p.finish ^ k ≤ historyCost X p
  upper : ∀ a b, IsLayer none a → IsLayer none b → InShell X I a b → ∀ x y : ℤ,
    let h := ageBetween X a b
    let V := costBudget A t₀ (span I) u 0 h x y
    |(y:ℝ) - x| ≤ qs * h → C * V ^ k ≤ h → ∃ p, Endpoints Y none a b x y p ∧
      historyCost X p ≤ (1 + ε) * costShape X lam h ((y:ℝ) - x) + C * A (max h t₀) * V ^ k
  stay : ∀ a b, IsLayer none a → IsLayer none b → InShell X I a b → ∀ x : ℤ,
    ∃ p, Endpoints Y none a b x x p ∧ p.Confined none {x} ∧ historyCost X p ≤
      G * (ageBetween X a b + u + 4 * Real.log (2 + span I) + 4 * Real.log (2 + |(x:ℝ)|))

/-- The variables U_I(2^m) of L:mix-shell: they read the two fields in the shell I only, they are at
least 1 and do not decrease in m, no exchange up to the radius 2^m changes them, different shells
are independent, and the supremum over m has the tail F exp(-y). -/
structure ShellReaders (A : ℝ → ℝ) (t₀ D F : ℝ) (U : Band → ℕ → RecordZ × RecordZ → ℝ) :
    Prop where
  measurable : ∀ I m, Measurable (U I m)
  read : ∀ I, Measurable (ageRead X I)
  one_le : ∀ I m z, 1 ≤ U I m z
  mono : ∀ I z, Monotone fun m => U I m z
  invariant : ∀ I m l, l ≤ m → ∀ z,
    U I m (ageRead X I (Cell.exchangeAt (ageCylinder X A t₀ D l) z)) = U I m (ageRead X I z)
  independent : iIndepFun (fun I z m => U I m (ageRead X I z)) (copiesLaw X)
  tail : ∀ I y, 1 ≤ y →
    (copiesLaw X).real {z | ∃ m, y < U I m (ageRead X I z)} ≤ F * Real.exp (-y)

/-- For the pair z of fields: after every assignment, each field is regular with no launch at a
shell boundary, and the bounds hold in each shell with the budget U_I(2^m), for every m that is at
least all the radii exchanged. -/
def ShellsHold (A : ℝ → ℝ) (t₀ qs lam ε C G D : ℝ) (k : ℕ)
    (U : Band → ℕ → RecordZ × RecordZ → ℝ) (z : Copies) : Prop :=
  ∀ (L : List ℕ) (i : Bool), let Y := side i (ageAssign X A t₀ D L z)
    RegularAxis Y ∧ ∀ I, ageClear X I Y ∧ ∀ m, (∀ l ∈ L, l ≤ m) →
      ShellBound X A t₀ qs lam ε C G k I (U I m (ageRead X I z)) Y

/-! ### Nested scales -/

/-- The book's V_s at the radius r. -/
def shellAllowance (κ Z r s : ℝ) : ℝ := Z * max (s / r) (r / s) ^ κ

/-- The ages from a to b last at most W T and lie in [-W (T ∨ r), W (T ∨ r)]. -/
def InWindow (W T r : ℝ) (a b : Layer) : Prop :=
  -(W * max T r) ≤ X.α * time a ∧ X.α * time b ≤ W * max T r ∧ ageBetween X a b ≤ W * T

/-- E:mix-59 at the scale A of T for one field and every option at zero. The budget is v = V_T, and
N bounds the two ends in the last clause. In `lower`, ρ may be any bound for 1 + |x| / A² over the
sites of the path. In `far`, the path visits the two sites at a and b. -/
structure NestedBound (A qs lam ε M c γ W T r v N : ℝ) (k : ℕ) (Y : AxisZ) : Prop where
  lower : ∀ (o : ZeroOption) (p : History), p.Valid Y o → InWindow X W T r p.first p.last →
    ∀ ρ : ℝ, 1 ≤ ρ → p.Confined o {i | |(i:ℝ)| ≤ (ρ - 1) * A ^ 2} →
      let h := ageBetween X p.first p.last
      (1 - ε) * costShape X lam h ((p.finish:ℝ) - p.start) -
        M * A * (v + Real.log (2 + ρ)) ^ k * (max h 1 / T) ^ γ ≤ historyCost X p
  far : ∀ (o : ZeroOption) (p : History), p.Valid Y o → InWindow X W T r p.first p.last →
    ∀ a b, p.On o a → p.On o b →
      let ρ := 1 + |(p.site b:ℝ)| / A ^ 2
      M * (1 + |(p.site a:ℝ)| / A ^ 2) < ρ →
        c * ρ - M * v ^ k * (max (ageBetween X p.first p.last) 1 / T) ^ γ ≤ historyCost X p / A
  upper : ∀ (o : ZeroOption) (a b : Layer), IsLayer o a → IsLayer o b → InWindow X W T r a b →
    let h := ageBetween X a b
    T / W ≤ h → ∀ x y : ℤ, |(x:ℝ)| ≤ N → |(y:ℝ)| ≤ N → |(y:ℝ) - x| ≤ qs * h / 2 →
      let ρ := 1 + max |(x:ℝ)| |(y:ℝ)| / A ^ 2
      ∃ p, Endpoints Y o a b x y p ∧ historyCost X p ≤
        (1 + ε) * costShape X lam h ((y:ℝ) - x) + M * A * (v + Real.log (2 + ρ)) ^ k

end OneDiagram

/-- **L:mix-shell**, E:mix-57 and E:mix-58. The first age t₀ and the price G of a stay come first,
then the accuracy ε with the exponent k and the age r₀, then the cutoff age rs with the constants C
and F. They serve all shells, all cylinder factors D and all fractions. "Almost every" is for four
independent samples of the clocks, two halves for each of the two fields. -/
def UniformShell.{v} : Prop :=
  ∃ t₀ G : ℝ, 1 ≤ t₀ ∧ 1 ≤ G ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∃ (k : ℕ) (r₀ : ℝ), 1 ≤ k ∧ t₀ ≤ r₀ ∧
    ∀ rs : ℝ, r₀ ≤ rs → ∃ C F : ℝ, 1 ≤ C ∧ 1 ≤ F ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
        (∃ A, ScaleFrom X t₀ A) ∧ ∀ A : ℝ → ℝ, ScaleFrom X t₀ A →
          let qs := A rs ^ 2 / rs
          (∃ lam, Supports X qs lam) ∧ ∀ lam : ℝ, Supports X qs lam → ∀ D : ℝ, 1 ≤ D →
            ∃ U : Band → ℕ → RecordZ × RecordZ → ℝ, ShellReaders X A t₀ D F U ∧
              ∀ᵐ w ∂(X.law.prod X.law).prod (X.law.prod X.law),
                ShellsHold X A t₀ qs lam ε C G D k U (sampled (Cell.stored X.N X.B) w)

/-- **L:mix-nesting**, E:mix-59, for one field on which the bounds of L:mix-shell hold in every
shell with the budget V_s. There is no probability in it. The exponent γ comes first. The largest
exponent κ₀ of V depends on ξ, P and k, the constants M and c also on κ and the window factor W, and
only the first size n₀ on Z and on the bound n^E for the two ends. -/
def UniformNesting.{v} : Prop :=
  ∃ γ t₁ : ℝ, 0 < γ ∧ 1 ≤ t₁ ∧ ∀ (t₀ ε rs C G : ℝ) (k : ℕ), 1 ≤ t₀ → 0 < ε → ε < 1 / 4 →
    t₀ ≤ rs → t₁ ≤ rs → 1 ≤ C → 1 ≤ G → 1 ≤ k → ∀ ξ P : ℝ, 0 < ξ → ξ < P →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ W : ℝ, 0 < κ → κ ≤ κ₀ → 1 ≤ W → ∃ M c : ℝ, 1 ≤ M ∧ 0 < c ∧
        ∀ Z E : ℝ, 1 ≤ Z → 1 ≤ E → ∃ n₀ : ℝ, 2 ≤ n₀ ∧
          ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ), ScaleFrom X t₀ A →
            let qs := A rs ^ 2 / rs
            ∀ lam : ℝ, Supports X qs lam → ∀ Y : AxisZ, RegularAxis Y → (∀ I, ageClear X I Y) →
              ∀ n r T : ℝ, n₀ ≤ n → n ^ ξ ≤ r → r ≤ n ^ P → n ^ (ξ / 2) ≤ T → T ≤ W * n ^ P →
                (∀ I, ShellBound X A t₀ qs lam ε C G k I (shellAllowance κ Z r (span I)) Y) →
                  NestedBound X (A T) qs lam ε M c γ W T r (shellAllowance κ Z r T) (n ^ E) k Y

/-- L:mix-shell from the ratios, E:mix-54 and L:mix-cost. E:mix-58 uses the redraw bound
(L:mix-redraw), which is proved. -/
def ShellSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformSupportLines.{v} → UniformCosts.{v} →
    UniformShell.{v}

/-- L:mix-nesting from the ratios and E:mix-54, since the bounds in the shells are a premise. -/
def NestingSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformSupportLines.{v} → UniformNesting.{v}

end TetrominoDeposition.Mix
