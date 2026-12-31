/-
Le Chen. Statement only: L:mix-shells (E:mix-62, few radii fail),
L:mix-a49 (E:mix-61, nested intervals of a near least path) and the three consequences at a
good radius, L:mix-shell-path, L:mix-shell-ends and L:mix-shell-offers, with constants common
to all fractions 0 < α ≤ 1. Only the count has a probability, on any space with independent
shells. The other statements are for one field on which the bounds of L:mix-shell hold. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ShellTarget
public import TetrominoDeposition.Shells.Variables.Paths
public import TetrominoDeposition.Shells.Variables.Frequency

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Cell (AxisZ)
open Shells
open Shells.Variables (Band span radius)

/-- **L:mix-shells**, E:mix-62. For each shell I a process V I j in the radii 2^j, independent over
the shells, with the tail F exp(-y) for its supremum. The radius 2^j fails if some shell of length s
has V I j > Z max(s/r, r/s)^κ. First: more than a fraction η of the dyadic radii in [n^ξ, n^e] fail
with probability at most n^(-J). Second: one shell fails at some radius of at least 2^i s with
probability at most F exp(-Z 2^(iκ)). -/
def UniformShellCount.{v} : Prop :=
  ∀ F κ : ℝ, 1 ≤ F → 0 < κ →
    (∀ ξ e η J : ℝ, 0 < ξ → ξ < e → 0 < η → η < 1 → 0 < J → ∃ Z₀ n₀ : ℝ, 1 ≤ Z₀ ∧ 2 ≤ n₀ ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (V : Band → ℕ → Ω → ℝ), (∀ I j, Measurable (V I j)) → iIndepFun (fun I ω j => V I j ω) P →
        (∀ I y, 1 ≤ y → P.real {ω | ∃ j, y < V I j ω} ≤ F * Real.exp (-y)) →
          ∀ Z n : ℝ, Z₀ ≤ Z → n₀ ≤ n → P.real {ω | ¬ ∃ J₀ : Finset ℕ,
            J₀ ⊆ Variables.indices ξ e n ∧ (J₀.card : ℝ) ≤ η * (Variables.indices ξ e n).card ∧
              ∀ j ∈ Variables.indices ξ e n, j ∉ J₀ →
                ∀ I, V I j ω ≤ shellAllowance κ Z (radius j) (span I)} ≤ n ^ (-J)) ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (V : ℕ → Ω → ℝ),
      (∀ y, 1 ≤ y → P.real {ω | ∃ j, y < V j ω} ≤ F * Real.exp (-y)) →
        ∀ (Z : ℝ) (I : Band) (i : ℕ), 1 ≤ Z →
          P.real {ω | ∃ j, radius i * span I ≤ radius j ∧
            shellAllowance κ Z (radius j) (span I) < V j ω} ≤ F * Real.exp (-(Z * radius i ^ κ))

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The event E_r for one field: it is regular, no launch is at a shell boundary, and the bounds of
L:mix-shell hold in every shell with the budget V_s = Z max(s/r, r/s)^κ. -/
def GoodField (A : ℝ → ℝ) (t₀ qs lam ε C G : ℝ) (k : ℕ) (κ Z r : ℝ) (Y : AxisZ) : Prop :=
  RegularAxis Y ∧ (∀ I, ageClear X I Y) ∧
    ∀ I, ShellBound X A t₀ qs lam ε C G k I (shellAllowance κ Z r (span I)) Y

/-- A replacement for the part of a path between the layers a and b, with the same two sites. If
plain is true it is an ordinary path, else it has the same option at zero. -/
def Replaces (Y : AxisZ) (plain : Bool) (o : ZeroOption) (a b : Layer) (x y : ℤ) (q : History) :
    Prop :=
  if plain then Endpoints Y none (Variables.ordinary a) (Variables.ordinary b) x y q
  else Endpoints Y o a b x y q

/-- The premise of L:mix-a49 for the path p and its part from a to b: this part visits the sites
within K A_r², all sites are within R, and over every interval between [a,b] and the whole one the
path costs at most A_T more than any replacement, where T is the length of that interval. -/
structure NearLeast (A : ℝ → ℝ) (r K R : ℝ) (plain : Bool) (o : ZeroOption) (Y : AxisZ)
    (p : History) (a b : Layer) : Prop where
  valid : p.Valid Y o
  start : p.On o a
  finish : p.On o b
  visit : ∃ c, p.On o c ∧ a ≤ c ∧ c ≤ b ∧ |(p.site c : ℝ)| ≤ K * A r ^ 2
  sites : p.Confined o {i | |(i:ℝ)| ≤ R}
  least : ∀ a' b', p.On o a' → p.On o b' → a' ≤ a → b ≤ b' →
    ∀ q, Replaces Y plain o a' b' (p.site a') (p.site b') q →
      historyCost X (p.restrict a' b') ≤ historyCost X q + A (ageBetween X a' b')

/-- The offered paths of L:mix-shell-offers. The duration is at most N and the starts are within R.
These are two numbers, since only the time is divided by α. The rest is `Variables.LongPaths`. -/
def OfferedPaths (Y : AxisZ) (o : ZeroOption) (v r w b T K L δ η N R : ℝ) : Prop :=
  ∀ (m : ℕ) (site : Fin m → ℤ) (offer : Fin m → ℝ), (∀ i, Variables.nearSite R (site i)) →
    ∀ p : History, r ≤ p.duration → p.duration ≤ N → time p.first ≤ 0 → 0 ≤ time p.last →
      Variables.Competes Y o (Free site offer) b p → Variables.Visit p o (T * r) (K * w) →
        Variables.Controlled p o v (T * r) (L * w) (L * b) (δ * r) (η * w)

/-- The physical speed of the free score. -/
def rawSpeed : ℝ := Cell.velocity X.law X.N (Cell.marks ∘ X.B) 0

end OneDiagram

/-- **L:mix-a49**, E:mix-61. Along the intervals from the whole path down to [a,b], of length T, the
displacement stays below B V_T^k A_T² and the cost below B V_T^(k²) A_T in absolute value, if the
first bound holds with the factor K for the whole path. B = M (1+K)^g is a polynomial in K. -/
def UniformNestedPaths.{v} : Prop :=
  ∃ ε₀ t₁ : ℝ, 0 < ε₀ ∧ ε₀ < 1 / 4 ∧ 1 ≤ t₁ ∧ ∀ (t₀ ε rs C G : ℝ) (k : ℕ), 1 ≤ t₀ → 0 < ε → ε ≤ ε₀ →
    t₀ ≤ rs → t₁ ≤ rs → 1 ≤ C → 1 ≤ G → 1 ≤ k → ∀ ξ P : ℝ, 0 < ξ → ξ < P →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ W : ℝ, 0 < κ → κ ≤ κ₀ → 1 ≤ W → ∃ (M : ℝ) (g : ℕ), 1 ≤ M ∧
        ∀ Z E K : ℝ, 1 ≤ Z → 1 ≤ E → 1 ≤ K → ∃ n₀ : ℝ, 2 ≤ n₀ ∧
          ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ), ScaleFrom X t₀ A →
            let qs := A rs ^ 2 / rs
            ∀ lam : ℝ, Supports X qs lam → ∀ (Y : AxisZ) (n r : ℝ), n₀ ≤ n → n ^ ξ ≤ r →
              r ≤ n ^ P → GoodField X A t₀ qs lam ε C G k κ Z r Y →
                ∀ (plain : Bool) (o : ZeroOption) (p : History) (a b : Layer),
                  NearLeast X A r K (n ^ E) plain o Y p a b →
                    let T₀ := ageBetween X p.first p.last
                    let T := ageBetween X a b
                    T₀ ≤ W * n ^ P → n ^ (ξ / 2) ≤ T → InWindow X W T r a b →
                    |(p.finish:ℝ) - p.start| ≤ K * shellAllowance κ Z r T₀ ^ k * A T₀ ^ 2 →
                      let B := M * (1 + K) ^ g
                      let V := shellAllowance κ Z r T
                      |(p.site b:ℝ) - p.site a| ≤ B * V ^ k * A T ^ 2 ∧
                        |historyCost X (p.restrict a b)| ≤ B * V ^ (k ^ 2) * A T

/-- Q holds from the size n₀ on for every fraction, every field Y that is good at a radius r in
[n^ξ, n^P] and every rule o at zero. Its arguments are the physical speed, the units r / α of time,
A_r² of space and A_r / d of launches, the longest duration n^P / α and the farthest start n^P. -/
def AtGoodRadii.{v} (t₀ ε rs C G : ℝ) (k : ℕ) (ξ P κ Z n₀ : ℝ)
    (Q : (v r w b N R : ℝ) → AxisZ → ZeroOption → Prop) : Prop :=
  ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ), ScaleFrom X t₀ A →
    let qs := A rs ^ 2 / rs
    ∀ lam : ℝ, Supports X qs lam → ∀ (Y : AxisZ) (n r : ℝ), n₀ ≤ n → n ^ ξ ≤ r → r ≤ n ^ P →
      GoodField X A t₀ qs lam ε C G k κ Z r Y → ∀ o : ZeroOption,
        Q (rawSpeed X) (r / X.α) (A r ^ 2) (A r / X.d) (n ^ P / X.α) (n ^ P) Y o

/-- **L:mix-shell-path, L:mix-shell-ends, L:mix-shell-offers.** At a good radius, in the scaled time
window [-T, T]: the bounds for paths with one bounded end, for least connections over at least gap
when their ends move, and for paths that compete in a list with offers. The bound L is a polynomial
in the site radius K and the cost cap B. The motion bound δ comes after the tolerance η. The last
clause has the returns to one site over [-h, h], where the first size may depend on h. -/
def UniformGoodRadius.{v} : Prop :=
  ∃ ε₀ t₁ : ℝ, 0 < ε₀ ∧ ε₀ < 1 / 4 ∧ 1 ≤ t₁ ∧ ∀ (t₀ ε rs C G : ℝ) (k : ℕ), 1 ≤ t₀ → 0 < ε → ε ≤ ε₀ →
    t₀ ≤ rs → t₁ ≤ rs → 1 ≤ C → 1 ≤ G → 1 ≤ k → ∀ ξ P : ℝ, 0 < ξ → ξ < P →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ Z T gap : ℝ, 0 < κ → κ ≤ κ₀ → 1 ≤ Z → 1 ≤ T → 0 < gap →
        ∃ (M : ℝ) (g : ℕ), 1 ≤ M ∧ ∀ K B : ℝ, 1 ≤ K → 1 ≤ B →
          let L := M * (1 + K + B) ^ g
          ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
            (∃ n₀ : ℝ, 2 ≤ n₀ ∧ AtGoodRadii.{v} t₀ ε rs C G k ξ P κ Z n₀ fun v r w b N R Y o =>
              Variables.BoundedPaths Y o v r w b T K B L δ η ∧
              Variables.Connections Y o v r w b T K gap L δ η ∧
              OfferedPaths Y o v r w b T K L δ η N R) ∧
            ∀ h : ℝ, 0 < h → h ≤ δ →
              ∃ n₀ : ℝ, 2 ≤ n₀ ∧ AtGoodRadii.{v} t₀ ε rs C G k ξ P κ Z n₀ fun v r w b _ _ Y o =>
                Variables.Returns Y o v r w b K h η

/-- L:mix-a49 from L:mix-nesting, the ratios and L:mix-ordinary (E:mix-54). -/
def NestedPathSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformSupportLines.{v} → UniformNesting.{v} →
    UniformNestedPaths.{v}

/-- The three consequences at a good radius from L:mix-nesting and L:mix-a49. The count
`UniformShellCount` has no input. -/
def RadiusSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformSupportLines.{v} → UniformNesting.{v} →
    UniformNestedPaths.{v} → UniformGoodRadius.{v}

end TetrominoDeposition.Mix
