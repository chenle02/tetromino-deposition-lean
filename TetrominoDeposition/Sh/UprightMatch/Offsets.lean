/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchOffsets.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Exterior
public import TetrominoDeposition.Sh.UprightMatch.Constants

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables

/-- The radii, for any lower bound C of the line bound Dc. K exceeds the range at the site
radius 1 and the sites at the ends of the lines, and D₀ exceeds K and the range at K. -/
theorem choose_radii (E : Bounds) (A C : ℝ) : ∃ Dc K D₀ : ℝ, 2 ≤ Dc ∧ C ≤ Dc ∧
    E.bound 1 A ≤ K ∧ Dc + 1 ≤ K ∧ 1 ≤ K ∧ K ≤ D₀ ∧ E.bound K A ≤ D₀ ∧ 1 ≤ D₀ := by
  have h1 := le_max_left (2:ℝ) C
  have h2 := le_max_right (E.bound 1 A) (max 2 C + 1)
  have h3 : 1 ≤ max (E.bound 1 A) (max 2 C + 1) := by linarith
  exact ⟨max 2 C,max (E.bound 1 A) (max 2 C + 1),
    max (max (E.bound 1 A) (max 2 C + 1)) (E.bound (max (E.bound 1 A) (max 2 C + 1)) A),h1,
    le_max_right _ _,le_max_left _ _,h2,h3,le_max_left _ _,le_max_right _ _,
    h3.trans (le_max_left _ _)⟩

/-- The cost of a witness from the time x on. -/
def tail (v : ℝ) (q : History) (x : ℝ) : ℝ := (cost v (q.restrict (before x) q.last))

/-- The offset p_i at the time x: the level κ less the suffix of the witness, in units B. -/
def fore (v B κ : ℝ) (q : History) (x : ℝ) : ℝ := (κ - tail v q x)/B

/-- The offset q_A at the time x: the suffix of the witness less the level κ, in units B. -/
def aft (v B κ : ℝ) (q : History) (x : ℝ) : ℝ := (tail v q x - κ)/B

lemma aft_cost {v B κ x : ℝ} {q : History} (hB : 0 < B) :
    tail v q x = κ + aft v B κ q x * B := by
  rw [aft,div_mul_cancel₀ _ hB.ne']; ring

variable {S : Scales} {v r D₀ ξ ξ' w τ R K L δ η : ℝ} {s : System} {q : Bool → History}
  {c : Bool → ℝ}

/-- The prefix of a witness, in terms of its offset. Its slack is at most τ. -/
theorem fore_cost (hB : 0 < S.B r) (h : Witnesses s r (S.W r) (S.B r) K τ q c)
    (hA : (Able s)) (κ : ℝ) (i : Bool) {x : ℝ} (hx : (q i).On none (before x)) :
    let u := (cost v ((q i).restrict (q i).first (before x))) - c i
    classCost s v i - κ + fore v (S.B r) κ (q i) x * S.B r ≤ u ∧
      u ≤ classCost s v i - κ + (fore v (S.B r) κ (q i) x + τ) * S.B r := by
  intro u
  have h1 := cost_split (CuttingPlanarity.cutting s.axis) (h.runs i).1.1 hx v
  have e : (cost v (q i)) = v*(s.rest + s.cut.1) - (pay (q i)) := by
    rw [cost,History.duration,(h.runs i).1.2.1,(h.runs i).1.2.2]
    change v*(s.rest - -s.cut.1) - _ = _
    ring
  have h2 := h.slack i
  have h3 := runs_best hA (h.runs i)
  have h4 : fore v (S.B r) κ (q i) x * S.B r = κ - tail v (q i) x := by
    rw [fore,div_mul_cancel₀ _ hB.ne']
  rw [add_mul,h4,classCost]
  constructor <;> simp only [u,tail] <;> linarith

/-- hu of `rebuild`: the first exterior in terms of the offset of the witness i. -/
theorem first_offset (hB : 0 < S.B r) (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (κ : ℝ)
    {Y : AxisZ} {o : ZeroOption} {p : History} {g t : ℝ} {i J : Bool} (hY : Cutting Y)
    (hp : p.Across Y o (before (-s.cut.1)) (before s.rest)) (ho : Offered s J p.start g)
    (ht : p.On o (before t)) (hs : SeesSame Y s.axis p p.first (before t))
    (tt : |-(2*r) - t| ≤ δ*r) (h3 : |(p.site (before t) : ℝ)| ≤ K * S.W r)
    (hn : |((q i).site (before (-(2*r))) : ℝ) - p.site (before t)| ≤ δ * S.W r) :
    classCost s v J - κ + (fore v (S.B r) κ (q i) (-(2*r)) +
        (if i = J then 0 else ξ) - η) * S.B r ≤
      (cost v (p.restrict p.first (before t))) - g := by
  have h1 := firstExterior S v r D₀ ξ ξ' w τ R K L δ η s q c h Y o p g t i J hY hp ho ht hs tt
    h3 hn
  have h4 : fore v (S.B r) κ (q i) (-(2*r)) * S.B r = κ - tail v (q i) (-(2*r)) := by
    rw [fore,div_mul_cancel₀ _ hB.ne']
  rw [tail] at h4
  rw [add_sub_assoc,add_mul,h4]
  linarith

/-- hw of `rebuild`: the last exterior in terms of the offset of the witness i. -/
theorem last_offset (hB : 0 < S.B r) (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (κ : ℝ)
    {Y : AxisZ} {o : ZeroOption} {p : History} {t : ℝ} {i : Bool} (hY : Cutting Y)
    (hp : p.Across Y o (before (-s.cut.1)) (before s.rest))
    (ht : p.On o (after t)) (hs : SeesSame Y s.axis p (after t) p.last)
    (tt : |2*r - t| ≤ δ*r) (h3 : |(p.site (after t) : ℝ)| ≤ K * S.W r)
    (hn : |((q i).site (before (2*r)) : ℝ) - p.site (after t)| ≤ δ * S.W r) :
    κ + (aft v (S.B r) κ (q i) (2*r) - (η+τ)) * S.B r ≤
      (cost v (p.restrict (after t) p.last)) := by
  have h1 := lastExterior S v r D₀ ξ ξ' w τ R K L δ η s q c h Y o p t i hY hp ht hs tt h3 hn
  have h2 := aft_cost (v := v) (κ := κ) (x := 2*r) (q := q i) hB
  rw [tail] at h2
  rw [h2] at h1
  linarith

end TetrominoDeposition.Sh.Upright.MatchPort
