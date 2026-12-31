/-
Le Chen. A part of the proof: `Exchange/MatchOffsets` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchOffsets
public import TetrominoDeposition.Mix.CutMatchExterior
public import TetrominoDeposition.Exchange.MatchExterior
public import TetrominoDeposition.Exchange.MatchConstants

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables

variable {S : Spans} {v r D₀ ξ ξ' w τ R K L δ η : ℝ} {s : System} {q : Bool → History}
  {c : Bool → ℝ}

/-- The prefix of a witness, in terms of its offset. Its slack is at most τ. -/
theorem fore_cost (hB : 0 < S.B r) (h : Match.Witnesses s r (S.W r) (S.B r) K τ q c)
    (hA : s.Admissible) (κ : ℝ) (i : Bool) {x : ℝ} (hx : (q i).On none (before x)) :
    let u := ((q i).restrict (q i).first (before x)).cost v - c i
    classCost s v i - κ + fore v (S.B r) κ (q i) x * S.B r ≤ u ∧
      u ≤ classCost s v i - κ + (fore v (S.B r) κ (q i) x + τ) * S.B r := by
  intro u
  have h1 := cost_split (CuttingPlanarity.cutting s.axis) (h.runs i).1.1 hx v
  have e : (q i).cost v = v*(s.rest + s.cut.1) - (q i).reward := by
    rw [History.cost,History.duration,(h.runs i).1.2.1,(h.runs i).1.2.2]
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
      (p.restrict p.first (before t)).cost v - g := by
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
      (p.restrict (after t) p.last).cost v := by
  have h1 := lastExterior S v r D₀ ξ ξ' w τ R K L δ η s q c h Y o p t i hY hp ht hs tt h3 hn
  have h2 := aft_cost (v := v) (κ := κ) (x := 2*r) (q := q i) hB
  rw [tail] at h2
  rw [h2] at h1
  linarith

end TetrominoDeposition.Mix.CutMatching
