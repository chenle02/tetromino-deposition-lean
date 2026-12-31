/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchExterior.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.ExteriorTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables Exchange.System PriceSample
open Shells.Interior (shiftPath shiftAxis)

variable {s : System} {p q : History} {t : ℝ} {d : Layer}

/-- A run has every plain layer between its ends. -/
lemma run_on (hp : p.Across s.axis none (before (-s.cut.1)) (before s.rest))
    (h1 : -s.cut.1 ≤ t) (h2 : t ≤ s.rest) : p.On none (before t) :=
  ⟨.inl rfl,hp.2.1.trans_le (Interior.cyl_before h1),
    (Interior.cyl_before h2).trans_eq hp.2.2.symm⟩

/-- X10 (b), E:tt-wrong. -/
theorem firstExterior : FirstExterior := by
  intro S v r D₀ ξ ξ' w τ R K L δ η s q c h Y o p g t i J hY hp ho ht hs tt h3 hn
  obtain ⟨hO,hw,hC,hP,⟨hr,hW,hB,hδ,hδ1⟩,⟨hτ,hξ⟩,hK,hL⟩ := h
  have hA := hO.good
  obtain ⟨r1,r2,r3⟩ := hO.room
  have on {x : ℝ} (h1 : -(8*r) ≤ x) (h2 : x ≤ 8*r) (J : Bool) : (q J).On none (before x) :=
    run_on (hw.runs J).1 (by linarith) (by linarith)
  have near {x : ℝ} (h1 : -(8*r) ≤ x) (h2 : x ≤ 8*r) (J : Bool) :
      |((q J).site (before x):ℝ)| ≤ K * S.W r :=
    hw.range J _ (on h1 h2 J) (abs_le.mpr ⟨h1,h2⟩)
  have q2 := on (x := -(3/2*r)) (by linarith) (by linarith) i
  have n2 := near (x := -(3/2*r)) (by linarith) (by linarith) i
  have hT : Tame s J (ξ * S.B r) (8*r) (D₀ * S.W r) (q J) :=
    ⟨c J,hw.runs J,by linarith [hw.slack J,mul_le_mul_of_nonneg_right hτ hB],
      fun d hd h => (hw.range J d hd h).trans (mul_le_mul_of_nonneg_right hK hW)⟩
  have := prefix_wrong hA hY (CuttingPlanarity.cutting s.axis) hp ho ht hs (hw.runs i) hr hW hδ
    hδ1 hC (on (by linarith) (by linarith) i) q2 (near (by linarith) (by linarith) i) n2 h3 tt hn
    hO.meets hT
    (fun _ f hf h he => range_follow hA hr hB hξ hW hL (by linarith [hA.time.2]) r3 hO.sites hP
      (hw.runs i) q2 n2 hf h he)
    (fun hi d hd => hw.apart i J hi d (by linarith [hd.2]))
    (κ := (cost v ((q i).restrict (before (-(2*r))) (q i).last))) (P := 0) (Q := 0) (ζ := 0)
    (by linarith) (by linarith)
  rwa [zero_add,add_zero] at this

/-- X10 (c). -/
theorem lastExterior : LastExterior := by
  intro S v r D₀ ξ ξ' w τ R K L δ η s q c h Y o p t i hY hp ht hs tt h3 hn
  obtain ⟨hO,hw,hC,-,⟨hr,hW,hB,hδ,hδ1⟩,-,-⟩ := h
  have hA := hO.good
  obtain ⟨r1,r2,r3⟩ := hO.room
  have hc := CuttingPlanarity.cutting s.axis
  have on {x : ℝ} (h1 : -(8*r) ≤ x) (h2 : x ≤ 8*r) : (q i).On none (before x) :=
    run_on (hw.runs i).1 (by linarith) (by linarith)
  have near {x : ℝ} (h1 : -(8*r) ≤ x) (h2 : x ≤ 8*r) :
      |((q i).site (before x):ℝ)| ≤ K * S.W r :=
    hw.range i _ (on h1 h2) (abs_le.mpr ⟨h1,h2⟩)
  have q2 := on (x := 2*r) (by linarith) (by linarith)
  have h4 := cost_split hc (hw.runs i).1.1 q2 v
  have e : (cost v (q i)) = v*(s.rest + s.cut.1) - (pay (q i)) := by
    rw [cost,History.duration,(hw.runs i).1.2.1,(hw.runs i).1.2.2]
    change v*(s.rest - -s.cut.1) - _ = _
    ring
  have := suffix_bound hA hY hc hp ht hs (hw.runs i) hr hW hδ hδ1 hC
    (on (by linarith) (by linarith)) q2 (near (by linarith) (by linarith))
    (near (by linarith) (by linarith)) h3 tt hn
    (κ := (cost v ((q i).restrict (before (2*r)) (q i).last))) (P := τ) (Q := 0) (ζ := τ)
    (by rw [classCost]; linarith [hw.slack i]) (by linarith)
  linarith

end TetrominoDeposition.Sh.Upright.MatchPort
