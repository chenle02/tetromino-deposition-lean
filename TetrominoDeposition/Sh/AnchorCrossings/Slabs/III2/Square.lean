/- Le Chen. III.2, Chapter 20. Square speed, agreement, and the fixed-window consequences of
V2. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Inputs
public import TetrominoDeposition.Sh.AnchorShape
public import TetrominoDeposition.Sh.AnchorInverseTarget
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

universe u

lemma facts : Facts.{u} := ⟨Anchor.pathAgreement, anchorLayer⟩

lemma common_speed {g g' : ℝ → ℝ} (hg : Cuts.Speed.{u} g)
    (h : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → anchorSpeed P N = g') : g' = g := by
  obtain ⟨Ω,m,P,hP,N,M,hN⟩ := Cell.bits_exist.{u} 1
  exact (h Ω P N hN.1).symm.trans (funext (hg Ω P N hN.1))

lemma speed {g : ℝ → ℝ} (hg : Cuts.Speed.{u} g) : Speed.{u} g := by
  obtain ⟨g',h⟩ := anchorSpeeds.{u}
  have eq := common_speed (g' := g') hg fun Ω _ P _ N hn => (h Ω P N hn).1
  subst g'
  obtain ⟨Ω,m,P,hP,N,M,hN⟩ := Cell.bits_exist.{u} 1
  obtain ⟨-,-,-,-,he,hc,-,hl⟩ := h Ω P N hN.1
  refine ⟨he,hc,by linarith [hl 0, abs_nonneg (0 : ℝ)],?_⟩
  intro Ψ _ Q _ L hL
  obtain ⟨-,hi,hm,ht,-⟩ := h Ψ Q L hL
  exact ⟨hg Ψ Q L hL,fun p => ⟨fun t => hi t p,fun t => hm t p,ht p⟩⟩

lemma zero_score {n : Counts} (hn : good n) (r : Time) :
    score 1 n full 0 (Cell.initialWindow r) .output 0 = run 1 n full 0 0 r 0 := by
  rw [← (scoreMaxima 1 ⟨zero_le_one,le_rfl⟩ n hn full 0 (Cell.initialWindow r) 0).1]
  simp [Cell.initialWindow]
  rfl

lemma fixed_tails (hV : AnchorInverseScale.{u}) {S : Scales} {g : ℝ → ℝ}
    (hg : Cuts.Speed.{u} g) (hS : S.Physical g) : FixedTails.{u} (g 0) S.B := by
  obtain ⟨g',b,hb,C,c,t₀,hC,hc,ht₀,_,_,_,-,-,-,h⟩ := hV
  have eq := common_speed (g' := g') hg fun Ω _ P _ N hn => (h Ω P N hn).1
  subst g'
  refine ⟨C,c,max 1 t₀,hC,hc,le_max_left _ _,?_⟩
  intro Ω _ P _ N hn T hT z hz
  have h₀ := (le_max_right _ _).trans hT
  have hpos := ht₀.trans_le h₀
  have hB : S.B T = b T := (hb.1 T hpos).2.2 _ (hS.pos _ hpos) (hS.inverse _ hpos)
  rw [hB]
  have htail := (h Ω P N hn).2.1 T h₀
  refine ⟨fun J hJ => ((htail T le_rfl z hz).1 J hJ).2,?_⟩
  intro r hr
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((htail r hr z hz).2 0).2
  filter_upwards [Cell.search_event hn] with ω hω he
  change z * b T < (r:ℝ) * g 0 - score 1 (N ω) full 0 (Cell.initialWindow r) .output 0 at he
  rw [zero_score hω.1] at he
  exact he

end TetrominoDeposition.Sh.Crossing.Slab.III2
