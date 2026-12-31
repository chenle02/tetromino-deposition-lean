/-
Le Chen. Vanishing positive gain by pairing with the reflected current. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapBalance
public import TetrominoDeposition.Ages.GapFlatMoment
public import TetrominoDeposition.Ages.GapLower
public import TetrominoDeposition.Ages.GapMirror
public import TetrominoDeposition.Ages.GapPin
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include G in
lemma gain_upper (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, (ν.prod X.law).real {z | ε*Y.B n < Y.gain n z} ≤ δ := by
  have hν := G.limit.1
  obtain ⟨C,hC,hF⟩ := Y.flat_second G
  obtain ⟨η,hη,hb⟩ := gap_balance.{v} (pow_pos hC 2) he hd
  filter_upwards [Y.pin G hη hη,Y.gain_lower G hη hη] with n hp hl
  obtain ⟨Z,hw,hi,hm,hs⟩ := hp
  obtain ⟨R,hR,hR',hr,ht⟩ := Y.mirror G n
  obtain ⟨hJ,hJ'⟩ := (G.inv.2 _ (zero_le_one.trans (Y.one n))).2 0
  let p (z : Profile ℝ × Ω) := z.1 (Z z.2) + z.1 (-(Z z.2))
  have ha : ∀ᵐ z ∂ν.prod X.law, 2*Y.flat n z.2 ≤ Y.gain n z + R z - p z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae G.limit.2.1,
      Measure.quasiMeasurePreserving_snd.ae G.kernel.1,
      Measure.quasiMeasurePreserving_snd.ae hw,
      Measure.quasiMeasurePreserving_snd.ae ht] with z hz hg hq hu
    have h₁ := (evolve_output G.line hg.1 hg.2 (Y.time n) z.1 0).1 _ _ hq
    have h₂ := hu z.1 hz _ _ hq
    simp only [flat,gain,current,p,hz]
    linarith only [h₁,h₂]
  refine hb (J:=Y.gain n) (p:=p) (F:=fun z => Y.flat n z.2) (G.B_pos (Y.one n))
    hJ hR hi hJ' hR' hm ((hF n).1.comp_snd ν) ?_ ha hl ((hr _).trans_le hl) hs
  rw [integral_fun_snd (fun ω => Y.flat n ω ^ 2),probReal_univ,one_smul,← mul_pow]
  exact (hF n).2

end GapRow

end Diagram

end TetrominoDeposition.Ages
