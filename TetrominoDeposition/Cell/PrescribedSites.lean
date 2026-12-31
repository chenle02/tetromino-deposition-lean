/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.ConnectionParameters

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem prescribed : Prescribed.{v} := by
  intro α hα Ω _ P _ N M hc v a c q ha hc' hq ha' hm
  obtain ⟨b,V,g,hb,hb',hV,hV',hv,hg,hb₁,hmargin⟩ := connection_parameters ha hα hc' ha' hm
  filter_upwards [eventually_ge_atTop (1:ℝ),finish_bound hc hα hb hb' hV hv hq,
    tp_shrink (by norm_num : (510:ℝ) < 609) 114 hg,
    tp_absorb (by norm_num : (-45:ℝ) < -3) 57,
    tp_absorb (by norm_num : (420:ℝ) < 712) 2,
    tp_grows (by norm_num : (0:ℝ) < 712) 2000,
    tp_absorb (by norm_num : (800:ℝ) < 801) 3] with T ht hf h₁ h₂ h₃ h₄ h₅
  intro H hH hr hp hk t s w e E hw hρ hs hu he he' hE hE' hE'' x y hx F
  have h := prescribed_shift hc t s x y (bestValue v a s ((x:ℝ)-y)-54*e)
  refine ⟨h.1,h.2.trans_le ?_⟩
  have hs' : tp T 890 ≤ (s:ℝ) := by
    rw [tp,show (890:ℝ)/1000 = 89/100 by norm_num]
    exact hs
  have he₀ : tp T 440 ≤ e := by
    rw [tp,show (440:ℝ)/1000 = 44/100 by norm_num]
    exact he
  have he₁ : T^((51:ℝ)/100) = tp T 510 := by unfold tp; norm_num
  rw [he₁] at he' hE'
  obtain ⟨j,hl,hl'⟩ := track_cut ht hs' hu h₅
  exact track_to_site hc hα hH hr hp hq hk hw ((tp_pos ht _).trans_le he₀) hE hx
    j (by linarith only [h₄,hl]) (by positivity)
    (residual_site hc ht hl hl' ((tp_pos ht _).trans_le hs') hg hb₁ hV' h₁ h₂ h₃ hf
      hw hρ he₀ he' hE hE' hE'' hmargin)

end TetrominoDeposition.Cell
