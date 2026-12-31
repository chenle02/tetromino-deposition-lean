/-
Le Chen. Simultaneous safety of all cuts, with slack for the winner. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysPaths.Padding

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
namespace TetrominoDeposition.Speed.RaysPaths
open Graphical Cell Ages AffineTails

universe v
variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω) {u ν h : ℝ}

def badCuts (u ν θ h D A M : ℝ) (t : Time) : Set Ω :=
  allHigh X u ν θ h D A M t ∪
    firstEvent X.N X.B u ν h (velocity X.law X.N (marks ∘ X.B) u) D 0 A t ∪
    {ω | affineScore X.law X.N X.B u ν θ 0 t ω < -(A*D)}

lemma safety (tails : AffineTails.{v}) (hh : 0 < h) (hh' : h ≤ 1)
    (hv : ∀ θ : ℝ, |θ| ≤ h → velocity X.law X.N (marks ∘ X.B) (u+θ) =
      velocity X.law X.N (marks ∘ X.B) u + ν*θ) :
    ∃ A M : ℝ, ∀ᶠ s : ℝ in atTop, ∀ t : Time, (t:ℝ) = s →
      let D := horizonScale (affineMean X.law X.N X.B u) s
      1 ≤ D ∧ ∀ θ : ℝ, |θ| ≤ h/4 → X.law.real (badCuts X u ν θ h D A M t) ≤ 1/2 := by
  obtain ⟨C,c,t₀,hC,hc,ht₀,hu⟩ := tails X.α X.pos u ν h hh hh'
  have hf := hu Ω X.law X.N X.B X.clocks hv
  obtain ⟨n,hn,hspec⟩ := nearbySpec_of_hn nearbySlopes.{v}
  obtain ⟨d,hd,hcon⟩ := connectionBound_uniform.{v} X.pos
  obtain ⟨A,hA,han,hcA,hg⟩ := margin hc C h n
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hr : 0 < reach h A := by unfold reach; positivity
  let M := (6*(reach h A+1)+8)/d+1
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨A,M,?_⟩
  filter_upwards [scale_room X u M hM,eventually_ge_atTop t₀] with s hroom hs
  rintro t rfl
  have ht := ht₀.trans hs
  let D := horizonScale (affineMean X.law X.N X.B u) t
  let W := horizonScale (affineMean X.law X.N X.B u) (2*t)
  have hD : 1 ≤ D := horizonScale_ge_one X.pos X.clocks u ht
  have hW : 1 ≤ W := horizonScale_ge_one X.pos X.clocks u (by linarith)
  let L := width (reach h A) D
  let m := pad d L
  obtain ⟨_,_,hpad,hm⟩ := pad_bounds hd hr hD
  have htm : ((t+(m:Time):Time):ℝ) ≤ 2*(t:ℝ) := by
    rw [NNReal.coe_add,NNReal.coe_natCast]
    linarith only [(show (m:ℝ) ≤ t from hm.trans hroom)]
  have hfixed := (hf (2*t) (by linarith) (t+m) htm).1
  have hw : Test X u ν h D W A M C c t m := by
    refine ⟨hD,zero_le_one.trans hW,double_scale X u ht,hA,hh,hc,hC,hm,?_,hfixed⟩
    intro a hat b i
    apply bad_prob X hat ht (zero_lt_one.trans_le hD) le_rfl hspec hn han hh hv
    · exact missed_le a m b L hpad (hcon Ω X.law X.N X.B X.clocks a m)
    · exact (hfixed i A hA).trans hcA
  refine ⟨hD,?_⟩
  intro θ hθ
  obtain ⟨hi,hl⟩ := hspec X.α X.pos Ω X.law X.N X.B X.clocks u ν h hh hv t ht t
    le_rfl θ (by linarith) 0
  have hp := mul_pos ha (zero_lt_one.trans_le hD)
  have hlow : X.law.real {ω | affineScore X.law X.N X.B u ν θ 0 t ω < -(A*D)} ≤ 1/8 := by
    refine (measureReal_mono ?_).trans ((markov_abs_real_le hi hp).trans ?_)
    · intro ω he
      exact (show A*D ≤ -(affineScore X.law X.N X.B u ν θ 0 t ω) from
        le_neg.mpr (le_of_lt he)).trans (neg_le_abs _)
    · rw [div_le_iff₀ hp]
      exact hl.trans (by linarith only [mul_le_mul_of_nonneg_right han (zero_le_one.trans hD)])
  unfold badCuts
  exact (measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add ((all_high_le hw hθ).trans hg)
      (((hf t hs t le_rfl).1 0 A hA).trans hcA))) hlow).trans (by norm_num))

end TetrominoDeposition.Speed.RaysPaths
