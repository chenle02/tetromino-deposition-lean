/-
Le Chen. T:sh-order, I4a, following SQ1 Q4d. Use a longer auxiliary horizon to pay for
the last interval. Book, Chapter 20. Adapted from Sh/Scales/BlockWindow.lean for the upright
bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.BlockTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Mult

open Graphical
open Cell hiding later

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B l C c z V D h : ℝ} {F : Finset ℤ}

variable {w b a μ : ℝ} {τ : Time}

lemma suffix (I : AnchorLayer.{u}) (H : Clocks P N) (ht : Tails.{u} v t B l C c)
    (hτ : τ ≤ t) (hz : 1 ≤ z) (hF : narrow F (B/l)) (s : Time) :
    P.real ((fun ω => later s (field N ω)) ⁻¹' excess τ (z*B + τ*v) l F) ≤
      C * Real.exp (-(c*z)) := by
  rw [eq_law ((fields I H).2.2.1 s) (excess_m _ _ _ _),
    ← eq_law ((fields I H).2.2.1 (t-τ)) (excess_m _ _ _ _)]
  refine le_trans (mono_ae ?_) ((ht Ω P N H z hz).1 (↑F) ?_)
  · filter_upwards [(fields I H).1] with ω hn hω
    obtain ⟨y,hy,x,q,hq,h'⟩ := (excess_iff hn (t-τ) τ (z*B + τ*v) l F).mp hω
    exact ⟨τ,hτ,y,hy,x,q,by simpa only [tsub_add_cancel_of_le hτ] using hq,by linarith only [h']⟩
  · intro i hi j hj
    exact abs_sub_le_iff.mpr ⟨hF i hi j hj,hF j hj i hi⟩

lemma window_bound (I : Inputs.{u}) {g : ℝ → ℝ} {L : Time → ℝ} {ν : Measure (Profile ℝ)}
    (V : Model.{u} g L ν) (H : Clocks P N)
    (ht : Tails.{u} v t B l C c) (hc : Connect.{u} v τ D w C)
    (hτ : τ ≤ t) (hw : 0 < w) (hl : 0 < l) (hz : 1 ≤ z)
    (hb : 0 < b) (ha : b + C*D + z*B + B/2 ≤ a)
    (hF : narrow F (B/l)) (s : Time) :
    P.real (field N ⁻¹' high (s+τ) (a + Upright.Growth.mean P N (s+τ) 0) F) ≤
      C * Real.exp (-(c*z)) + 8 * (1/b + 1/(l/2*w)) * L (s+τ) := by
  have hm (y : ℤ) (hy : y ∈ F) : |(y:ℝ)-shiftBase F| ≤ B/l := by
    obtain ⟨h₁,h₂⟩ := shiftBase_bounds hF hy
    exact abs_le.mpr ⟨by linarith only [h₁,h₂],by linarith only [h₁,h₂]⟩
  have hu := suffix I.1 H ht hτ hz hF s
  have hp := prefix_cone I V H hc hw hb (half_pos hl) s (shiftBase F)
  refine le_trans (mono_ae ?_) ((measureReal_union_le _ _).trans (add_le_add hu hp))
  filter_upwards [(fields I.1 H).1] with ω hn hω
  obtain ⟨y,hy,he⟩ := hω
  obtain ⟨x,q,hq,hcut⟩ := flat_cut hn s τ y
  refine or_iff_not_imp_left.mpr fun h' => ⟨x,?_⟩
  have hu' : q + l/2*|(x:ℝ)-y| ≤ z*B + τ*v :=
    le_of_not_gt fun hbad => h' ((excess_iff hn _ _ _ _ _).mpr ⟨y,hy,x,q,hq,hbad⟩)
  have hx : |(x:ℝ)-shiftBase F| ≤ |(x:ℝ)-y| + B/l :=
    (abs_sub_le _ (y:ℝ) _).trans (add_le_add le_rfl (hm y hy))
  have hxx := mul_le_mul_of_nonneg_left hx hl.le
  rw [mul_add,mul_div_cancel₀ _ hl.ne'] at hxx
  unfold field at he ⊢
  linarith only [hcut,hu',hxx,he,ha]

lemma joined_window {X : Stage.{u} C c} (H : Clocks P N)
    (ht : X.active t) (hs : X.active s) (htr : t ≤ r)
    (hτ : C * (s + X.D s) ≤ (t:ℝ)) (hz : 1 ≤ z)
    (hb : 0 < b) (ha : b + C*X.D s + z*X.D t + X.D t/2 ≤ a)
    (hF : narrow F (X.w t)) :
    P.real (field N ⁻¹' high r (a + Upright.Growth.mean P N r 0) F) ≤
      C * Real.exp (-(c*z)) + 8 * (1/b + 1/(X.l t/2*X.w s)) * X.L r := by
  obtain ⟨τ,hτ',hc⟩ := Stage.steer hs
  have he : τ ≤ t := by exact_mod_cast hτ'.trans hτ
  simpa only [tsub_add_cancel_of_le (he.trans htr)] using
    window_bound X.I X.V H (Stage.tails ht) hc he (Stage.width hs) (Stage.slope ht)
      hz hb ha hF (r-τ)

end TetrominoDeposition.Sh.UprightScales.Mult
