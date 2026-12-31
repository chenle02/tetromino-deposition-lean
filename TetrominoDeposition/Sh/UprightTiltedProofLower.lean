/-
Le Chen. T:sh-order, I10d. P:sh-bar-count III.2. Book, Chapter 20. The lower tail on one
long interval follows already from a flat winner. Adapted from Shells.Tilted.LowerFixed.
-/
module

public import TetrominoDeposition.Sh.UprightTiltedProofPassage

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.TiltedPanel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

universe u

open Anchor (pre)

/-- Control the displacement of a flat winner from its deficit and
the single fixed-endpoint penalty test. -/
lemma lower_test (paths : UprightPaths.{u}) {S : Scales} {v : ℝ → ℝ} (hS : S.Physical v)
    (hF : Upright.FixedTails.{u} (v 0) S.B) :
    ∃ t₀ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ (t : Time) (y : ℝ), t₀ ≤ (t:ℝ) → 1 ≤ y →
        P.real {ω | ¬ ∃ i : ℤ, |(i:ℝ)| ≤ 4*y*S.B t^2 ∧ ∀ h : ℝ,
          -(y*S.B t) + h*i ≤ Upright.excess N v h t ω} ≤ C * Real.exp (-(c*y)) := by
  obtain ⟨C,c,t₀,hC,hc,h₀,h⟩ := hF
  refine ⟨t₀,C+C,c,by positivity,hc,?_⟩
  intro Ω _ P _ N hn t y ht hy
  have hB := hS.pos _ (zero_lt_one.trans_le (h₀.trans ht))
  obtain ⟨hu,hl⟩ := h Ω P N hn t ht y hy
  have hi := hu {0} (by simp [sq_nonneg])
  rw [add_mul]
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((measureReal_union_le _ _).trans (add_le_add hi (hl t le_rfl)))
  filter_upwards [Cell.search_event hn] with ω hw hbad
  by_contra hnot
  obtain ⟨hup,hlo⟩ := not_or.mp hnot
  have hag := ((paths.agreement (N ω) hw.1).2 0 t bot_le 0).2.2
  obtain ⟨p,hp,hs,he⟩ := (hag 0).1
  have hlow : (t:ℝ) * v 0 - pay p ≤ y*S.B t := by
    simp only [tilted,zero_mul,add_zero] at he
    rw [he]
    exact le_of_not_gt hlo
  obtain ⟨q,hq,hpq⟩ := finite_best paths hw.1 hp
  rw [hs] at hq
  have hh : q - (t:ℝ)*v 0 + |(p.finish:ℝ)| / (2*S.B t) ≤ y*S.B t := by
    by_contra! hf
    exact hup ⟨0,bot_le,0,rfl,p.finish,q,hq,by simpa using hf⟩
  refine hbad ⟨p.finish,?_,?_⟩
  · have hd : |(p.finish:ℝ)| / (2*S.B t) ≤ 2*y*S.B t := by linarith
    have := (div_le_iff₀ (by positivity)).mp hd
    linarith
  · intro h
    have hg := (hag h).2 ⟨p,hp,hs,rfl⟩
    change tilted h p ≤ field N t h 0 ω at hg
    rw [tilted,hs,Int.cast_zero,sub_zero] at hg
    unfold Upright.excess
    linarith

/-- The lower free-end bound, E:tt-compact-lower. Durations M r with M ≥ 1 real,
all tilts |h| ≤ P₀/b(r) at once, allowance C M y at probability C exp(-c y). -/
lemma compact_lower (paths : UprightPaths.{u}) {S : Scales} {v : ℝ → ℝ} (hS : S.Physical v)
    (hF : Upright.FixedTails.{u} (v 0) S.B) {P₀ : ℝ} (hP : 0 ≤ P₀) :
    ∃ C c r₀ : ℝ, 0 < C ∧ 0 < c ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks 1 P N M →
        ∀ (r K y : ℝ) (t : Time), r₀ ≤ r → 1 ≤ K → 1 ≤ y → (t:ℝ) = K*r →
          P.real {ω | ¬ ∀ p : ℝ, |p| ≤ P₀ →
            -(C*K*y*S.B r) ≤ barExcess N M v (p/S.B r) t ω} ≤ C*Real.exp (-(c*y)) := by
  obtain ⟨t₀,C,c,hC,hc,h⟩ := lower_test paths hS hF
  refine ⟨max C (1+4*P₀),c,max t₀ S.t₀,lt_max_of_lt_left hC,hc,le_max_right _ _,?_⟩
  intro Ω _ P _ N M hm r K y t hr hK hy ht
  have hr₁ : S.t₀ ≤ r := (le_max_right _ _).trans hr
  have hr₀ : 0 < r := hS.t₀_pos.trans_le hr₁
  have hrt : r ≤ (t:ℝ) := ht ▸ le_mul_of_one_le_left hr₀.le hK
  have hB := hS.pos r hr₀
  have hBt := hS.pos (t:ℝ) (hr₀.trans_le hrt)
  have hW : S.B t^2 ≤ K*S.B r^2 := by
    have := hS.upperWidth hr₁ hrt
    rwa [show (t:ℝ)/r = K by rw [ht,mul_div_cancel_right₀ _ hr₀.ne']] at this
  have hB₂ : S.B t ≤ K*S.B r := by
    refine le_of_sq_le_sq (hW.trans ?_) (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    ((h Ω P N hm.1 t y ((le_max_left _ _).trans (hr.trans hrt)) hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  rintro ω hbad ⟨i,hi,hw⟩
  refine hbad fun p hp => ?_
  have h₁ : |p/S.B r*i| ≤ 4*P₀*K*y*S.B r := by
    rw [abs_mul,abs_div,abs_of_pos hB]
    calc |p|/S.B r*|(i:ℝ)| ≤ P₀/S.B r*(4*y*(K*S.B r^2)) :=
          mul_le_mul (div_le_div_of_nonneg_right hp hB.le)
            (hi.trans (mul_le_mul_of_nonneg_left hW (by linarith))) (abs_nonneg _) (by positivity)
      _ = 4*P₀*K*y*S.B r := by field_simp
  have h₂ : y*S.B t ≤ K*y*S.B r := by nlinarith
  have h₃ : (1+4*P₀)*(K*y*S.B r) ≤ max C (1+4*P₀)*(K*y*S.B r) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine le_trans ?_ (hw (p/S.B r))
  linarith only [h₂,h₃,(abs_le.mp h₁).1]

end TetrominoDeposition.Sh.Upright.TiltedPanel
