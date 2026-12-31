/-
Le Chen. Lower bounds on tilted maxima with an exponential tail. Book, Chapter 16
(E:tt-compact-lower), from one flat winner over the whole duration. The allowance is M y in
place of the book's M + y.
-/
module

public import TetrominoDeposition.Shells.Tilted.Lower
public import TetrominoDeposition.Shells.Variables.ScaleRatios
public import TetrominoDeposition.Cell.IncomingTilt
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Shells.Tilted

open Graphical (Counts Time good)
open Variables (Scales)

universe u

/-- The displacement i and the reward q of a flat winner from the output zero. -/
def FlatWinner (n : Counts) (m : Cell.Bits) (t : Time) (i q : ℤ) : Prop :=
  (i,q) ∈ Cell.choices n (Cell.marks m) 0 (Cell.initialWindow t) .output ∧
    (q:ℝ) = Cell.lineScore n (Cell.marks m) 0 (Cell.initialWindow t) .output 0

lemma flat_exists {n : Counts} (hn : good n) (he : Cell.exactDepth n) (m : Cell.Bits)
    (t : Time) : ∃ i q, FlatWinner n m t i q := by
  obtain ⟨⟨i,q⟩,hq,hp⟩ := (Cell.score_is_max (b := Cell.marks m) (z := 0)
    (w := Cell.initialWindow t) (side := .output) (u := 0) hn he).1
  exact ⟨i,q,hq,by simpa [Cell.pay] using hp⟩

lemma flat_height {n : Counts} (hn : good n) (m : Cell.Bits) (t : Time) :
    Endgame.height n m t 0 0 =
      Cell.lineScore n (Cell.marks m) 0 (Cell.initialWindow t) .output 0 := by
  have h := Cell.affine_height hn (Cell.marks m) t 0 0
  have e : (fun x : ℤ => (0:ℝ)*(x:ℝ)) = 0 := by
    funext x
    simp
  rw [e,zero_mul,sub_zero] at h
  exact h

/-- Outside the two flat events every flat winner is short and has a small cost. -/
lemma flat_control {n : Counts} (hn : good n) {m : Cell.Bits} {t : Time} {v a b : ℝ}
    (h₁ : ¬ a < |Endgame.height n m t 0 0 - (t:ℝ)*v|)
    (h₂ : ¬ Endgame.missed .start 0 b n m t 0) {i q : ℤ} (hw : FlatWinner n m t i q) :
    |(i:ℝ)| ≤ b ∧ |(q:ℝ)-(t:ℝ)*v| ≤ a := by
  have hh := flat_height hn m t
  refine ⟨?_,by rw [hw.2,← hh]; exact not_lt.mp h₁⟩
  have hp : Cell.passage n (Cell.marks m) 0 t i 0 = ↑q := by
    simpa [Cell.choices,Cell.initialWindow,Cell.EndFixed.start,Cell.EndFixed.finish] using hw.1
  obtain ⟨cs,hr⟩ := ((Cell.passage_coe hn bot_le).mp hp).1
  by_contra hb
  refine h₂ ⟨(cs,i,q),hr,?_,?_⟩
  · rw [hh,← hw.2]
    simp [Endgame.offer]
  · simpa [Endgame.Within,Endgame.distance] using hb

/-- Any flat winner gives a lower bound at every tilt. -/
lemma flat_lower {n : Counts} (hn : good n) (he : Cell.exactDepth n) {m : Cell.Bits}
    {t : Time} {i q : ℤ} (hw : FlatWinner n m t i q) (h : ℝ) :
    q + h*i ≤ Cell.lineScore n (Cell.marks m) 0 (Cell.initialWindow t) .output h := by
  have hs := (Cell.score_is_max (u := h) hn he).2 (mem_image_of_mem _ hw.1)
  simpa [Cell.pay,Cell.EndFixed.start,Cell.EndFixed.finish] using hs

/-- E:fixed-score-tails at one horizon, for every flat winner. All constants
precede the realization. -/
lemma flat_tail {α : unitInterval} {v B : ℝ → ℝ} (hF : Cell.FixedTailBounds.{u} α v B) :
    ∃ t₀ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        ∀ (t : Time) (z : ℝ), t₀ ≤ (t:ℝ) → 1 ≤ z →
          P.real {ω | ¬ ∀ i q, FlatWinner (N ω) (M ω) t i q →
            |(i:ℝ)| ≤ z*B t^2 ∧ |(q:ℝ)-(t:ℝ)*v 0| ≤ z*B t} ≤ C*Real.exp (-(c*z)) := by
  obtain ⟨-,t₀,C,c,hC,hc,h⟩ := hF
  refine ⟨t₀,C,c,hC,hc,fun Ω _ P _ N M hm t z ht hz => ?_⟩
  refine le_trans ?_ ((h Ω P N M hm).2.1 t ht t le_rfl 0 z hz)
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (measureReal_union_le _ _)
  filter_upwards [Cell.search_event hm.1] with ω hω hbad
  by_contra hn
  rw [mem_union,not_or] at hn
  exact hbad fun i q hw => flat_control hω.1 hn.1 hn.2 hw

/-- The lower free-end bound, E:tt-compact-lower. Durations M r with M ≥ 1 real,
all tilts |h| ≤ P₀/b(r) at once, allowance C M y at probability C exp(-c y). -/
lemma compact_lower {α : unitInterval} {S : Scales} {v : ℝ → ℝ} (hS : S.Physical v)
    (hF : Cell.FixedTailBounds.{u} α v S.B) {P₀ : ℝ} (hP : 0 ≤ P₀) :
    ∃ C c r₀ : ℝ, 0 < C ∧ 0 < c ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        ∀ (r K y : ℝ) (t : Time), r₀ ≤ r → 1 ≤ K → 1 ≤ y → (t:ℝ) = K*r →
          P.real {ω | ¬ ∀ p : ℝ, |p| ≤ P₀ →
            -(C*K*y*S.B r) ≤ excess N M v (p/S.B r) t ω} ≤ C*Real.exp (-(c*y)) := by
  obtain ⟨t₀,C,c,hC,hc,h⟩ := flat_tail hF
  refine ⟨max C (1+P₀),c,max t₀ S.t₀,lt_max_of_lt_left hC,hc,le_max_right _ _,?_⟩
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
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((h Ω P N M hm t y ((le_max_left _ _).trans (hr.trans hrt)) hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  filter_upwards [Cell.search_event hm.1] with ω hω hbad hgood
  refine hbad fun p hp => ?_
  obtain ⟨i,q,hw⟩ := flat_exists hω.1 hω.2 (M ω) t
  obtain ⟨hi,hq⟩ := hgood i q hw
  have hl := flat_lower hω.1 hω.2 hw (p/S.B r)
  have h₁ : |p/S.B r*i| ≤ P₀*K*y*S.B r := by
    rw [abs_mul,abs_div,abs_of_pos hB]
    calc |p|/S.B r*|(i:ℝ)| ≤ P₀/S.B r*(y*(K*S.B r^2)) :=
          mul_le_mul (div_le_div_of_nonneg_right hp hB.le)
            (hi.trans (mul_le_mul_of_nonneg_left hW (by linarith))) (abs_nonneg _) (by positivity)
      _ = P₀*K*y*S.B r := by field_simp
  have h₂ : y*S.B t ≤ K*y*S.B r := by nlinarith
  have h₃ : (1+P₀)*(K*y*S.B r) ≤ max C (1+P₀)*(K*y*S.B r) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have h₄ := (abs_le.mp h₁).1
  have h₅ := (abs_le.mp hq).1
  change _ ≤ Cell.lineScore (N ω) (Cell.marks (M ω)) 0 (Cell.initialWindow t) .output _ - _
  nlinarith

end TetrominoDeposition.Shells.Tilted
