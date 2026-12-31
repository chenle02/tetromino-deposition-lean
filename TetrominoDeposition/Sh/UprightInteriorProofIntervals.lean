/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. A simultaneous
I11a event. Translation adapted from UprightDiameter.Ordinary.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofModel
public import TetrominoDeposition.Sh.UprightDiameter.Transport
public import TetrominoDeposition.Sh.UprightMeet.Window

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ)

open Graphical (Clocks Counts)
open Variables (Scales)
open Sh Sh.Upright
open PanelShift
open Diameter (slab)
open Sh.Upright.Trace.Meet (translate_clock translate_time translate_on translate_cost translate_pay)

universe u

private lemma scored_carry (r : ℝ) {p : History} {f : Price} {s : ℝ}
    (h : scored f p s) : scored f (carry r p) s := by
  obtain ⟨u,hu,hs⟩ := h
  refine ⟨u,?_,by rwa [translate_pay]⟩
  rw [Slab.carry_finish]
  exact hu

/-- Translate the same endpoints and all competing prices in both directions. -/
private lemma shifted {a T b b' : ℝ} {X : AxisZ} {n : Counts} {p : History} {f : Price}
    (hh : ∀ t : ℝ, t ≤ a+T → ∀ z, Launch X t z ↔ Launch (Anchor.axis n) (t + -(a+T)) z)
    (hp : Sh.Upright.Priced.Near X a T f b p) (hb : b ≤ b') :
    contender n (before (-T)) (after 0) f b' (carry (-(a+T)) p) := by
  have hin (q : History) (hq : slab a T X q) :
      path n (before (-T)) (after 0) (carry (-(a+T)) q) := by
    have h := translate_clock (X := X) (Y := Anchor.axis n) (a := a) (b := a+T)
      (r := -(a+T)) (fun t _ ht => hh t ht) hq
    rwa [show a + -(a+T) = -T by ring,add_neg_cancel] at h
  have hout (q : History) (hq : path n (before (-T)) (after 0) q) :
      slab a T X (carry (a+T) q) := by
    have h := translate_clock (X := Anchor.axis n) (Y := X) (a := -T) (b := 0)
      (r := a+T) (by
        intro t _ ht z
        have e := hh (t+(a+T)) (by linarith) z
        rw [add_neg_cancel_right] at e
        exact e.symm) hq
    rwa [show -T + (a+T) = a by ring,zero_add] at h
  have hs : Sh.Upright.Priced.Scores X a T f = totals n (before (-T)) (after 0) f := by
    ext s
    exact ⟨fun ⟨q,hq,he⟩ => ⟨_,hin q hq,scored_carry _ he⟩,
      fun ⟨q,hq,he⟩ => ⟨_,hout q hq,scored_carry _ he⟩⟩
  obtain ⟨hw,s,z,he,hz,hu⟩ := hp
  exact ⟨hin p hw,s,z,scored_carry _ he,hs ▸ hz,hu.trans hb⟩

private lemma pull {S : Scales} {v s A r : ℝ} {p : History}
    (h : Portions S v s A (carry r p)) : Portions S v s A p := by
  intro a b ha hb hab l hl
  have hw := h _ _ (translate_on r ha) (translate_on r hb) (slide_le.mpr hab)
    (hl.trans_eq (translate_time _ _ _).symm)
  obtain ⟨hc,hg⟩ := hw
  rw [translate_cost,translate_time] at hc
  refine ⟨hc,?_⟩
  intro c d h₁ h₂ h₃ h₄
  have he := hg _ _ (translate_on r h₁) (translate_on r h₂)
    ⟨slide_le.mpr h₃.1,slide_le.mpr h₃.2⟩ ⟨slide_le.mpr h₄.1,slide_le.mpr h₄.2⟩
  rwa [carry_site,carry_site,translate_time] at he

/-- One event from I11a for the entire window. At cutoff T/8 the
logarithmic duration ratio is constant, even for a translated clock. -/
lemma pairControl {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) (paths : UprightPaths.{u})
    {S : Scales} {g : ℝ → ℝ} (hS : S.Physical g) (hi : Intervals.{u} S (g 0)) :
    PairControl (P.prod P) (Slab.two N) S (g 0) := by
  intro K hK δ hδ
  obtain ⟨C,k,m,hC,_,_,_,h⟩ := hi (8+2*K) (by linarith)
  obtain ⟨u,hu,he⟩ := exit_tail hC hδ
  let L := u + Real.log (2+8) + Real.log (2+K)
  refine ⟨max 1 (C*L^k),le_max_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop (8*S.t₀),eventually_ge_atTop (8*(C*L^m))]
    with T ht hl a y
  have hs : S.t₀ ≤ T/8 := by linarith
  have hs₀ := one_pos.trans_le (hS.t₀_ge.trans hs)
  have ht₀ : 0 < T := by linarith
  have hst : T/8 ≤ T := by linarith
  have hr : T/(T/8) = 8 := by rw [div_eq_iff hs₀.ne']; ring
  have hb : S.B T ≤ (8+2*K)*S.B (T/8) := by
    have hh := (hS.ratios (T/8) T hs hst).2.2
    rw [hr] at hh
    apply (div_le_iff₀ (hS.pos _ hs₀)).mp
    exact hh.trans ((show Real.sqrt 8 ≤ 8 by rw [Real.sqrt_le_iff]; norm_num).trans
      (by linarith))
  obtain ⟨M,hM,hm⟩ := Sh.Upright.Priced.transport paths Ω P N hn (a+T)
  obtain ⟨E,_,_,hE,ho⟩ := h 0 T y u (hs.trans hst) hu
  refine le_trans ?_ ((hE _ _ M hM).trans he)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hm] with w hw
  rintro ⟨p,hp,hbad⟩ hmem
  have ht' : time (after 0) - time (before (-T)) = T := by change 0 - -T = T; simp
  have hL : C*(u + Real.log (2+T/(T/8)) + Real.log (2+K))^m ≤ T/8 := by
    rw [hr]
    change C*L^m ≤ _
    linarith
  have ho' := ho _ hw.1 hmem K (T/8) hK hs hL _ _ (Trace.Meet.whole ht₀)
    (hst.trans_eq ht'.symm) ht'.le
  rw [ht',hr] at ho'
  obtain ⟨hstart,hfinish,hnear⟩ := own_iff.mp hp
  have hq := shifted hw.2 hnear hb
  have he' : |(p.finish:ℝ) - p.start| ≤ (8+2*K)*S.W T := by
    have h₁ : |(p.start:ℝ) - y| ≤ K*S.W T := hstart
    have h₂ : |(p.finish:ℝ) - y| ≤ K*S.W T := hfinish
    have hw₀ : 0 ≤ S.W T := sq_nonneg _
    rw [← sub_sub_sub_cancel_right (p.finish:ℝ) p.start y]
    exact (abs_sub _ _).trans ((add_le_add h₂ h₁).trans (by linarith))
  have hpanel := ho'.2 1 true ((fun _ => (p.start,p.finish)),fun _ => 0) _ hq hstart
    (fun _ => by rw [Slab.carry_finish]; exact he')
  have hp' := pull hpanel
  apply hbad
  intro c d hc hd hcd l hlen
  obtain ⟨h₁,h₂⟩ := hp' c d hc hd hcd hlen
  have hbl := hS.pos l (hs₀.trans_le hlen)
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hbl.le),
    fun i j hi hj hx hy => (h₂ i j hi hj hx hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

end TetrominoDeposition.Shells.Interior.BarIn
