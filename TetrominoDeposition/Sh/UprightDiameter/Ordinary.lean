/-
Le Chen. IV.3, B. Apply I11a on one full interval. Book, Chapter 20. Clock translation
follows Sh/UprightMeet/Window and Sh/UprightExposure/Winners.
-/
module

public import TetrominoDeposition.Sh.UprightDiameter.Transport
public import TetrominoDeposition.Sh.UprightExposure.Winners

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Priced

open Graphical (Counts)
open Cell (AxisZ)
open Shells Shells.PanelShift
open Shells.Variables (Scales)
open Diameter (Layout slab)
open Trace.Meet (translate_clock translate_time translate_on translate_cost)
open Trace (scored_carry)

universe u

private lemma transfer {a T b b' : ℝ} {X : AxisZ} {n : Counts} {p : History} {f : Price}
    (hh : ∀ t : ℝ, t ≤ a+T → ∀ z, Launch X t z ↔ Launch (Anchor.axis n) (t + -(a+T)) z)
    (hp : Near X a T f b p) (hb : b ≤ b') :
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
  have hs : Scores X a T f = totals n (before (-T)) (after 0) f := by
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

theorem ordinaryFromIntervals : OrdinaryFromIntervals.{u} := by
  intro tr hp S g hs h Ω _ P _ N hn K hK
  obtain ⟨C,k,m,hC,_,_,_,hh⟩ := h (2*K) (by linarith)
  refine ⟨C,k,m,hC,?_⟩
  intro a T s D y hs₀ hst hD hy L hL n l hfit r
  obtain ⟨M,hM,hm⟩ := tr hp Ω P N hn (a+T)
  obtain ⟨E,_,_,he,ho⟩ := hh 0 T 0 y (hs₀.trans hst) hy
  apply le_trans _ (he _ _ M hM)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hm] with w hw
  rintro ⟨p,hp',hbad⟩ hmem
  have ht := one_pos.trans_le (hs.t₀_ge.trans (hs₀.trans hst))
  have ht' : time (after 0) - time (before (-T)) = T := by change 0 - -T = T; simp
  have ho' := ho _ hw.1 hmem (D+K) s (by linarith) hs₀
    (by rw [← add_assoc (2:ℝ) D K]; exact hL)
    _ _ (Trace.Meet.whole ht) (hst.trans_eq ht'.symm) ht'.le
  rw [ht',← add_assoc (2:ℝ) D K] at ho'
  have hb : S.B s ≤ 2*K*S.B s :=
    le_mul_of_one_le_left (hs.pos _ (one_pos.trans_le (hs.t₀_ge.trans hs₀))).le (by linarith)
  have hq := transfer hw.2 hp' hb
  have hW : 0 ≤ S.W T := sq_nonneg _
  obtain ⟨_,_,_,⟨u,hu,_⟩,_⟩ := hp'
  obtain ⟨j,hj,_⟩ := Layout.price_iff.mp hu
  apply hbad
  apply pull (r := -(a+T))
  cases l with
  | free x =>
    change x j = p.start at hj
    apply ho'.2 n false (fun i => (x i,0), r) _ hq
    · change |(p.start:ℝ) - 0| ≤ _
      rw [sub_zero,← hj]
      exact (hfit j).trans (mul_le_mul_of_nonneg_right (by linarith) hW)
    · simp
  | pairs x =>
    change x j = (p.start,p.finish) at hj
    have hj' : |((x j).1:ℝ)| ≤ K*S.W T ∧ |((x j).2:ℝ)| ≤ K*S.W T := hfit j
    rw [hj] at hj'
    apply ho'.2 n true (x,r) _ hq
    · change |(p.start:ℝ) - 0| ≤ _
      rw [sub_zero]
      exact hj'.1.trans (mul_le_mul_of_nonneg_right (by linarith) hW)
    · intro _
      have hf : (carry (-(a+T)) p).finish = p.finish := carry_site _ _ _
      rw [hf]
      change |(p.finish:ℝ) - p.start| ≤ _
      exact (abs_sub _ _).trans ((add_le_add hj'.2 hj'.1).trans_eq (by ring))

end TetrominoDeposition.Sh.Upright.Priced
