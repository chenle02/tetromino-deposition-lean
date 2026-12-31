/-
Le Chen. Chapter 20. Deterministic comparison of the three straight scores with the
continuation profile.
-/
module

public import TetrominoDeposition.Sh.Tests.Paths
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical Shells Anchor

variable {n : Counts} {s t ℓ : Time} {i : ℤ} {p : History} {v κ h ε δ R : ℝ}

/-- A pair of opposite tilts charges the absolute displacement. -/
lemma tilt_pair (ha : PathAgreement) (hm : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hst : s ≤ t) (hp : path n (pre t) (pre s) p)
    (hi : p.start = i) (h : ℝ) :
    pay p + h * |(p.finish : ℝ) - i| ≤
      max (score 1 n full i ⟨(s,t),hst⟩ .output h)
          (score 1 n full i ⟨(s,t),hst⟩ .output (-h)) := by
  have hu (u : ℝ) : pay p + u * ((p.finish : ℝ) - i) ≤
      score 1 n full i ⟨(s,t),hst⟩ .output u :=
    (straight_max ha hm hs hn hst i u).2 ⟨p,hp,hi,rfl⟩
  rcases le_total 0 ((p.finish : ℝ) - i) with h₁|h₁
  · rw [abs_of_nonneg h₁]
    exact le_max_of_le_left (hu h)
  · rw [abs_of_nonpos h₁, mul_neg, ← neg_mul]
    exact le_max_of_le_right (hu (-h))

/-- Compare the paid prefix with a fresh flat winner on the same window.
The two cut positions can each cost one continuation error. -/
lemma prefix_lower (ha : PathAgreement) (hm : PathMaxima) (hs : ScoreMaxima)
    (hw : WordLaw) (hn : good n) (hst : s ≤ t)
    (hp : path n (pre t) (pre s) p) (hi : p.start = i)
    (hwin : pay p + free n s p.finish = free n t i)
    (hbound : score 1 n full i ⟨(s,t),hst⟩ .output 0 ≤ R)
    (hflat : ∀ x : ℤ, |(x : ℝ) - i| ≤ R → |free n s x - free n s i| ≤ ε) :
    score 1 n full i ⟨(s,t),hst⟩ .output 0 - 2 * ε ≤ pay p := by
  have hmax := flat_max ha hm hs hn hst i
  have close (q : History) (hq : path n (pre t) (pre s) q) (hx : q.start = i) :
      |free n s q.finish - free n s i| ≤ ε := by
    apply hflat
    have hd := distance_le_pay ha hw hn hst hq
    rw [hx] at hd
    exact hd.trans ((hmax.2 ⟨q,hq,hx,rfl⟩).trans hbound)
  obtain ⟨q,hq,hx,he⟩ := hmax.1
  have hc := pay_add_free_le ha hm hs hn hq
  rw [hx] at hc
  linarith only [hc,hwin,he,(abs_le.mp (close p hp hi)).2,(abs_le.mp (close q hq hx)).1]

/-- Three straight estimates and uniform flatness within R suffice for every
maximizing history. At reward one the flat upper bound itself controls
the range of both comparison paths. -/
lemma segment_of_straight (ha : PathAgreement) (hm : PathMaxima) (hs : ScoreMaxima)
    (hw : WordLaw) (hn : good n) (hδ : 0 < δ) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hκ : κ ≤ δ * h / 16) (hε : ε = δ * h / 100)
    (h₀ : let F := score 1 n full i ⟨(t-ℓ,t),tsub_le_self⟩ .output 0
          v * ℓ - ε * ℓ ≤ F ∧ F ≤ R)
    (hplus : score 1 n full i ⟨(t-ℓ,t),tsub_le_self⟩ .output h ≤ ℓ * (v + κ + ε))
    (hminus : score 1 n full i ⟨(t-ℓ,t),tsub_le_self⟩ .output (-h) ≤ ℓ * (v + κ + ε))
    (hflat : ∀ x : ℤ, |(x : ℝ) - i| ≤ R →
      |free n (t-ℓ) x - free n (t-ℓ) i| ≤ ε * ℓ) :
    ¬ segmentFailure n v t ℓ i δ := by
  rintro ⟨p,hp,hi,hwin,hbad⟩
  let q := p.restrict (pre t) (pre (t-ℓ))
  obtain ⟨hq,hstart,hend,hcut⟩ := winner_cut ha hm hs hn (tsub_le_self : t-ℓ ≤ t) hp hi hwin
  change q.finish = p.site (pre (t-ℓ)) at hend
  rw [← hend] at hcut
  have hl := prefix_lower ha hm hs hw hn tsub_le_self hq hstart hcut h₀.2 hflat
  have hu := (tilt_pair ha hm hs hn tsub_le_self hq hstart h).trans (max_le hplus hminus)
  have low : v * ℓ - 3 * (ε * ℓ) ≤ pay q := by linarith only [hl,h₀.1]
  have hr : 0 ≤ (ℓ : ℝ) := ℓ.2
  have hsmall : (κ + 4 * ε) * ℓ ≤ δ * h * ℓ := by
    apply mul_le_mul_of_nonneg_right _ hr
    rw [hε]
    linarith only [hκ,mul_pos hδ hh]
  have hsize : δ * h * ℓ ≤ δ * ℓ :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hδ.le hh₁) hr
  have hd : |(q.finish : ℝ) - i| ≤ δ * ℓ := by
    apply le_of_mul_le_mul_left _ hh
    linarith only [low,hu,hsmall]
  have he : 3 * (ε * ℓ) ≤ δ * ℓ := by
    rw [hε]
    linarith only [hsize,mul_nonneg hδ.le hr]
  have hpay : |pay q - v * ℓ| ≤ δ * ℓ := by
    have ha' := mul_nonneg hh.le (abs_nonneg ((q.finish : ℝ) - i))
    have he' : 0 ≤ ε * ℓ := by rw [hε]; positivity
    exact abs_le.mpr ⟨by linarith only [low,he],by linarith only [hu,ha',hsmall,hsize,he']⟩
  rw [hend] at hd
  exact hbad.elim (not_lt.mpr hd) (not_lt.mpr hpay)

end TetrominoDeposition.Sh.AnchorTest
