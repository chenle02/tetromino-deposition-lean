/-
Le Chen. A tight segment survives on every sufficiently fine accepted mesh at a lower
threshold. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Transfers.Trim
public import TetrominoDeposition.Shells.Transfers.LiftGrid
public import TetrominoDeposition.Shells.Transfers.LiftReplay
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Transfers

open Cell (AxisZ)
open Interior

private lemma lift_score {v l u ε x x' : ℝ} {p q : History} {f : ℝ → ℝ}
    (hv : 0 ≤ v) (hp : p.first = before l) (hp' : p.last = after u)
    (hq : q.first = before (f l)) (hq' : q.last = after (f u))
    (hr : p.reward ≤ q.reward) (hc : x ≤ p.centered v)
    (hl : |f l - l| ≤ ε) (hu : |f u - u| ≤ ε) (he : 2*v*ε < x-x') :
    x' ≤ q.centered v := by
  have hd : q.duration ≤ p.duration + 2*ε := by
    rw [History.duration,History.duration,hp,hp',hq,hq']
    change f u - f l ≤ u - l + 2*ε
    linarith only [(abs_le.mp hl).1,(abs_le.mp hu).2]
  unfold History.centered at hc ⊢
  linarith only [hc,he,mul_le_mul_of_nonneg_left hd hv,
    show (p.reward : ℝ) ≤ q.reward from Int.cast_le.mpr hr]

lemma lift_fine {v a b r x y x' : ℝ} {X : AxisZ} {p : History}
    (hab : a < b) (hv : 0 ≤ v) (hx : x' < x) (hX : RegularAxis X)
    (hp : Success v a b r x y X p) (ht : Tight p) :
    ∀ᶠ n : ℕ in atTop, GridQuiet a b n X → ∀ Y, RegularAxis Y →
      GridExact a b n (certBox n) Y →
      Cell.Accepts true (pathCert a b n (certBox n) p) (grid a b n (certBox n) Y) →
      ∃ q, Success v a b r x' y Y q := by
  obtain ⟨l,u,hl,hu,hp₁,hp₂⟩ := ht
  have hs : p.Across X none (before l) (after u) := ⟨hp.1,hp₁,hp₂⟩
  have hal : a ≤ l := Prod.Lex.monotone_fst _ _ (hp.2.1.trans_eq hp₁)
  have hub : u ≤ b := Prod.Lex.monotone_fst _ _ (hp₂.symm.trans_le hp.2.2.1)
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (b-a)).const_mul (2*v)
  rw [mul_zero] at hlim
  filter_upwards [certGap_fine (certTimes_finite p) a b,eventually_gt_atTop (0:ℕ),
    certBox_fine p,hlim.eventually (gt_mem_nhds (sub_pos.mpr hx))] with n hg hn hc hδ
  intro hquiet Y hy he ha
  obtain ⟨f,hf,hd⟩ := lift_grid hX hs hc hab hal hub hn hquiet he ha
  have ho := hg.strict hd
  obtain ⟨q,hq,hsite,hr⟩ := lift_replay (loose_of_across hs) hl hu hy hf ho
  exact ⟨q,hq.1,(Selected.before_mono (hf.inside _ hl).1).trans_eq hq.2.1.symm,
    hq.2.2.trans_le (Selected.after_mono (hf.inside _ hu).2),
    lift_confined hs hl hp.2.2.2.1 ho hq hsite,
    lift_score hv hp₁ hp₂ hq.2.1 hq.2.2 hr hp.2.2.2.2 (hd _ hl) (hd _ hu) hδ⟩

end TetrominoDeposition.Shells.Transfers
