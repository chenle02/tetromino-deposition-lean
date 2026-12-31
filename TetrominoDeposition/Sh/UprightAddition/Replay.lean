/-
Le Chen. T:sh-order, I11c. Separated launch certificates survive small retimings. Book,
Chapter 20. Adapts Shells.Transfers.LiftReplay and LiftFine.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Fill
public import TetrominoDeposition.Sh.UprightAddition.Trim
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Interior
open Transfers (Tight lift_grid lift_confined)
variable {A : Payment} {a b l u : ℝ} {p : History} {X Y : AxisZ} {f : ℝ → ℝ}

lemma replay_points (A : Payment) (f : ℝ → ℝ) (p : History) :
    A.total (replay f p) = A.total p := by
  have he : A.points ∘ retime f = A.points := by
    funext d
    exact A.fixed _ _ rfl rfl
  simp only [Payment.total,replay,List.map_map,he]

lemma lift_replay (A : Payment) (hp : Loose X l u p) (hl : l ∈ certTimes p) (hu : u ∈ certTimes p)
    (hy : RegularAxis Y) (hf : Placed p Y a b f) (ho : StrictMonoOn f (certTimes p)) :
    ∃ q : History, q.Across Y none (before (f l)) (after (f u)) ∧
      q.site = (replay f p).site ∧ A.total p ≤ A.total q := by
  let w : History := {replay f p with first := before (f l), last := after (f u)}
  have hw : Loose Y (f l) (f u) w := by
    refine ⟨rfl,rfl,List.pairwise_map.mpr (hp.order.imp_of_mem ?_),?_⟩
    · intro d e hd he hde
      have hd' := (hp.action d hd).2.1
      have he' := (hp.action e he).2.1
      have hs := cert_after_lt_after.mp ((hd'.symm.trans_lt hde).trans_eq he')
      exact cert_after_lt_after.mpr (ho (certTimes_mem hd) (certTimes_mem he) hs)
    · intro d hd
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
      obtain ⟨ha,_,ht,z,hz,hi,_⟩ := hp.action e he
      have hm := certTimes_mem he
      refine ⟨ha,rfl,⟨ho.monotoneOn hl hm ht.1,ho.monotoneOn hm hu ht.2⟩,z,hz,?_,
        hf.launch _ he _ hz⟩
      exact hi.trans (replay_before hp (fun _ h => ho.lt_iff_lt h hm)).symm
  have hw' : f l ∈ certTimes w := by
    obtain ⟨d,hd,he⟩ := hl
    exact ⟨retime f d,List.mem_map.mpr ⟨d,hd,rfl⟩,congrArg f he⟩
  obtain ⟨q,hq,he,hr⟩ := lift_fill A hw hy hw'
  change A.total (replay f p) ≤ A.total q at hr
  rw [replay_points] at hr
  exact ⟨q,hq,he,hr⟩

private lemma lift_score {v l u ε x x' : ℝ} {p q : History} {f : ℝ → ℝ}
    (hv : 0 ≤ v) (hp : p.first = before l) (hp' : p.last = after u)
    (hq : q.first = before (f l)) (hq' : q.last = after (f u))
    (hr : A.total p ≤ A.total q) (hc : x ≤ score A v p)
    (hl : |f l - l| ≤ ε) (hu : |f u - u| ≤ ε) (he : 2*v*ε < x-x') :
    x' ≤ score A v q := by
  have hd : q.duration ≤ p.duration + 2*ε := by
    rw [History.duration,History.duration,hp,hp',hq,hq']
    change f u - f l ≤ u - l + 2*ε
    linarith only [(abs_le.mp hl).1,(abs_le.mp hu).2]
  unfold score at hc ⊢
  linarith only [hc,he,mul_le_mul_of_nonneg_left hd hv,
    show (A.total p : ℝ) ≤ A.total q from Int.cast_le.mpr hr]

lemma lift_fine {v a b r x y x' : ℝ} {X : AxisZ} {p : History}
    (hab : a < b) (hv : 0 ≤ v) (hx : x' < x) (hX : RegularAxis X)
    (hp : High A v a b r x y X p) (ht : Tight p) :
    ∀ᶠ n : ℕ in atTop, GridQuiet a b n X → ∀ Y, RegularAxis Y →
      GridExact a b n (certBox n) Y →
      Cell.Accepts true (pathCert a b n (certBox n) p) (grid a b n (certBox n) Y) →
      ∃ q, High A v a b r x' y Y q := by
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
  obtain ⟨q,hq,hsite,hr⟩ := lift_replay A (loose_of_across hs) hl hu hy hf ho
  exact ⟨q,hq.1,(Selected.before_mono (hf.inside _ hl).1).trans_eq hq.2.1.symm,
    hq.2.2.trans_le (Selected.after_mono (hf.inside _ hu).2),
    lift_confined hs hl hp.2.2.2.1 ho hq hsite,
    lift_score hv hp₁ hp₂ hq.2.1 hq.2.2 hr hp.2.2.2.2 (hd _ hl) (hd _ hu) hδ⟩

end TetrominoDeposition.Sh.A3
