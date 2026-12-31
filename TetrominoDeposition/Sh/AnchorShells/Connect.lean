/-
Le Chen. Square IV.2. Attach the three pieces at a quiet cut. The centered ordinary prefix has
no decision with post at zero. Its site at both faces is therefore its finish, and trimming it
retains the full pay. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Middle

import Mathlib.Data.List.TakeWhile

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.Square

open Cell (AxisZ)

variable {X : AxisZ} {p q : History} {a b : Layer} {o : ZeroOption}

lemma past_cut (hp : p.Across X none a (after 0)) {d : Decision} (hd : d ∈ p.steps) :
    d.post < before 0 := by
  obtain ⟨_,hle,_,_,hr⟩ := hp.1.2.2.2.2.1 d hd
  obtain ⟨t,e,ht,_,he,_⟩ := Exchange.required_ordinary.mp hr
  rw [he,hp.2.2] at hle
  rw [he]
  have h0 := time_mono hle
  exact earlier (show t < 0 from lt_of_le_of_ne h0 (CuttingPlanarity.launch_ne_zero ht))

lemma at_zero_finish (hp : p.Across X none a (after 0)) {c : Layer} (ht : time c = 0) :
    p.site c = p.finish := by
  have he (x : Layer) (hx : time x = 0) :
      p.steps.takeWhile (fun d => decide (d.post ≤ x)) = p.steps :=
    List.takeWhile_eq_self_iff.mpr fun _ hd =>
      decide_eq_true ((past_cut hp hd).le.trans (hx ▸ before_le x))
  rw [History.finish,History.site,History.site,he c ht,he p.last (by rw [hp.2.2];rfl)]

lemma trim (hc : Cutting X) (hp : p.Across X none a (after 0)) (ha : a ≤ before 0)
    (o : ZeroOption) :
    ∃ l : History, Endpoints X o a (before 0) p.start p.finish l ∧
      l.anchorReward = p.anchorReward ∧ ∀ c ∈ Icc a (before 0), l.site c = p.site c := by
  have ha' : p.On none a := hp.2.1 ▸ on_first hp.1
  have hb' : p.On none (before 0) :=
    ⟨before_layer _ _,hp.2.1.trans_le ha,(before_after 0).le.trans_eq hp.2.2.symm⟩
  have hcut := cut_endpoints hc hp.1 ha' hb' ha
  rw [show p.site a = p.start by rw [← hp.2.1]; exact at_first hp.1,
    at_zero_finish hp (c := before 0) rfl] at hcut
  refine ⟨_,Passive.endpoints (.inl le_rfl) hcut o,?_,fun _ h => cut_site hc hp.1 ha' hb' h⟩
  have he : (p.restrict a (before 0)).steps = p.steps := by
    exact List.filter_eq_self.mpr fun _ hd =>
      decide_eq_true ⟨hp.2.1.symm.trans_lt (after_first hp.1 hd),(past_cut hp hd).le⟩
  rw [History.anchorReward,he]
  rfl

/-- Join an arbitrary admissible insertion and shift. Return the
actual sites on the exterior, not just the endpoint pair. -/
lemma connect (hc : Cutting X) (hp : p.Across X none a (after 0))
    (hq : q.Across X none (after 0) b) (ha : a ≤ before 0)
    (j : Option ℤ) (s : Bool) (m : ℤ)
    (h : if j = some p.finish then |m - p.finish| ≤ 1 else m = p.finish)
    (hy : q.start = if s then m-1 else m) :
    ∃ u : History, u.Across X (some (j,s)) a b ∧ u.start = p.start ∧
      (u.anchorReward:ℝ) = p.anchorReward + (if j = some p.finish then 1 else 0) +
        (q.anchorReward:ℝ) ∧
      u.site (before 0) = p.finish ∧ u.site (after 0) = q.start ∧
      (∀ c ∈ Icc a (before 0), u.site c = p.site c) ∧
      (∀ c ∈ Icc (after 0) b, u.site c = q.site c) := by
  obtain ⟨l,hl,el,sl⟩ := trim hc hp ha (some (j,s))
  obtain ⟨w,hw,ew⟩ := middle hc j s _ m _ h hy
  have hr : Endpoints X (some (j,s)) (after 0) b q.start q.finish q :=
    Passive.endpoints (.inr le_rfl) ⟨hq,rfl,rfl⟩ _
  obtain ⟨lv,ev,sv,_⟩ := join_points hc hl hw
  obtain ⟨lu,eu,su,tu⟩ := join_points hc lv hr
  have hb : after 0 ≤ b := hq.2.1.symm.trans_le (hq.1.2.2.1.trans_eq hq.2.2)
  have left (c : Layer) (h : c ∈ Icc a (before 0)) :
      ((l.join w).join q).site c = p.site c :=
    (su c ⟨h.1,h.2.trans (before_after 0).le⟩).trans ((sv c h).trans (sl c h))
  refine ⟨_,lu.1,lu.2.1,?_,?_,?_,left,tu⟩
  · rw [eu,ev,el,ew]
  · exact (left _ ⟨ha,le_rfl⟩).trans (at_zero_finish hp rfl)
  · rw [tu _ ⟨le_rfl,hb⟩,← hq.2.1,at_first hq.1]

end TetrominoDeposition.Shells.Variables.Square
