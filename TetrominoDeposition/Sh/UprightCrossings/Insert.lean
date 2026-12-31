/-
Le Chen. T:sh-order, I13e–g. D2. Panel changes and preservation of upright rewards. Book,
Chapter 20. Adapts Sh.AnchorCrossings.Insert.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Payment
public import TetrominoDeposition.Shells.CuttingPlanarity.Cutting
public import TetrominoDeposition.Shells.Lines.Attained
public import TetrominoDeposition.Shells.Common.PointStep
public import TetrominoDeposition.Shells.Lines.Batch
public import TetrominoDeposition.Shells.Selected.StayInsert

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells Shells.CuttingPlanarity
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree More Allowed)

/-- Realize a finite set of launches at distinct, unused, nonzero times. -/
theorem realize (X : Clock) {N : Points} (fin : N.Finite)
    (hn : ∀ q ∈ N, q.1 ≠ 0) (hq : ∀ q ∈ N, ∀ z, ¬ Launch X.1 q.1 z)
    (hd : ∀ q ∈ N, ∀ r ∈ N, q.1 = r.1 → q = r) : ∃ Y, Adds N X Y := by
  induction N, fin using Set.Finite.induction_on with
  | empty => exact ⟨X,hq,fun _ _ => by simp⟩
  | @insert q N hqN _ ih =>
    have sub := Set.subset_insert q N
    obtain ⟨Y,_,hy⟩ := ih (fun r hr => hn r (sub hr)) (fun r hr => hq r (sub hr))
      (fun r hr s hs => hd r (sub hr) s (sub hs))
    have h : ∀ z, ¬ Launch Y.1 q.1 z := by
      intro z hz
      rcases (hy _ _).mp hz with ho | ho
      · exact hq _ (mem_insert _ _) z ho
      · exact hqN ((hd q (mem_insert _ _) _ (sub ho) rfl).symm ▸ ho)
    obtain ⟨hr,he⟩ := Common.point_step (z := q.2) Y.2 h
    refine ⟨⟨_,hr⟩,hq,fun s z => ?_⟩
    rw [he,hy,mem_insert_iff,show (s,z) = q ↔ s = q.1 ∧ z = q.2 from Prod.ext_iff]
    have hp := hn q (mem_insert _ _)
    have hne : s = q.1 → s ≠ 0 := fun e => e.trans_ne hp
    change (Launch X.1 s z ∨ (s,z) ∈ N) ∨ (s ≠ 0 ∧ s = q.1 ∧ z = q.2) ↔
      Launch X.1 s z ∨ (s = q.1 ∧ z = q.2) ∨ (s,z) ∈ N
    tauto

/-- Each old decision is repeated with its original move, as can be
read from the sites on the two faces. Other payments are nonnegative. -/
theorem pay_mono {X Y : AxisZ} {a b : Layer} {p q : History}
    (hp : p.Across X none a b) (hq : q.Across Y none a b)
    (he : ∀ t z, Launch X t z → Launch Y t z)
    (hs : ∀ c, IsLayer none c → c ∈ Icc a b → q.site c = p.site c) :
    Upright.pay p ≤ Upright.pay q := by
  have hn {Z : AxisZ} {w : History} (hw : w.Valid Z none) : w.steps.Nodup :=
    (hw.2.2.2.1).imp fun {d e} h ht => h.ne (congrArg Decision.post ht)
  have hsub : p.steps.toFinset ⊆ q.steps.toFinset := by
    intro e hem
    have hem' := List.mem_toFinset.mp hem
    obtain ⟨-,hu,_,hb,hr⟩ := hp.1.2.2.2.2.1 e hem'
    obtain ⟨t,g,ht,rfl,hpost,htag⟩ := Diameter.splice_required.mp hr
    rw [hpost] at hu
    have lo := hp.2.1.symm.trans_le hb
    have hi := hu.trans_eq hp.2.2
    have lt := (Diameter.splice_before_lt_after t).le
    have eq := hs (before t) (.inl rfl) ⟨lo,lt.trans hi⟩
    have eq' := hs (after t) (.inr (.inl rfl)) ⟨lo.trans lt,hi⟩
    obtain ⟨d,hd,hd',hdz⟩ := hq.1.2.2.2.2.2 _ _ _
      (hq.2.1.trans_le lo) (hi.trans_eq hq.2.2.symm)
      (Diameter.splice_required.mpr ⟨t,g,by rw [eq]; exact he _ _ ht,rfl,rfl,rfl⟩)
    have heq : e.move = d.move := by
      rw [site_move hq.1 hd hd',eq,site_move hp.1 hem' hpost] at eq'
      exact (add_left_cancel eq').symm
    have epost := hpost.trans hd'.symm
    rw [eq] at hdz
    have etag := htag.trans hdz.symm
    have hed : e = d := by cases e; cases d; congr
    exact List.mem_toFinset.mpr (hed.symm ▸ hd)
  have hc : Bar.historyReward p ≤ Bar.historyReward q := by
    unfold Bar.historyReward
    rw [← List.sum_toFinset _ (hn hp.1),← List.sum_toFinset _ (hn hq.1)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun d hd _ =>
      (cash_bounds (hq.1.2.2.2.2.1 d (List.mem_toFinset.mp hd)).1).1
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr hc) (by norm_num : (0:ℝ) ≤ 4)

theorem retain {X Y : Clock} {N : Points} {a b : Layer} {p : History}
    (fin : N.Finite) (ha : Adds N X Y) (hp : p.Across X.1 none a b) (v : ℝ) :
    ∃ q : History, q.Across Y.1 none a b ∧ q.start = p.start ∧ q.finish = p.finish ∧
      cost v q ≤ cost v p ∧ ∀ c, IsLayer none c → c ∈ Icc a b → q.site c = p.site c := by
  let A : Set AxisZ := {Z | ∃ q : History, q.Across Z none a b ∧ q.start = p.start ∧
    q.finish = p.finish ∧ Upright.pay p ≤ Upright.pay q ∧
    ∀ c, IsLayer none c → c ∈ Icc a b → q.site c = p.site c}
  have hl : Lines.Lasting A := by
    constructor
    · rintro Z Z' _ _ he ⟨q,hq,hr⟩
      exact ⟨q,Diameter.splice_persist hq (fun t _ _ e => he t _),hr⟩
    · rintro D Z Z' _ _ t _ z _ hquiet hnew ⟨q,hq,h₁,h₂,h₃,h₄⟩
      obtain ⟨r,hr,r₁,r₂,_,r₄⟩ := Selected.stay_insert (cutting Z) (cutting Z') hquiet hnew hq
      exact ⟨r,hr,r₁.trans h₁,r₂.trans h₂,h₃.trans (pay_mono hq hr
        (fun t z hz => (hnew t z).mpr (.inl hz)) r₄),
        fun c hc hd => (r₄ c hc hd).trans (h₄ c hc hd)⟩
  have hm : More X.1 Y.1 N := ⟨fin,ha.2,Y.2⟩
  obtain ⟨q,hq,h₁,h₂,h₃,h₄⟩ := hm.lasting X.2 ha.1 hl ⟨p,hp,rfl,rfl,le_rfl,fun _ _ _ => rfl⟩
  refine ⟨q,hq,h₁,h₂,?_,h₄⟩
  simp only [cost,History.duration,hq.2.1,hq.2.2,hp.2.1,hp.2.2]
  exact sub_le_sub_left h₃ _

end TetrominoDeposition.Sh.Upright.Crossing
