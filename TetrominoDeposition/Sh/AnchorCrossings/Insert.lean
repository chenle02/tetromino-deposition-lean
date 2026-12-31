/- Le Chen. D2. Panel changes and preservation of the square reward. -/
module

public import TetrominoDeposition.Sh.AnchorCrossingsTarget
public import TetrominoDeposition.Shells.CuttingPlanarity.Cutting
public import TetrominoDeposition.Shells.Lines.Attained
public import TetrominoDeposition.Shells.Common.PointStep
public import TetrominoDeposition.Shells.Lines.Batch
public import TetrominoDeposition.Shells.Selected.StayInsert

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Crossing
open Shells Shells.CuttingPlanarity
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree More Allowed)
open Refill (cost)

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

/-- The post of each old decision remains on the list. All decisions,
including moves, pay one in anchor units. -/
theorem pay_mono {X Y : AxisZ} {a b : Layer} {p q : History}
    (hp : p.Across X none a b) (hq : q.Across Y none a b)
    (he : ∀ t z, Launch X t z → Launch Y t z)
    (hs : ∀ c, IsLayer none c → c ∈ Icc a b → q.site c = p.site c) :
    Anchor.pay p ≤ Anchor.pay q := by
  have hn : (p.steps.map Decision.post).Nodup :=
    (List.pairwise_map.mpr hp.1.2.2.2.1).imp fun h => ne_of_lt h
  have hsub : p.steps.map Decision.post ⊆ q.steps.map Decision.post := by
    intro l hl
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hl
    obtain ⟨-,hu,_,hb,hr⟩ := hp.1.2.2.2.2.1 e hem
    obtain ⟨t,g,ht,rfl,hpost,-⟩ := Diameter.splice_required.mp hr
    rw [hpost] at hu ⊢
    have lo := hp.2.1.symm.trans_le hb
    have hi := hu.trans_eq hp.2.2
    have eq := hs (before t) (.inl rfl) ⟨lo,(Diameter.splice_before_lt_after t).le.trans hi⟩
    obtain ⟨d,hd,hd',-⟩ := hq.1.2.2.2.2.2 _ _ _
      (hq.2.1.trans_le lo) (hi.trans_eq hq.2.2.symm)
      (Diameter.splice_required.mpr ⟨t,g,by rw [eq]; exact he _ _ ht,rfl,rfl,rfl⟩)
    exact List.mem_map.mpr ⟨d,hd,hd'⟩
  have H := hn.length_le_of_subset hsub
  simp only [List.length_map] at H
  exact Nat.cast_le.mpr H

theorem retain {X Y : Clock} {N : Points} {a b : Layer} {p : History}
    (fin : N.Finite) (ha : Adds N X Y) (hp : p.Across X.1 none a b) (v : ℝ) :
    ∃ q : History, q.Across Y.1 none a b ∧ q.start = p.start ∧ q.finish = p.finish ∧
      cost v q ≤ cost v p ∧ ∀ c, IsLayer none c → c ∈ Icc a b → q.site c = p.site c := by
  let A : Set AxisZ := {Z | ∃ q : History, q.Across Z none a b ∧ q.start = p.start ∧
    q.finish = p.finish ∧ Anchor.pay p ≤ Anchor.pay q ∧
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

end TetrominoDeposition.Sh.Crossing
