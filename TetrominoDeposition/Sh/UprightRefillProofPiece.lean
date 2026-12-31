/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Control the confined benchmark by joining three
paths. Adapted from Exchange.OptionsChild. Both marked ends use ordinary layers. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofPay
public import TetrominoDeposition.Sh.UprightRefillProofPrices
public import TetrominoDeposition.Exchange.OptionsChild

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.ExteriorPrice

open Graphical (Counts good regular ring Clocks Time)
open Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Cell (AxisZ)
open Exchange.PriceRead (only only_iff only_finite arrive_finite finite sum_meas)
open Shells.Count (Rewards whole)
variable {N a t y V w b : ℝ} {Y : AxisZ} {f : Rewards} {j : Bool} {g : ℤ → ℤ → WithBot ℝ}
  {q : History}
open Shells.Count (window_start window_stop)

def Kept (a t y V w b : ℝ) (f : Price) (Y : AxisZ) (p : History) : Prop :=
  Interior.Confined a t y V Y p ∧
    (∃ s M, scored f p s ∧ IsGreatest {x | ∃ p, Runs (Interior.Confined a t y V Y) f p x} M ∧
      M - s ≤ b) ∧ p.Confined none (siteWindow y w)

def Bad (a t y V w b h l : ℝ) (f : Price) (Y : AxisZ) : Prop :=
  ∃ p q, Kept a t y V w b f Y p ∧ Kept a t y V w b f Y q ∧
    ¬ (p.Close q none h ∧ Interior.MeetIn a t l p q)

/-- Finitely many paths of the cylinder, so finitely many scores. -/
lemma cylinder_scores (hy : Cutting Y) (hf : FiniteSearch Y) :
    {s | ∃ p, Runs (Interior.Confined a t y V Y) (pairPrice g) p s}.Finite := by
  have hw : {i : ℤ | i ∈ siteWindow y V}.Finite := by
    refine (Set.finite_Icc ⌈y-V⌉ ⌊y+V⌋).subset fun i hi => ?_
    have h := abs_le.mp (show |(i:ℝ)-y| ≤ V from hi)
    exact ⟨Int.ceil_le.mpr (by linarith [h.1]),Int.le_floor.mpr (by linarith [h.2])⟩
  have h : (⋃ i ∈ {i : ℤ | i ∈ siteWindow y V},
      {p : History | p.Across Y none (before a) (after (a+t)) ∧ p.start = i}).Finite :=
    hw.biUnion fun i _ => hf none _ _ i
  refine (h.image fun p : History => (g p.start p.finish).unbotD 0 + pay p).subset ?_
  rintro _ ⟨p,⟨hp,hc⟩,r,hr,rfl⟩
  refine ⟨p,mem_iUnion₂.mpr ⟨p.start,?_,hp,rfl⟩,?_⟩
  · have hi : p.site p.first = p.start := (Diameter.splice_start hy hp.1).symm
    exact hi ▸ hc p.first ⟨hp.1.1,le_rfl,hp.1.2.2.1⟩
  · simp only [show g p.start p.finish = ↑r from hr,WithBot.unbotD_coe]

/-- A path of the cylinder and the two best outer pieces make a path of the slab. -/
lemma cylinder_le (hy : Cutting Y) (hg : AtFaces N a t Y f j g) {m u : ℝ}
    (hm : Opt (whole N Y) (Count.price f j) ↑m) {p : History}
    (hp : Runs (Interior.Confined a t y V Y) (pairPrice g) p u) : u ≤ m := by
  obtain ⟨⟨hp,-⟩,r,hr,rfl⟩ := hp
  obtain ⟨A,Z,hA,hZ,he⟩ := hg p.start p.finish
  have h : A + Z = ↑r := he.symm.trans hr
  obtain ⟨x,z,rfl,rfl,hxz⟩ := WithBot.add_eq_coe.mp h
  obtain ⟨⟨p₁,⟨h1,e1⟩,_,⟨s₁,s₂,k1,k2,rfl⟩,hx⟩,-⟩ := opt_iff.mp hA
  obtain ⟨⟨p₂,⟨h2,e2⟩,_,⟨s₃,s₄,k3,k4,rfl⟩,hz⟩,-⟩ := opt_iff.mp hZ
  have z2 : (0:ℝ) = s₂ := WithBot.coe_injective k2
  have z3 : (0:ℝ) = s₃ := WithBot.coe_injective k3
  obtain ⟨q,c1,c2,c3,c4⟩ := join_pay hy h1 hp h2 e1 e2.symm
  have := (opt_iff.mp hm).2 q (s₁+s₄+pay q)
    ⟨c1,_,⟨s₁,s₄,c2.symm ▸ k1,c3.symm ▸ k4,rfl⟩,rfl⟩
  rw [c4] at this
  linarith

/-- The piece of a whole path in the cylinder has at most its slack. -/
lemma cylinder_piece (hy : Cutting Y) (hf : FiniteSearch Y) (h0 : 0 ≤ a) (h1 : a+t ≤ N)
    (ht : a ≤ a+t) (hg : AtFaces N a t Y f j g) (hV : w ≤ V)
    (hq : Counting.Near N Y f j b q) (hs : StaysIn a t y w q) :
    ∃ p, Kept a t y V w b (pairPrice g) Y p ∧
      (∀ c, IsLayer none c → time c ∈ Icc a (a+t) → p.On none c) ∧
      ∀ c, p.On none c → time c ∈ Icc a (a+t) ∧ q.On none c ∧ p.site c = q.site c := by
  obtain ⟨hw,_,m,⟨_,⟨s₀,t₀,k1,k2,rfl⟩,rfl⟩,hm,hd⟩ := hq
  have hm' : Opt (whole N Y) (Count.price f j) ↑m := .inr ⟨m,hm,rfl⟩
  have i1 : IsLayer none (before a) := .inl rfl
  have i2 : IsLayer none (after (a+t)) := .inr (.inl rfl)
  have hin : q.Within (before a) (after (a+t)) :=
    ⟨hw.2.1.trans_le (Selected.before_mono h0),window_start ht,
      (Selected.after_mono h1).trans_eq hw.2.2.symm⟩
  obtain ⟨hp,hps⟩ := hy.1 q none hw.1 _ _ i1 i2 hin
  obtain ⟨o1,o2,o3,o4,o5,o6⟩ := Diameter.splice_outer hy hw i1 i2 hin
  obtain ⟨-,z1,z2⟩ := Diameter.splice_restrict hy hw.1 i1 i2 hin
  have hr := pay_three hy hw.1 i1 i2 hin
  have hon (c : Layer) (hc : (q.restrict (before a) (after (a+t))).On none c) :
      time c ∈ Icc a (a+t) ∧ q.On none c ∧
        (q.restrict (before a) (after (a+t))).site c = q.site c := by
    obtain ⟨l,c1,c2⟩ := hc
    exact ⟨⟨Interior.time_mono c1,Interior.time_mono c2⟩,
      ⟨l,hin.1.trans c1,c2.trans hin.2.2⟩,hps c ⟨c1,c2⟩⟩
  have hcw : (q.restrict (before a) (after (a+t))).Confined none (siteWindow y w) := by
    intro c hc
    obtain ⟨c1,c2,c3⟩ := hon c hc
    rw [c3]
    exact hs c c2 c1
  have hP : Interior.Confined a t y V Y (q.restrict (before a) (after (a+t))) :=
    ⟨hp,fun c hc => (show |_| ≤ _ from hcw c hc).trans hV⟩
  -- the price of its ends
  obtain ⟨A,Z,hA,hZ,he⟩ := hg (q.site (before a)) (q.site (after (a+t)))
  have sA : Runs (Into Y a (q.site (before a))) (Faces (f j).1 free)
      (q.restrict q.first (before a)) (s₀+0+pay (q.restrict q.first (before a))) :=
    ⟨⟨o1,o3⟩,_,⟨s₀,0,o2.symm ▸ k1,rfl,rfl⟩,rfl⟩
  have sZ : Runs (OutOf Y N (a+t) (q.site (after (a+t)))) (Faces free (f j).2)
      (q.restrict (after (a+t)) q.last) (0+t₀+pay (q.restrict (after (a+t)) q.last)) :=
    ⟨⟨o4,o5⟩,_,⟨0,t₀,rfl,o6.symm ▸ k2,rfl⟩,rfl⟩
  have fin {S : Set ℝ} {M : WithBot ℝ} {s : ℝ} (hM : Shells.Best S M) (h : s ∈ S) :
      ∃ x : ℝ, M = ↑x ∧ s ≤ x := by
    rcases hM with ⟨e,-⟩ | ⟨x,hx,rfl⟩
    · exact absurd h (e ▸ notMem_empty s)
    · exact ⟨x,rfl,hx.2 h⟩
  obtain ⟨x,rfl,hx⟩ := fin hA ⟨_,sA⟩
  obtain ⟨z,rfl,hz⟩ := fin hZ ⟨_,sZ⟩
  have hsc : Runs (Interior.Confined a t y V Y) (pairPrice g)
      (q.restrict (before a) (after (a+t)))
      (x+z+pay (q.restrict (before a) (after (a+t)))) := by
    refine ⟨hP,x+z,?_,rfl⟩
    change g _ _ = _
    rw [z1,z2,he]
    rfl
  obtain ⟨M,⟨p',hp'⟩,hM⟩ := (cylinder_scores hy hf).exists_maximalFor id _ ⟨_,_,hsc⟩
  have hmax : Opt (Interior.Confined a t y V Y) (pairPrice g) ↑M :=
    opt_iff.mpr ⟨⟨p',hp'⟩,fun q' u hu => by
      by_contra! hh
      exact absurd (hM ⟨q',hu⟩ hh.le) (not_le.mpr hh)⟩
  have hle := cylinder_le hy hg hm' hp'
  refine ⟨_,⟨hP,⟨_,M,hsc.2,?_,?_⟩,hcw⟩,
    fun c l hc => ⟨l,window_start hc.1,window_stop hc.2⟩,hon⟩
  · exact ⟨⟨p',hp'⟩,fun _ ⟨q',hu⟩ => (opt_iff.mp hmax).2 q' _ hu⟩
  · linarith

end TetrominoDeposition.Sh.Upright.Refill.ExteriorPrice
