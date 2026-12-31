module

public import TetrominoDeposition.Cell.FixedMeetLower.Route

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell.MeetBound

open Graphical

open Endgame

variable {n : Counts} {b : Bits} {t : Time} {x x' y z q q' : ℤ} {p : Point}

lemma split_end (h : Splits n b y (Ioc 0 t) x q p) :
    ∃ e l a d, Route n (marks b) 0 p.1.1 (Ioc 0 p.2) e x a ∧
      Route n (marks b) p.2 y (Ioc p.2 t) l p.1.1 d ∧ q = a+d := by
  have he : Ioc 0 t ∩ Ioi p.2 = Ioc p.2 t := by
    ext r
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨bot_le.trans_lt h.1,h.2⟩,h.1⟩⟩
  unfold Splits at h
  rwa [he] at h

/-- At a shared post-launch site both crossed routes are winners. -/
lemma cross (hn : good n) (ht : p.2 ≤ t)
    (h : Splits n b y (Ioc 0 t) x q p) (h' : Splits n b z (Ioc 0 t) x' q' p)
    (eq : (q : ℝ) = height n b t y 0) (eq' : (q' : ℝ) = height n b t z 0)
    {r : ℝ} (no : ¬ missed .start z r n b t 0) : distance x z ≤ r := by
  obtain ⟨e,l,a,d,he,hl,rfl⟩ := split_end h
  obtain ⟨e',l',a',d',he',hl',rfl⟩ := split_end h'
  have h₁ := le_flat hn (join_route bot_le ht hl he')
  have h₂ := join_route bot_le ht hl' he
  have h₃ := le_flat hn h₂
  push_cast at h₁ h₃ eq eq'
  by_contra hbad
  apply no
  refine ⟨(l' ++ e,x,a+d'),h₂,?_,hbad⟩
  simp only [Endgame.offer, Pi.zero_apply, zero_add, Int.cast_add]
  linarith

def GoodRecord (n : Counts) (b : Bits) (t : Time) (y : ℤ) (z : ℝ) (S : Set Point) :=
  ∃ x q, Records n b (Ioc 0 t) y x q S ∧ z < (q:ℝ) ∧ (q:ℝ) = height n b t y 0

lemma witness (hn : good n) {a : ℝ} (hi : a < height n b t y 0)
    {r : ℝ} (no : ¬missed .start y r n b t 0) :
    ∃ S x q, Records n b (Ioc 0 t) y x q S ∧ a < (q:ℝ) ∧
      (q:ℝ) = height n b t y 0 ∧ distance x y ≤ r := by
  obtain ⟨⟨l,x,q⟩,hp,he⟩ := (profile_max (b:=marks b) (s:=0) (t:=t) (y:=y) hn 0).1
  obtain ⟨S,hS⟩ := record (show Route n (marks b) 0 y (Ioc 0 t) l x q from hp)
    (fun _ h => h.1) (fun _ h _ hv => ⟨hv.1,hv.2.trans h.2⟩)
  have eq : (q:ℝ) = height n b t y 0 := by
    simpa only [Cell.offer,Pi.zero_apply,zero_add,height] using he
  refine ⟨S,x,q,hS,hi.trans_eq eq.symm,eq,?_⟩
  exact of_not_not (fun h => no ⟨(l,x,q),hp,he,h⟩)

lemma pair (hn : good n) (m : ℕ) {a : ℝ}
    (hi : a < height n b t 0 0) (hj : a < height n b t m 0)
    (no : ¬missed .start 0 (((m:ℝ)-1)/2) n b t 0)
    (no' : ¬missed .start m (((m:ℝ)-1)/2) n b t 0) :
    ∃ S U, GoodRecord n b t 0 a S ∧ GoodRecord n b t m a U ∧ Disjoint S U := by
  obtain ⟨S,x,q,hS,hq,eq,hx⟩ := witness hn hi no
  obtain ⟨U,x',q',hU,hq',eq',_⟩ := witness hn hj no'
  refine ⟨S,U,⟨x,q,hS,hq,eq⟩,⟨x',q',hU,hq',eq'⟩,Set.disjoint_left.mpr ?_⟩
  intro p hp hu
  have H := hS.2.1 p hp
  have hh := cross hn H.1.2 H.2.2 (hU.2.1 p hu).2.2 eq eq' no'
  simp only [distance,Int.cast_zero,Int.cast_natCast,abs_le] at hx hh
  linarith

end TetrominoDeposition.Cell.MeetBound
