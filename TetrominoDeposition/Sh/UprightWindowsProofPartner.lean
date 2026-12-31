/-
Le Chen. T:sh-order, I12e. Transport through the two windows. Adapted from
Exchange.WindowsTransfer. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofMatch

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Exchange.Windows (transfer layer_before layer_some restrict_twice)

variable {s s' : System} {V : Pair} {A : Bool → ℝ} {L H c : ℝ}
  {J : Bool} {o : ZeroOption} {p : History}

/-- Splice two attaining outer paths onto the original middle piece.
The same operation and displacement remain available on that piece. -/
theorem Match.partner (h : Match s s' V L A H) (ho : o ∈ sixOptions)
    (hp : s.Runs o J p c) (hs : best s J - 5*L ≤ c + pay p) :
    ∃ p' c', s'.Runs o J p' c' ∧ c + pay p + A J + H ≤ c' + pay p' ∧
      p'.restrict V.a V.b = p.restrict V.a V.b := by
  obtain ⟨ha,hb,la,ta,tb,lb⟩ := h.fits
  obtain ⟨_,_,la',_,_,lb'⟩ := h.fits'
  obtain ⟨hv1,hv2,hv3⟩ := h.catches o ho J p c hp hs
  obtain ⟨⟨hv,hf,hl⟩,hoff⟩ := hp
  have hoff : offer s J p.start c := by cases J <;> exact hoff
  obtain ⟨cA,cB,_⟩ := CuttingPlanarity.cutting s.axis
  obtain ⟨cA',_,cC'⟩ := CuttingPlanarity.cutting s'.axis
  set m := V.a
  set n := V.b
  have l1 : p.first ≤ m := by rw [hf]; exact la
  have l2 : m ≤ n := earlier (ta.trans tb)
  have l3 : n ≤ p.last := by rw [hl]; exact lb
  have on1 : p.On o m := ⟨layer_some _ ha,l1,l2.trans l3⟩
  have on2 : p.On o n := ⟨layer_some _ hb,l1.trans l2,l3⟩
  obtain ⟨a1,s1⟩ := cA p o hv _ _ hv.1 on1.1 ⟨le_rfl,l1,l2.trans l3⟩
  obtain ⟨a2,s2⟩ := cA p o hv _ _ on1.1 on2.1 ⟨l1,l2,l3⟩
  obtain ⟨a3,_⟩ := cA p o hv _ _ on2.1 hv.2.1 ⟨l1.trans l2,l3,le_rfl⟩
  have r1 : pay p = pay (p.restrict p.first m) + pay (p.restrict m p.last) :=
    (congrArg pay (cB p o hv m on1)).symm.trans (pay_join _ _)
  have r2 : pay (p.restrict m p.last) = pay (p.restrict m n) + pay (p.restrict n p.last) := by
    have hj : (p.restrict m n).join (p.restrict n p.last) = p.restrict m p.last := by
      obtain ⟨b1,_⟩ := cA p o hv _ _ on1.1 hv.2.1 ⟨l1,l2.trans l3,le_rfl⟩
      have := cB _ o b1.1 n ⟨on2.1,l2,l3⟩
      have e1 : (p.restrict m p.last).restrict m n = p.restrict m n :=
        restrict_twice hv on1.1 hv.2.1 l1 le_rfl l2 l3 le_rfl
      have e2 : (p.restrict m p.last).restrict n p.last = p.restrict n p.last :=
        restrict_twice hv on1.1 hv.2.1 l1 l2 l3 le_rfl le_rfl
      change ((p.restrict m p.last).restrict m n).join ((p.restrict m p.last).restrict n p.last) = _ at this
      rwa [e1,e2] at this
    exact (congrArg pay hj).symm.trans (pay_join _ _)
  have hx : c + pay (p.restrict p.first m) ∈ arrivals s m J (p.site m) := by
    refine ⟨_,c,(entry_iff (o := o) ha ta).mp (hf ▸ a1),?_,s1 _ ⟨l1,le_rfl⟩,rfl⟩
    change offer s J (p.site p.first) c
    rwa [CuttingPlanarity.site_initial hv]
  have hy : pay (p.restrict n p.last) ∈ continuations s n (p.site n) :=
    ⟨_,(exit_iff (o := o) hb tb).mp (hl ▸ a3),rfl,rfl⟩
  obtain ⟨_,⟨q1,c',w1,ho',w3,rfl⟩,k1⟩ := (h.entry J _ hv1).partner hx
  obtain ⟨_,⟨q3,x1,x2,rfl⟩,k3⟩ := (h.exit _ hv2).partner hy
  have g2 : (p.restrict m n).Valid s'.axis o := by
    refine transfer a2.1 a2.1.1 a2.1.2.1 fun a b z ha hb => ?_
    refine or_congr ?_ Iff.rfl
    refine exists_congr fun t => exists_congr fun e => ?_
    have hregion (ht : m ≤ before t) (ht' : after t ≤ n) :
        (t,(p.restrict m n).site (before t)) ∈ V.region := by
      have hle : before t ≤ after t := Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl,Fin.zero_le _⟩)
      have hn := hle.trans ht'
      rw [s2 _ ⟨ht,hn⟩]
      exact hv3 _ (layer_before _ _) ht hn
    constructor
    · rintro ⟨h1,rfl,rfl,h4⟩
      exact ⟨(h.clocks t _ e ha hb (hregion ha hb)).mp h1,rfl,rfl,h4⟩
    · rintro ⟨h1,rfl,rfl,h4⟩
      exact ⟨(h.clocks t _ e ha hb (hregion ha hb)).mpr h1,rfl,rfl,h4⟩
  replace w1 := (entry_iff (o := o) ha ta).mpr w1
  replace x1 := (exit_iff (o := o) hb tb).mpr x1
  obtain ⟨j1,_,_,j4⟩ := cC' q1 (p.restrict m n) o w1.1 g2 w1.2.2 w3
  obtain ⟨z1,_,z3,_⟩ := cC' (q1.join (p.restrict m n)) q3 o j1.1 x1.1 x1.2.1.symm
    (by
      have y1 := (cA' _ o j1.1 m n on1.1 on2.1
        ⟨by rw [j1.2.1,w1.2.1]; exact la',l2,le_rfl⟩).2 n ⟨l2,le_rfl⟩
      have y2 : (q1.join (p.restrict m n)).restrict m n = p.restrict m n := j4
      rw [y2,s2 n ⟨l2,le_rfl⟩] at y1
      exact y1.symm.trans x2.symm)
  refine ⟨_,c',⟨⟨z1.1,?_,?_⟩,?_⟩,?_,?_⟩
  · exact z1.2.1.trans (j1.2.1.trans w1.2.1)
  · exact z1.2.2.trans x1.2.2
  · cases J <;> exact ho'
  · rw [pay_join,pay_join,r1,r2]
    linarith only [k1,k3]
  · have e1 : ((q1.join (p.restrict m n)).join q3).restrict m n =
        (((q1.join (p.restrict m n)).join q3).restrict (q1.join (p.restrict m n)).first n).restrict m n := by
      refine (restrict_twice z1.1 ?_ on2.1 ?_ ?_ l2 le_rfl ?_).symm
      · exact j1.1.1
      · exact le_of_eq z1.2.1
      · rw [j1.2.1,w1.2.1]; exact la'
      · rw [z1.2.2,x1.2.2]; exact lb'
    have e2 : ((q1.join (p.restrict m n)).join q3).restrict (q1.join (p.restrict m n)).first n =
        q1.join (p.restrict m n) := z3
    rw [e1,e2]
    exact j4

end TetrominoDeposition.Sh.Upright.Windows
