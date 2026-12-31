/-
Le Chen. The join J2, the part for one realization. The paths of a system around its cut
as near-maximal paths on the slab [0,N]. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsFailureTarget
public import TetrominoDeposition.Exchange.OptionsStays
import TetrominoDeposition.Shells.Count.ReadWindow
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells PriceSample

namespace System

variable {s : System} {Y : AxisZ} {J : Bool} {e c r K T : ℝ} {p q : History} {d : Layer}

/-- A path around the cut, on the slab from 0 to the horizon. -/
def onSlab (s : System) (p : History) : History :=
  toSlab s.hor.toNNReal (toPast s.cut.2 s.rest p)

lemma onSlab_site (hA : s.Admissible) (d : Layer) :
    (s.onSlab p).site (moveLayer s.cut.1 d) = p.site d + s.cut.2 := by
  have e : moveLayer s.cut.1 d = moveLayer (s.hor.toNNReal:ℝ) (moveLayer (-s.rest) d) := by
    rw [hor_coe hA]
    change toLex ((ofLex d).1 + s.cut.1,(ofLex d).2) =
      toLex ((ofLex d).1 + -(s.hor - s.cut.1) + s.hor,(ofLex d).2)
    congr 2
    ring
  rw [e,onSlab,toSlab_site,toPast_site]

lemma onSlab_contender (hA : s.Admissible) (hY : Shifted s.counts s.bits s.hor.toNNReal Y)
    (hr : s.Runs none J p c) (hs : s.best J - e ≤ c + p.reward) :
    Contender (Count.whole s.hor Y) (Count.price (rewards s.list) J) e (s.onSlab p) := by
  obtain ⟨hp,k,hk,rfl⟩ := runs_offer.mp hr
  have h1 := toPast_across hA hp le_rfl le_rfl
  have e1 : moveLayer (-s.rest) (before (-s.cut.1)) = before (-(s.hor.toNNReal:ℝ)) := by
    rw [moveLayer_before,hor_coe hA,rest]; congr 1; ring
  have e2 : moveLayer (-s.rest) (before s.rest) = before (0:ℝ) := by
    rw [moveLayer_before]; simp
  rw [e1,e2] at h1
  have h2 := (contender_count (β := e) hA.good hY h1 (l := s.offers J) (k := k)
    (by rw [toPast_start]; exact hk) (by rw [offers_best,toPast_reward]; linarith)).2
  rw [hor_coe hA] at h2
  cases J <;> exact h2

lemma onSlab_on (h : Count.whole s.hor Y (s.onSlab p))
    (hp : p.Across s.axis none (before (-s.cut.1)) (before s.rest)) (hd : p.On none d) :
    (s.onSlab p).On none (moveLayer s.cut.1 d) := by
  refine (Count.whole_on h).mpr ⟨moveLayer_isLayer hd.1,?_⟩
  have h1 : -s.cut.1 ≤ time d := Interior.time_mono (hp.2.1.symm.trans_le hd.2.1)
  have h2 : time d ≤ s.rest := Interior.time_mono (hd.2.2.trans_eq hp.2.2)
  change time d + s.cut.1 ∈ Icc 0 s.hor
  unfold rest at h2
  constructor <;> linarith

/-- Inside the range of times the path reads every layer. -/
lemma on_of_near (hp : p.Across s.axis none (before (-s.cut.1)) (before s.rest))
    (h1 : T < s.cut.1) (h2 : T < s.rest) (hd : IsLayer none d) (ht : |time d| ≤ T) :
    p.On none d := by
  obtain ⟨h3,h4⟩ := abs_le.mp ht
  refine ⟨hd,hp.2.1.trans_le (Prod.Lex.le_iff.mpr (.inl ?_)),
    (Prod.Lex.le_iff.mpr (.inl ?_)).trans_eq hp.2.2.symm⟩
  · change -s.cut.1 < time d
    linarith
  · change time d < s.rest
    linarith

/-- The layer of the slab seen from the cut. -/
lemma seen (hp : p.Across s.axis none (before (-s.cut.1)) (before s.rest))
    (h1 : T < s.cut.1) (h2 : T < s.rest) {d : Layer} (hd : IsLayer none d)
    (ht : |time d - s.cut.1| ≤ T) :
    ∃ a, moveLayer s.cut.1 a = d ∧ time a = time d - s.cut.1 ∧ p.On none a := by
  have e : time (moveLayer (-s.cut.1) d) = time d - s.cut.1 := (sub_eq_add_neg _ _).symm
  exact ⟨_,moveLayer_neg',e,on_of_near hp h1 h2 (moveLayer_isLayer hd) (by rwa [e])⟩

lemma onSlab_stays (hA : s.Admissible) (h1 : 8*r < s.cut.1) (h2 : 8*r < s.rest)
    (hp : s.Tame J e (8*r) K p) : StaysIn (s.cut.1-8*r) (16*r) s.cut.2 K (s.onSlab p) := by
  obtain ⟨c,hr,-,hs⟩ := hp
  intro d hd ht
  have ht : |time d - s.cut.1| ≤ 8*r := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨a,rfl,ha,ho⟩ := seen hr.1 h1 h2 hd.1 ht
  rw [onSlab_site hA]
  change |((p.site a + s.cut.2 : ℤ):ℝ) - s.cut.2| ≤ K
  push_cast
  rw [add_sub_cancel_right]
  exact hs a ho (by rwa [ha])

end System

open _root_.TetrominoDeposition.Exchange.System in
/-- X08, J2, one realization. -/
theorem failureSupply : FailureSupply := by
  intro s Y r W b D₀ ξ ξ' w₀ hA hY hr h1 h2 hf
  unfold MeetsMany at hf
  push Not at hf
  obtain ⟨J,p,q,hf⟩ := hf
  have con {e : ℝ} {p : History} (hp : s.Tame J e (8*r) (D₀*W) p) :
      Contender (Count.whole s.hor Y) (Count.price (rewards s.list) J) e (s.onSlab p) := by
    obtain ⟨c,hR,hs,-⟩ := hp
    exact onSlab_contender hA hY hR hs
  by_cases hm : s.Tame J (ξ*b) (8*r) (D₀*W) p → s.Tame J (ξ*b) (8*r) (D₀*W) q →
      Interior.MeetIn (-(4*r)) (8*r) (r/16) p q
  · obtain ⟨hp,hq,a,op,oq,ha,hd⟩ := hf hm
    refine ⟨J,s.onSlab p,s.onSlab q,ξ'*b,con hp,con hq,onSlab_stays hA h1 h2 hp,
      onSlab_stays hA h1 h2 hq,.inr ⟨rfl,moveLayer s.cut.1 a,?_,?_,?_,?_⟩⟩
    · obtain ⟨_,⟨_,_,_,⟨hw,_⟩,_⟩,_⟩ := con hp
      obtain ⟨c,hR,-⟩ := hp
      exact onSlab_on hw hR.1 op
    · obtain ⟨_,⟨_,_,_,⟨hw,_⟩,_⟩,_⟩ := con hq
      obtain ⟨c,hR,-⟩ := hq
      exact onSlab_on hw hR.1 oq
    · change time a + s.cut.1 = s.cut.1
      rw [ha,zero_add]
    · rw [onSlab_site hA,onSlab_site hA]
      push_cast
      rwa [add_sub_add_right_eq_sub]
  · push Not at hm
    obtain ⟨hp,hq,hm⟩ := hm
    unfold Interior.MeetIn at hm
    push Not at hm
    obtain ⟨x,z,hx,hz,hxz,hno⟩ := hm
    refine ⟨J,s.onSlab p,s.onSlab q,ξ*b,con hp,con hq,onSlab_stays hA h1 h2 hp,
      onSlab_stays hA h1 h2 hq,.inl ⟨rfl,x+s.cut.1,by linarith,by linarith,?_⟩⟩
    rintro c hc ⟨op,-,he⟩
    have ht : |time c - s.cut.1| ≤ 8*r :=
      abs_le.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩
    obtain ⟨c₁,hR₁,-⟩ := hp
    obtain ⟨c₂,hR₂,-⟩ := hq
    obtain ⟨a,rfl,ha,o1⟩ := seen hR₁.1 h1 h2 op.1 ht
    have o2 := on_of_near hR₂.1 h1 h2 o1.1 (by rwa [ha])
    rw [onSlab_site hA,onSlab_site hA] at he
    refine hno a ?_ ⟨o1,o2,add_right_cancel he⟩
    rw [ha]
    constructor <;> linarith [hc.1,hc.2]

end TetrominoDeposition.Exchange
