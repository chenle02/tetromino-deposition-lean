/-
Le Chen. A failure around the cut is seen beside the small box, and the
near-maximal paths move little in a short time. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsBesideTarget
public import TetrominoDeposition.Exchange.OptionsWindow
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Shells
open Shells.Count

/-- X08, M8: from the failure around the cut to a failure beside the box. -/
theorem besideSupply : BesideSupply := by
  intro X N a t lo hi m H h l κ p q hp hq ha _ hlo hlh hhi mp mq hκ hm hH hf
  rcases hf with ⟨x,hx,hxm,hno⟩ | ⟨c,op,oq,hc,hd⟩
  · exact .inl ⟨x,x+m,hx,hxm,by linarith,hno⟩
  · by_cases hb : c ≤ before lo ∨ after hi ≤ c
    · exact .inr ⟨c,op,oq,hc,hb,by linarith⟩
    · push Not at hb
      obtain ⟨h1,h2⟩ := hb
      have h3 : lo ≤ time c := Interior.time_mono h1.le
      have h4 : time c ≤ hi := Interior.time_mono h2.le
      have h5 : before 0 ≤ before lo := before_le (ha.trans hlo)
      have h6 : time (before lo) ∈ Icc a (a+t) := ⟨hlo,hlh.trans hhi⟩
      have on {u : History} (hu : whole N X u) (ou : u.On none c) : u.On none (before lo) :=
        ⟨.inl rfl,hu.2.1.trans_le h5,h1.le.trans ou.2.2⟩
      have h7 : time c - time (before lo) ≤ hi - lo := sub_le_sub_right h4 lo
      have h8 := mp _ _ (on hp op) op h1.le h6 hc h7
      have h9 := mq _ _ (on hq oq) oq h1.le h6 hc h7
      refine .inr ⟨before lo,on hp op,on hq oq,h6,.inl le_rfl,?_⟩
      have h10 := abs_sub_le (p.site c:ℝ) (p.site (before lo)) (q.site c)
      have h11 := abs_sub_le (p.site (before lo):ℝ) (q.site (before lo)) (q.site c)
      rw [abs_sub_comm (q.site (before lo):ℝ) (q.site c)] at h11
      linarith

/-- X08, M8: the modulus of the near-maximal paths around the cut. -/
theorem wideMotionSupply : WideMotionSupply := by
  intro X X₀ v N r W B T K Λ δ η M u h y l hs _ _ h0 huN hrN hB hN hl hj hP j p hp hv
    c d hc hd hcd tc td ht
  have near {e : Layer} (he : time e ∈ Icc (u-T*r) (u-T*r+2*(T*r))) : |time e - u| ≤ T*r :=
    abs_le.mpr ⟨by linarith [he.1],by linarith [he.2]⟩
  have h1 := ((long_controlled hs h0 huN hrN hB hN hl hj hP hp hv).2 _ _ (carry_on hc)
    (carry_on hd) (moveLayer_le.mpr hcd) (carry_near.mpr (near tc))
    (carry_near.mpr (near td))).2 (by
      change (time d + -u) - (time c + -u) ≤ δ*r
      linarith)
  rw [carry_site,carry_site] at h1
  push_cast at h1
  rwa [add_sub_add_right_eq_sub] at h1

end TetrominoDeposition.Exchange
