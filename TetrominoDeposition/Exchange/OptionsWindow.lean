/-
Le Chen. Near-maximal paths of the two classes stay in the window of the count,
by the estimate of S1 for long paths, seen from the centre. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsWindowTarget
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Count
open Shells.Variables (LongPaths Competes Visit nearSite nearTime ordinary)

variable {X Y : AxisZ} {s : ℝ} {y : ℤ} {a c : Layer} {p : History}

/-- A moved path has the same score for the moved list. -/
lemma carry_scores (h : SeenFrom s y X Y) {m : ℕ} {site : Fin m → ℤ} {offer : Fin m → ℝ}
    {v : ℝ} (hp : Scores (fun q => q.Across X none a c) (Free site offer) p v) :
    Scores (fun q => q.Across Y none (moveLayer s a) (moveLayer s c))
      (Free (fun k => site k + y) offer) (carry s y p) v := by
  obtain ⟨hp,_,⟨u,w,⟨k,hk,hu⟩,hw,rfl⟩,rfl⟩ := hp
  refine ⟨carry_across h hp,u+w,⟨u,w,⟨k,?_,hu⟩,hw,rfl⟩,by rw [carry_reward]⟩
  change site k + y = p.start - -y
  rw [hk,sub_neg_eq_add]

lemma carry_on {d : Layer} (h : p.On none d) :
    (carry s y p).On none (moveLayer s d) :=
  ⟨moveLayer_isLayer h.1,moveLayer_le.mpr h.2.1,moveLayer_le.mpr h.2.2⟩

/-- A contender for the best offers competes with all paths, seen from the centre. -/
lemma carry_competes {X₀ : AxisZ} {N u h B : ℝ} {l : Ordered.Offers} (hs : SeenFrom u y X₀ X)
    (hB : h ≤ B) (hp : Contender (whole N X) (Best l) h p) :
    Competes X₀ none (Free (fun k => l.site k + -y) l.offer) B (carry (-u) (-y) p) := by
  obtain ⟨_,⟨m,v,hm,hv,rfl⟩,hd⟩ := hp
  obtain ⟨⟨q,hq⟩,hmax⟩ := Diameter.maximum_iff.mp hm
  have e1 : (carry (-u) (-y) p).first = moveLayer (-u) (before 0) :=
    congrArg (moveLayer (-u)) hv.1.2.1
  have e2 : (carry (-u) (-y) p).last = moveLayer (-u) (after N) :=
    congrArg (moveLayer (-u)) hv.1.2.2
  have o1 : ordinary (moveLayer (-u) (before 0)) = moveLayer (-u) (before 0) :=
    ite_eq_right fun k => by
      have k : (0 : Fin 3) = 1 := congrArg (fun d : Layer => (ofLex d).2) k
      exact absurd k (by decide)
  have o2 : ordinary (moveLayer (-u) (after N)) = moveLayer (-u) (after N) :=
    ite_eq_right fun k => by
      have k : (2 : Fin 3) = 1 := congrArg (fun d : Layer => (ofLex d).2) k
      exact absurd k (by decide)
  refine ⟨m,v,?_,?_,by linarith⟩
  · rw [e1,e2,o1,o2]
    refine Diameter.maximum_iff.mpr ⟨⟨_,carry_scores hs.back (best_scores hq)⟩,fun w x hw => ?_⟩
    have hw := carry_scores hs hw
    simp only [moveLayer_neg',neg_add_cancel_right] at hw
    obtain ⟨x',hx,hx'⟩ := scores_best (P := whole N X) hw
    exact hx.trans (hmax _ _ hx')
  · rw [e1,e2]
    exact carry_scores hs.back (best_scores hv)

lemma carry_near {u T : ℝ} {d : Layer} :
    nearTime T (moveLayer (-u) d) ↔ |time d - u| ≤ T := by
  rw [sub_eq_add_neg]; exact Iff.rfl

lemma carry_near_site {u R : ℝ} {d : Layer} :
    nearSite R ((carry (-u) (-y) p).site (moveLayer (-u) d)) ↔ |(p.site d:ℝ)-y| ≤ R := by
  rw [carry_site]
  change |((p.site d + -y : ℤ):ℝ)| ≤ R ↔ _
  rw [Int.cast_add,Int.cast_neg,sub_eq_add_neg]

/-- The estimate for long paths, for a contender of the slab seen from (u,y). -/
theorem long_controlled {X₀ : AxisZ} {v N r W B T K Λ δ η M u h : ℝ} {l : Ordered.Offers}
    (hs : SeenFrom u y X₀ X) (h0 : 0 ≤ u) (huN : u ≤ N) (hrN : r ≤ N) (hB : h ≤ B) (hN : N ≤ M)
    (hl : ∀ k, |(l.site k:ℝ)-y| ≤ M) (hj : |(l.j:ℝ)-y| ≤ M)
    (hP : LongPaths X₀ none v r W B T K Λ δ η M) {j : Bool}
    (hp : Contender (whole N X) (price (rewards l) j) h p)
    (hv : ∃ d, p.On none d ∧ |time d - u| ≤ T*r ∧ |(p.site d:ℝ)-y| ≤ K*W) :
    Variables.Controlled (carry (-u) (-y) p) none v (T*r) (Λ*W) (Λ*B) (δ*r) (η*W) := by
  obtain ⟨_,⟨_,_,_,⟨hw,_⟩,_⟩,_⟩ := id hp
  let l' := if j then l else single l
  have hl' (k) : nearSite M (l'.site k + -y) := by
    change |((l'.site k + -y : ℤ):ℝ)| ≤ M
    push_cast
    unfold l' at k ⊢
    cases j
    · exact hj
    · exact hl k
  have hdur : (carry (-u) (-y) p).duration = N := by
    rw [carry_duration,History.duration,hw.2.1,hw.2.2]
    exact sub_zero N
  exact hP l'.size (fun k => l'.site k + -y) l'.offer hl' (carry (-u) (-y) p)
    (by rwa [hdur]) (by rwa [hdur])
    (by change time p.first + -u ≤ 0; rw [hw.2.1]; change (0:ℝ) + -u ≤ 0; linarith)
    (by change 0 ≤ time p.last + -u; rw [hw.2.2]; change 0 ≤ N + -u; linarith)
    (carry_competes hs hB hp) (by
      obtain ⟨d,hd,hd1,hd2⟩ := hv
      exact ⟨_,carry_on hd,carry_near.mpr hd1,carry_near_site.mpr hd2⟩)

/-- The window seen from (u,y), through the whole time range of the estimate. -/
theorem long_window {X₀ : AxisZ} {v N r W B T K Λ δ η M u h : ℝ} {l : Ordered.Offers}
    (hs : SeenFrom u y X₀ X) (h0 : 0 ≤ u) (huN : u ≤ N) (hrN : r ≤ N) (hB : h ≤ B) (hN : N ≤ M)
    (hl : ∀ k, |(l.site k:ℝ)-y| ≤ M) (hj : |(l.j:ℝ)-y| ≤ M)
    (hP : LongPaths X₀ none v r W B T K Λ δ η M) {j : Bool}
    (hp : Contender (whole N X) (price (rewards l) j) h p)
    (hv : ∃ d, p.On none d ∧ |time d - u| ≤ T*r ∧ |(p.site d:ℝ)-y| ≤ K*W)
    (hc : p.On none c) (ht : |time c - u| ≤ T*r) : |(p.site c:ℝ)-y| ≤ Λ*W :=
  carry_near_site.mp ((long_controlled hs h0 huN hrN hB hN hl hj hP hp hv).1 _
    (carry_on hc) (carry_near.mpr ht))

/-- X08, M6: the window of the old paths. -/
theorem oldWindowSupply : OldWindowSupply := by
  intro X X₀ v N r W B T K Λ δ η M u h y l hs hR hT hB hN hl hj hP j p hp hv c hc ht
  have hr := hR.pos
  have hlow : 0 ≤ u-8*r := hR.low
  have hhigh : u+8*r ≤ N := hR.high
  have h8 : 8*r ≤ T*r := mul_le_mul_of_nonneg_right hT hr.le
  exact long_window hs (by linarith) (by linarith) (by linarith) hB hN hl hj hP hp hv hc
    (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)

end TetrominoDeposition.Exchange
