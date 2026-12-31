/-
Le Chen. P:sh-chord A2, Chapter 20. General marks. Adapted from Cell/LinkReach,
CenteredScores/Tail and TerminalTests.
-/
module

public import TetrominoDeposition.Sh.ReachPath
public import TetrominoDeposition.Sh.Run.Fresh

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Run

open Graphical Cell Cell.Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C K L : ℝ}

lemma from_price {m : Marks} (hn : good n) (hd : exactDepth n)
    (h₁ : (l:ℝ)*v p-e ≤ laterValue n m 0 l y p)
    (h₀ : laterValue n m 0 l y 0 ≤ (l:ℝ)*v 0+e)
    (hp : a*|p| - L ≤ v p) (hV : v 0 + L ≤ g*(|p|-1)) (he : 2*e ≤ g*l) :
    ∃ z, Reach.reached n m 0 l z y ∧ (a-g)*l*|p| ≤ p*((z:ℝ)-y) := by
  obtain ⟨k,hk,hi,hj⟩ := chosen_weight hn hd m 0 l y p
  rw [zero_add] at hk
  obtain ⟨cs,hr⟩ := hk
  refine ⟨_,Reach.of_route hr,?_⟩
  have ht : 0 ≤ (l:ℝ) := l.2
  have h₂ := (hj 0).trans h₀
  rw [zero_mul,add_zero] at h₂
  have h₃ := h₁.trans_eq hi.symm
  linarith only [h₂,h₃,he,mul_le_mul_of_nonneg_left hp ht,
    mul_le_mul_of_nonneg_left hV ht]

lemma from_prices {m : Marks} (hn : good n) (hd : exactDepth n)
    (hV : 0 < V) (hr : v 0 + L ≤ g*(V-1)) (hf : ∀ p, a*|p| - L ≤ v p)
    (he : 2*e ≤ g*l) (hx : |(x:ℝ)-y| ≤ (a-g)*l)
    (ht : ∀ p ∈ ({0,V,-V} : Finset ℝ),
      |laterValue n m 0 l y p - (l:ℝ)*v p| ≤ e) :
    Reach.reached n m 0 l x y := by
  have h₀ := sub_le_iff_le_add'.mp (abs_le.mp (ht 0 (by simp))).2
  have aux (p : ℝ) (hp : |p| = V) (hi : p ∈ ({0,V,-V} : Finset ℝ)) :=
    from_price (p:=p) (v:=v) hn hd
      (by linarith only [(abs_le.mp (ht p hi)).1]) h₀ (hf p) (by rwa [hp]) he
  obtain ⟨i,hi,hi'⟩ := aux (-V) (by simp [abs_of_pos hV]) (by simp)
  obtain ⟨j,hj,hj'⟩ := aux V (abs_of_pos hV) (by simp)
  rw [abs_neg,abs_of_pos hV] at hi'
  rw [abs_of_pos hV] at hj'
  have hix : i ≤ x := by
    have h : (i:ℝ) ≤ x := le_of_mul_le_mul_left
      (by linarith only [hi',mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hV.le]) hV
    exact_mod_cast h
  have hxj : x ≤ j := by
    have h : (x:ℝ) ≤ j := le_of_mul_le_mul_left
      (by linarith only [hj',mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hV.le]) hV
    exact_mod_cast h
  have hx' := (Reach.interval (x:=x) hn zero_le).mpr
    ⟨((Reach.interval hn zero_le).mp hi).1.trans hix,hxj.trans ((Reach.interval hn zero_le).mp hj).2⟩
  exact hx'

lemma depth_bound (h : Clocks P N) (y : ℤ) (s : Time) (z : ℝ) :
    P.real {ω | 24 * Real.exp 1 * (s : ℝ) + z ≤
      (scoreDepth (N ω) y (initialWindow s) .output : ℝ)} ≤ Real.exp (-z) := by
  have he := (full_depth h y (initialWindow s) .output).2.2.2.2 1
  simp only [initialWindow, NNReal.coe_zero, sub_zero, one_mul] at he
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) he.1
    (Real.exp (24 * Real.exp 1 * (s : ℝ) + z))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (24 * Real.exp 1 * (s : ℝ) + z))
  refine le_trans ?_ ((hm.trans he.2).trans_eq ?_)
  · refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le
    intro ω hw
    exact Real.exp_le_exp.mpr hw
  · rw [← Real.exp_add]
    congr 1
    ring

/-- Three price tests and one depth test pay for possibly negative rewards. -/
lemma terminal [IsProbabilityMeasure μ] (hc : Inputs μ P N M)
    (hflo : ∀ w, a*|w| - L ≤ velocity P N M w)
    (hf : Tests P N M V e B D) (hd : 0 ≤ D)
    (hV : 0 < V) (hr : velocity P N M 0 + L ≤ g*(V-1))
    (hl : 1 ≤ (l:ℝ)) (hb : (l:ℝ) ≤ B) (he : 2*e ≤ g*l)
    (hx : |(x:ℝ)-y| ≤ (a-g)*l) {R : ℝ} (hlR : (l:ℝ) ≤ R)
    (hR : Real.exp (-R) ≤ D) (hc' : c ≤ -(400*R)) :
    P.real (markMissed N M l x y c) ≤ 4*D := by
  let v := velocity P N M
  let U : Finset ℝ := {0,V,-V}
  have hh : ∀ w ∈ U, |w| ≤ V+1 := by
    intro w hw
    simp [U] at hw
    rcases hw with rfl|rfl|rfl <;> simp [abs_of_pos hV]; linarith
  have hu : U.card ≤ 3 := by
    exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))

  have ht : P.real (badTests N M v 0 l y e U) ≤ 3*D :=
    (test_bound hc hf hl hb 0 y hh).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hd)
  have hdepth := (depth_bound hc.1 y l R).trans hR
  refine le_trans (real_event_le ?_) ((measureReal_union_le _ _).trans
    ((add_le_add ht hdepth).trans (by linarith)))
  filter_upwards [search_event hc.1] with ω hn hm
  by_cases h : ω ∈ badTests N M v 0 l y e U
  · exact .inl h
  right
  have hx' := from_prices (m:=M ω) hn.1 hn.2 hV hr hflo he hx (fun _ hw => passed h hw)
  obtain ⟨cs,k,hk⟩ := Reach.iff_route.mp hx'
  obtain ⟨_,hw,hsearch⟩ := route_bounds _ _ _ _ _ _ _ _ hk
  have hlen : cs.length ≤ scoreDepth (N ω) y (initialWindow l) .output :=
    (hn.2 .output outputs inputs 0 l zero_le y cs.length).mp (hsearch .output).1
  have hw' : |(k:ℝ)| ≤ 4 * (scoreDepth (N ω) y (initialWindow l) .output : ℝ) := by
    exact_mod_cast (show |k| ≤ 4 * (scoreDepth (N ω) y (initialWindow l) .output : ℤ) by omega)
  change 24 * Real.exp 1 * (l:ℝ) + R ≤ (scoreDepth (N ω) y (initialWindow l) .output : ℝ)
  by_contra! hbig
  refine hm ⟨k,⟨cs,hk⟩,?_⟩
  linarith only [hc', (abs_le.mp hw').1, hbig, hlR, hl,
    mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (show 0 ≤ (l:ℝ) from l.2)]

end TetrominoDeposition.Sh.Link.Run
