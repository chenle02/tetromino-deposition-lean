/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchEnds.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Reconstruct
public import TetrominoDeposition.Sh.UprightMatch.Crude

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables Shells.PassageAgreement Exchange.System

variable {Y : AxisZ} {o : ZeroOption} {s : System} {i J : Bool} {p q π : History}
  {g c c' v : ℝ}

/-- A site near the end of a line that starts at the site y is near y. -/
lemma near_line {x y : ℤ} {W l f : ℝ} (hW : 0 < W) (h : |(x:ℝ)/W - l| ≤ f) (hl : l = y/W) :
    |(y:ℝ) - x| ≤ f*W := by
  rw [hl,← sub_div,abs_div,abs_of_pos hW,div_le_iff₀ hW] at h
  rwa [abs_sub_comm]

/-- The prefix of p up to the time t near -2, where it is near the witness q of the class i
at -2. It sees the original clocks. If every completion of it along q from -3/2 on has
slack at least x B, it costs at least the normalized cost P of q plus x. -/
theorem prefix_bound (hY : Cutting Y) (hc : Cutting s.axis)
    (hp : p.Across Y o (before (-s.cut.1)) (before s.rest))
    {t : ℝ} (ht : p.On o (before t)) (hs : SeesSame Y s.axis p p.first (before t))
    (hq : s.Runs none i q c') {ρ W B K L δ η x κ P Q ζ : ℝ} (hρ : 0 < ρ) (hW : 0 ≤ W)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1/4) (hC : Swaps.Connections s.axis none v ρ W B 8 K (1/16) L δ η)
    (q1 : q.On none (before (-(2*ρ)))) (q2 : q.On none (before (-(3/2*ρ))))
    (h1 : |(q.site (before (-(2*ρ))):ℝ)| ≤ K*W) (h2 : |(q.site (before (-(3/2*ρ))):ℝ)| ≤ K*W)
    (h3 : |(p.site (before t):ℝ)| ≤ K*W) (tt : |-(2*ρ) - t| ≤ δ*ρ)
    (hn : |(q.site (before (-(2*ρ))):ℝ) - p.site (before t)| ≤ δ*W)
    (hx : ∀ r, Endpoints s.axis none (before t) (before (-(3/2*ρ))) (p.site (before t))
        (q.site (before (-(3/2*ρ)))) r →
      g + ((pay (p.restrict p.first (before t))) + (pay r) +
        (pay (q.restrict (before (-(3/2*ρ))) q.last))) ≤ (Windows.best s J) - x*B)
    (hQ : (cost v (q.restrict (before (-(2*ρ))) q.last)) ≤ κ + Q*B) (hPQ : (P+Q)*B ≤ ζ*B) :
    classCost s v J - κ + (P + x - (η+ζ))*B ≤ (cost v (p.restrict p.first (before t))) - g := by
  have hd := mul_le_mul_of_nonneg_right hδ1 hρ.le
  rw [abs_le] at tt
  have hu := portion_any hY hp.1 (on_first hp.1) ht ht.2.1 hs
  have hu' := outer_ordinary hu.1 (.inl (Interior.cyl_before (show t ≤ 0 by linarith [tt.1])))
  have near {x : ℝ} (g1 : -(8*ρ) ≤ x) (g2 : x ≤ 8*ρ) : nearTime (8*ρ) (before x) :=
    abs_le.mpr ⟨g1,g2⟩
  refine prefix_low (a₀ := before (-(2*ρ))) (b := before (-(3/2*ρ))) hc
    ⟨⟨hu'.1,hu'.2.1.trans hp.2.1,hu'.2.2⟩,hu.2⟩ hq q1 q2 (Interior.cyl_before (by linarith)) hx hC
    ⟨before_layer _ _,before_layer _ _,near (by linarith) (by linarith),
      near (by linarith) (by linarith),?_,h1,h2⟩
    ⟨before_layer _ _,before_layer _ _,near (by linarith [tt.2]) (by linarith [tt.1]),
      near (by linarith) (by linarith),?_,h3,h2⟩
    (mul_nonneg hδ hρ.le) (mul_nonneg hδ hW) (abs_le.mpr tt) hn hQ hPQ
  · change 1/16*ρ ≤ -(3/2*ρ) - -(2*ρ)
    linarith
  · change 1/16*ρ ≤ -(3/2*ρ) - t
    linarith [tt.1]

/-- E:tt-wrong. A prefix that follows the witness of the wrong class i loses ξ. For i ≠ J the
witness π of J does not meet q on [-5/4,-1], and a completion of small slack has the
range of test 3. -/
theorem prefix_wrong (hA : (Able s)) (hY : Cutting Y) (hc : Cutting s.axis)
    (hp : p.Across Y o (before (-s.cut.1)) (before s.rest)) (ho : Offered s J p.start g)
    {t : ℝ} (ht : p.On o (before t)) (hs : SeesSame Y s.axis p p.first (before t))
    (hq : s.Runs none i q c') {ρ W B K L δ η κ P Q ζ D₀ ξ ξ' w : ℝ} (hρ : 0 < ρ)
    (hW : 0 ≤ W) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1/4)
    (hC : Swaps.Connections s.axis none v ρ W B 8 K (1/16) L δ η)
    (q1 : q.On none (before (-(2*ρ)))) (q2 : q.On none (before (-(3/2*ρ))))
    (h1 : |(q.site (before (-(2*ρ))):ℝ)| ≤ K*W) (h2 : |(q.site (before (-(3/2*ρ))):ℝ)| ≤ K*W)
    (h3 : |(p.site (before t):ℝ)| ≤ K*W) (tt : |-(2*ρ) - t| ≤ δ*ρ)
    (hn : |(q.site (before (-(2*ρ))):ℝ) - p.site (before t)| ≤ δ*W)
    (hm : MeetsMany s ρ W B D₀ ξ ξ' w) (hπ : Tame s J (ξ*B) (8*ρ) (D₀*W) π)
    (hK : i ≠ J → ∀ f, s.Runs none J f g → (Windows.best s J) - ξ*B ≤ g + (pay f) →
      (∀ d ∈ Icc (before (-(3/2*ρ))) q.last, f.site d = q.site d) →
      ∀ d, f.On none d → |time d| ≤ 8*ρ → |(f.site d:ℝ)| ≤ D₀*W)
    (hno : i ≠ J → ∀ d, time d ∈ Ioo (-(5/4*ρ)) (-ρ) → ¬ π.MeetsAt q none d)
    (hQ : (cost v (q.restrict (before (-(2*ρ))) q.last)) ≤ κ + Q*B) (hPQ : (P+Q)*B ≤ ζ*B) :
    classCost s v J - κ + (P + (if i = J then 0 else ξ) - (η+ζ))*B ≤
      (cost v (p.restrict p.first (before t))) - g := by
  refine prefix_bound hY hc hp ht hs hq hρ hW hδ hδ1 hC q1 q2 h1 h2 h3 tt hn
    (fun r hr => ?_) hQ hPQ
  have hu := portion_any hY hp.1 (on_first hp.1) ht ht.2.1 hs
  have ht0 : t ≤ 0 := by
    have h4 := (abs_le.mp tt).1
    have h5 := mul_le_mul_of_nonneg_right hδ1 hρ.le
    linarith
  have hu' := outer_ordinary hu.1 (.inl (Interior.cyl_before ht0))
  have hu2 : Endpoints s.axis none (before (-s.cut.1)) (before t) (p.site p.first)
      (p.site (before t)) (p.restrict p.first (before t)) :=
    ⟨⟨hu'.1,hu'.2.1.trans hp.2.1,hu'.2.2⟩,hu.2⟩
  have ho' : Offered s J (p.site p.first) g := by
    rwa [show p.site p.first = p.start from
      congrArg History.start (hY.2.1 p o hp.1 p.first (on_first hp.1))]
  by_cases hi : i = J
  · rw [ite_eq_left hi,zero_mul,sub_zero]
    exact follow_best hA hc hu2 ho' hq q2 hr
  · rw [ite_eq_right hi]
    obtain ⟨f1,f2⟩ := follow_runs hc hu2 ho' hq q2 hr
    exact (follow_wrong hc hu2 ho' hq q2 hr hm hπ (fun h => hK hi _ f1 h f2)
      (x := -(5/4*ρ)) (z := -ρ) (by linarith) (by linarith) (by linarith)
      (show -(3/2*ρ) ≤ -(5/4*ρ) by linarith) (hno hi)).le

/-- The suffix of p from the time t near 2, where it is near the witness q at 2. -/
theorem suffix_bound (hA : (Able s)) (hY : Cutting Y) (hc : Cutting s.axis)
    (hp : p.Across Y o (before (-s.cut.1)) (before s.rest))
    {t : ℝ} (ht : p.On o (after t)) (hs : SeesSame Y s.axis p (after t) p.last)
    (hq : s.Runs none i q c') {ρ W B K L δ η κ P Q ζ : ℝ} (hρ : 0 < ρ) (hW : 0 ≤ W)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1/4) (hC : Swaps.Connections s.axis none v ρ W B 8 K (1/16) L δ η)
    (q1 : q.On none (before (3/2*ρ))) (q2 : q.On none (before (2*ρ)))
    (h1 : |(q.site (before (3/2*ρ)):ℝ)| ≤ K*W) (h2 : |(q.site (before (2*ρ)):ℝ)| ≤ K*W)
    (h3 : |(p.site (after t):ℝ)| ≤ K*W) (tt : |2*ρ - t| ≤ δ*ρ)
    (hn : |(q.site (before (2*ρ)):ℝ) - p.site (after t)| ≤ δ*W)
    (hP : (cost v (q.restrict q.first (before (2*ρ)))) - c' ≤ classCost s v i - κ + P*B)
    (hPQ : (P+Q)*B ≤ ζ*B) :
    κ + (Q - (η+ζ))*B ≤ (cost v (p.restrict (after t) p.last)) := by
  have hd := mul_le_mul_of_nonneg_right hδ1 hρ.le
  rw [abs_le] at tt
  have hw := portion_any hY hp.1 ht (on_last hp.1) ht.2.2 hs
  have hw' := outer_ordinary hw.1 (.inr (Interior.cyl_after (show 0 ≤ t by linarith [tt.2])))
  have near {x : ℝ} (g1 : -(8*ρ) ≤ x) (g2 : x ≤ 8*ρ) : nearTime (8*ρ) (before x) :=
    abs_le.mpr ⟨g1,g2⟩
  refine suffix_low (a₀ := before (2*ρ)) (b := before (3/2*ρ)) hA hc
    ⟨⟨hw'.1,hw'.2.1,hw'.2.2.trans hp.2.2⟩,hw.2⟩ hq q1 q2 (Interior.cyl_before (by linarith)) hC
    ⟨before_layer _ _,before_layer _ _,near (by linarith) (by linarith),
      near (by linarith) (by linarith),?_,h1,h2⟩
    ⟨before_layer _ _,after_layer _ _,near (by linarith) (by linarith),
      abs_le.mpr ⟨show -(8*ρ) ≤ t by linarith [tt.2],show t ≤ 8*ρ by linarith [tt.1]⟩,?_,h1,h3⟩
    (mul_nonneg hδ hρ.le) (mul_nonneg hδ hW) (abs_le.mpr tt) hn hP hPQ
  · change 1/16*ρ ≤ 2*ρ - 3/2*ρ
    linarith
  · change 1/16*ρ ≤ t - 3/2*ρ
    linarith [tt.2]

end TetrominoDeposition.Sh.Upright.MatchPort
