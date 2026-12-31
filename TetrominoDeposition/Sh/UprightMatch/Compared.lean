/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchCompared.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.AgreeTarget
public import TetrominoDeposition.Sh.UprightMatch.Assembled
public import TetrominoDeposition.Sh.UprightMatch.OuterPieces

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables Shells.Lines

variable {S : Scales} {v r D₀ ξ ξ' w₀ τ R K L δ η K' L' δ' η' : ℝ} {s : System}
  {q : Bool → History} {c : Bool → ℝ}

/-- Near the cut the witnesses stay within ηW + 1 of zero. -/
theorem witness_window (h : Outside S v r D₀ ξ ξ' w₀ τ R K L δ η s q c) (hK : 1 ≤ K*S.W r)
    (J : Bool) {x : ℝ} (hx : |x| ≤ δ*r) :
    |((q J).site (before x):ℝ)| ≤ η*S.W r + 1 := by
  obtain ⟨hO,hw,-,hP,⟨hr,-,hB,-,hδ⟩,⟨hτ,hξ⟩,-⟩ := h
  obtain ⟨r1,r2,r3⟩ := hO.room
  have rest : s.rest = s.hor - s.cut.1 := rfl
  have hx8 : |x| ≤ 8*r := hx.trans (by nlinarith)
  obtain ⟨x1,x2⟩ := abs_le.mp hx8
  have o1 := run_on (hw.runs J).1 (t := x) (by linarith) (by linarith)
  have o0 := run_on (hw.runs J).1 (t := 0) (by linarith) (by linarith)
  have n1 : nearTime (8*r) (before x) := hx8
  have n0 : nearTime (8*r) (before 0) := by
    change |(0:ℝ)| ≤ _
    rw [abs_zero]
    linarith
  have hs : (Windows.best s J) - S.B r ≤ c J + (pay (q J)) := by
    have := hw.slack J
    nlinarith
  have hC := long_control hO.good (hw.runs J) hs (hw.runs J) (by linarith) r3 hO.sites hP
    ⟨_,o0,n0,(hw.cut J).trans hK⟩
  have e : |((q J).site (before x):ℝ) - (q J).site (before 0)| ≤ η*S.W r := by
    rcases le_total x 0 with h | h
    · rw [abs_sub_comm]
      refine (hC.2 _ _ o1 o0 (Interior.cyl_before h) n1 n0).2 ?_
      change 0 - x ≤ _
      linarith [(abs_le.mp hx).1]
    · refine (hC.2 _ _ o0 o1 (Interior.cyl_before h) n0 n1).2 ?_
      change x - 0 ≤ _
      linarith [(abs_le.mp hx).2]
  have := abs_add_le (((q J).site (before x):ℝ) - (q J).site (before 0)) ((q J).site (before 0))
  rw [sub_add_cancel] at this
  exact this.trans (add_le_add e (hw.cut J))

/-- The two middle pieces through a site of the window, in the clocks of the witnesses. The
motion of the witnesses next to the cut is read from a second test (δ',η'), since the
tolerance δ of the first can be smaller than its η. -/
theorem window_pieces {h w A Lb : ℝ} (hB : 0 < S.B r)
    (hO : Outside S v r D₀ ξ ξ' w₀ τ R K L δ η s q c)
    (hM : Outside S v r D₀ ξ ξ' w₀ τ R K' L' δ' η' s q c)
    (hT : Swaps.BoundedPaths s.axis none v r (S.W r) (S.B r) 8 K A Lb δ η) (hW : 0 ≤ S.W r)
    (hW2 : 2 ≤ δ*S.W r) (hK : 1 ≤ K'*S.W r) (hw : w ≤ K) (h0 : 0 < h) (h1 : h ≤ 1/16)
    (hd : h ≤ δ) (hd' : h ≤ δ')
    (hn : η'*S.W r + 1 + w*S.W r ≤ δ*S.W r) (κ : ℝ) (J : Bool) {b : ℤ}
    (hb : b ∈ siteWindow 0 (w*S.W r)) : |(b:ℝ)| ≤ K*S.W r ∧ ∃ n₀ n₂ : History,
      Endpoints s.axis none (before (-(r/2))) (before (-(h*r)))
        ((q J).site (before (-(r/2)))) b n₀ ∧
      Endpoints s.axis none (after (h*r)) (before (r/2)) b
        ((q true).site (before (r/2))) n₂ ∧
      (cost v n₀) + η * S.B r + (cost v n₂) ≤
        (-leadAt S v r κ s q c J (-(r/2)) - aft v (S.B r) κ (q true) (r/2) +
          (6*η + 2*τ)) * S.B r := by
  have hb' : |(b:ℝ)| ≤ w*S.W r := by
    have : |(b:ℝ) - 0| ≤ w*S.W r := hb
    rwa [sub_zero] at this
  have hbK := hb'.trans (mul_le_mul_of_nonneg_right hw hW)
  have k : h*r ≤ δ'*r := mul_le_mul_of_nonneg_right hd' hO.pos.1.le
  have k0 : 0 ≤ h*r := (mul_pos h0 hO.pos.1).le
  have near (i : Bool) {x : ℝ} (hx : |x| ≤ δ'*r) :
      |((q i).site (before x):ℝ) - b| ≤ δ*S.W r :=
    (abs_sub _ _).trans ((add_le_add (witness_window hM hK i hx) hb').trans hn)
  exact ⟨hbK,through_site hB hO hT hW2 κ J h0 h1 hd hbK
    (near J (by rwa [abs_neg,abs_of_nonneg k0])) (near true (by rwa [abs_of_nonneg k0]))⟩

/-- With a return at b the two pieces become a path through b at -hr, and one at hr. -/
theorem two_ways {Y : AxisZ} {W B h : ℝ} {b x y : ℤ} {a d : Layer} {n₀ n₂ : History}
    (hR : Swaps.Returns Y none v r W B K h η) (hb : |(b:ℝ)| ≤ K*W)
    (h0 : Endpoints Y none a (before (-(h*r))) x b n₀)
    (h2 : Endpoints Y none (after (h*r)) d b y n₂) :
    (∃ n, Endpoints Y none (before (-(h*r))) d b y n ∧
      (cost v n₀) + (cost v n) ≤ (cost v n₀) + η*B + (cost v n₂)) ∧
    ∃ n, Endpoints Y none a (after (h*r)) x b n ∧
      (cost v n) + (cost v n₂) ≤ (cost v n₀) + η*B + (cost v n₂) := by
  have hc := CuttingPlanarity.cutting Y
  constructor
  · obtain ⟨n,hn,cn⟩ := cross hc hR hb h2
    exact ⟨n,hn,by linarith⟩
  · obtain ⟨p,hp,cp,-⟩ := hR b hb (before (-(h*r))) (after (h*r)) (before_layer _ _)
      (after_layer _ _) rfl rfl
    obtain ⟨g,cg⟩ := glue hc h0 hp v
    exact ⟨_,g,by rw [cg]; linarith [le_abs_self ((cost v p))]⟩

/-- The offer of a run, for a system with the same list and cut. -/
lemma run_offered {t : System} {J : Bool} {p : History} {g : ℝ} (h : s.Runs none J p g)
    (tl : t.list = s.list) (tc : t.cut = s.cut) :
    Exchange.Windows.Offered t J (p.site p.first) g := by
  obtain ⟨h1,h2⟩ := h
  rw [CuttingPlanarity.site_initial h1.1]
  unfold Exchange.Windows.Offered
  rw [tl,tc]
  cases J <;> exact h2

/-- `Compared` for the original system, without a change. -/
theorem compared_same {h w ζ A Lb : ℝ} (hB : 0 < S.B r)
    (hO : Outside S v r D₀ ξ ξ' w₀ τ R K L δ η s q c)
    (hM : Outside S v r D₀ ξ ξ' w₀ τ R K' L' δ' η' s q c)
    (hT : Swaps.BoundedPaths s.axis none v r (S.W r) (S.B r) 8 K A Lb δ η)
    (hR : Swaps.Returns s.axis none v r (S.W r) (S.B r) K h η) (hW : 0 ≤ S.W r)
    (hW2 : 2 ≤ δ*S.W r) (hK : 1 ≤ K'*S.W r) (hw : w ≤ K) (h0 : 0 < h) (h1 : h ≤ 1/16)
    (hd : h ≤ δ) (hd' : h ≤ δ')
    (hn : η'*S.W r + 1 + w*S.W r ≤ δ*S.W r) (hζ : 6*η + 2*τ ≤ ζ) :
    Compared s v r (S.W r) (S.B r) h w ζ (classCost s v) := by
  intro J b hb
  have hr := hO.pos.1
  obtain ⟨r1,r2,-⟩ := hO.orig.room
  have hc := CuttingPlanarity.cutting s.axis
  obtain ⟨hbK,n₀,n₂,e0,e2,cm⟩ := window_pieces hB hO hM hT hW hW2 hK hw h0 h1 hd hd' hn 0 J hb
  obtain ⟨⟨m₁,f1,g1⟩,m₂,f2,g2⟩ := two_ways hR hbK e0 e2
  have hv := (hO.wit.runs J).1
  have hv' := (hO.wit.runs true).1
  have o1 := run_on hv (t := -(r/2)) (by linarith) (by linarith)
  have o2 := run_on hv' (t := r/2) (by linarith) (by linarith)
  have l1 : (q J).On none (q J).first := ⟨by rw [hv.2.1]; exact before_layer _ _,le_rfl,
    o1.2.1.trans o1.2.2⟩
  have l2 : (q true).On none (q true).last := ⟨by rw [hv'.2.2]; exact before_layer _ _,
    o2.2.1.trans o2.2.2,le_rfl⟩
  have u1 := cut_endpoints hc hv.1 l1 o1 o1.2.1
  have u2 := cut_endpoints hc hv'.1 o2 l2 o2.2.2
  rw [hv.2.1] at u1
  rw [hv'.2.2] at u2
  have ho := run_offered (hO.wit.runs J) rfl rfl
  rw [hv.2.1] at ho
  have c0 := lead_cost (κ := 0) (m := classCost s v J)
    (u := (cost v ((q J).restrict (q J).first (before (-(r/2))))) - c J) hB
  have c1 := aft_cost (v := v) (κ := 0) (x := r/2) (q := q true) hB
  rw [hv.2.1] at c0
  rw [tail,hv'.2.2] at c1
  have cζ := mul_le_mul_of_nonneg_right hζ hB.le
  rw [leadAt,hv.2.1] at cm
  refine ⟨c J,?_,?_⟩
  · obtain ⟨a1,b1⟩ := glue hc u1 e0 v
    obtain ⟨a2,b2⟩ := glue hc f1 u2 v
    exact ⟨_,_,_,_,ho,a1,a2,by rw [b1,b2]; linarith⟩
  · obtain ⟨a1,b1⟩ := glue hc u1 f2 v
    obtain ⟨a2,b2⟩ := glue hc e2 u2 v
    exact ⟨_,_,_,_,ho,a1,a2,by rw [b1,b2]; linarith⟩

/-- `Compared` for the changed system t: outside the four strips it has the clocks of sk, in
between those of sl and the filling, and in the strips it follows the lines of the class. -/
theorem compared_changed {sk sl t : System} {qk ql : Bool → History} {ck cl : Bool → ℝ}
    {h w ζ e A Lb A₁ L₁ δ₁ η₁ R' κ κ' z' : ℝ} {z : Bool → ℝ} {σ : Fin 4 → ℝ}
    (hB : 0 < S.B r) (hW : 0 < S.W r)
    (hk : Outside S v r D₀ ξ ξ' w₀ τ R K L δ η sk qk ck)
    (hl : Outside S v r D₀ ξ ξ' w₀ τ R K L δ η sl ql cl)
    (hM : Outside S v r D₀ ξ ξ' w₀ τ R K' L' δ' η' sl ql cl)
    (tl : t.list = sk.list) (tc : t.cut = sk.cut) (th : t.hor = sk.hor)
    (f₁ : ∀ J, Follows S v (-(2*r)) r 1 e (σ 0) (line₁ S v r κ sk qk ck z J) t.axis)
    (f₂ : ∀ J, Follows S v (-r) r (1/2) e (σ 1) (line₂ S v r κ' sl ql cl z J) t.axis)
    (f₃ : Follows S v (r/2) r (1/2) e (σ 2) (line₃ S v r κ' ql z') t.axis)
    (f₄ : Follows S v r r 1 e (σ 3) (line₄ S v r κ qk z') t.axis)
    (outer : ∀ y, 2*r ≤ |y| → ∀ x, (Launch sk.axis y x ↔ Launch t.axis y x))
    (inner : ∀ y (j : ℤ) b, h*r ≤ |y| → |y| ≤ r/2 → |(j:ℝ)| < R' →
      (Launch sl.axis y (j,b) ↔ Launch t.axis y (j,b)))
    (hT : Swaps.BoundedPaths sl.axis none v r (S.W r) (S.B r) 8 K A Lb δ η)
    (hT₁ : Swaps.BoundedPaths sl.axis none v r (S.W r) (S.B r) 8 K A₁ L₁ δ₁ η₁)
    (hL₁ : L₁*S.W r < R')
    (hA₁ : ∀ J, -leadAt S v r κ' sl ql cl J (-(r/2)) - aft v (S.B r) κ' (ql true) (r/2) +
      (6*η + 2*τ) + Lb ≤ A₁)
    (hR : Swaps.Returns t.axis none v r (S.W r) (S.B r) K h η)
    (hW2 : 2 ≤ δ*S.W r) (hK : 1 ≤ K'*S.W r) (hw : w ≤ K) (h0 : 0 < h) (h1 : h ≤ 1/16)
    (hd : h ≤ δ) (hd' : h ≤ δ')
    (hn : η'*S.W r + 1 + w*S.W r ≤ δ*S.W r) (hζ : 4*e + 6*η + 2*τ ≤ ζ) :
    Compared t v r (S.W r) (S.B r) h w ζ
      (fun J => classCost sk v J - (∑ i, σ i)*S.B r) := by
  intro J b hb
  have hr := hl.pos.1
  have k0 : 0 < h*r := mul_pos h0 hr
  have k1 : h*r ≤ 1/16*r := mul_le_mul_of_nonneg_right h1 hr.le
  obtain ⟨r1,r2,-⟩ := hl.orig.room
  obtain ⟨r3,r4,-⟩ := hk.orig.room
  obtain ⟨hbK,n₀,n₂,e0,e2,cm⟩ := window_pieces hB hl hM hT hW.le hW2 hK hw h0 h1 hd hd' hn κ' J hb
  have ntA {x : ℝ} (h1 : -(8*r) ≤ x) (h2 : x ≤ 8*r) : nearTime (8*r) (after x) :=
    abs_le.mpr ⟨h1,h2⟩
  have nt {x : ℝ} (h1 : -(8*r) ≤ x) (h2 : x ≤ 8*r) : nearTime (8*r) (before x) :=
    abs_le.mpr ⟨h1,h2⟩
  have t0 := nt (x := -(r/2)) (by linarith) (by linarith)
  have t1 := nt (x := -(h*r)) (by linarith) (by linarith)
  have t2 := ntA (x := h*r) (by linarith) (by linarith)
  have t3 := nt (x := r/2) (by linarith) (by linarith)
  have s0 := hl.wit.range J _ (run_on (hl.wit.runs J).1 (t := -(r/2)) (by linarith)
    (by linarith)) t0
  -- the pieces are cheap, so they stay in the box where t has the clocks of sl
  have low0 := (hT _ e0.1.1 (by rw [e0.1.2.1]; exact t0) (by rw [e0.1.2.2]; exact t1)
    (.inr (by rw [e0.2.2]; exact hbK))).1
  have low2 := (hT _ e2.1.1 (by rw [e2.1.2.1]; exact t2) (by rw [e2.1.2.2]; exact t3)
    (.inl (by rw [e2.2.1]; exact hbK))).1
  have hη : 0 ≤ η*S.B r := by
    obtain ⟨p,-,hp,-⟩ := hR b hbK (before (-(h*r))) (after (h*r)) (before_layer _ _)
      (after_layer _ _) rfl rfl
    exact (abs_nonneg _).trans hp
  obtain ⟨up0,up2⟩ := single_upper cm hη low0 low2
  have hA := mul_le_mul_of_nonneg_right (hA₁ J) hB.le
  have e0' := carry e0 hT₁ t0 t1 s0 (up0.trans hA) fun y y1 y2 j i hj => by
    have g1 := Exchange.Windows.before_iff.mp y1
    have g2 := Exchange.Windows.after_before.mp y2
    refine inner y j i ?_ ?_ (hj.trans_lt hL₁)
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  have e2' := carry e2 hT₁ t2 t3 hbK (up2.trans hA) fun y y1 y2 j i hj => by
    have g1 := Exchange.Windows.after_before.mp y1
    have g2 := Exchange.Windows.after_before.mp y2
    refine inner y j i ?_ ?_ (hj.trans_lt hL₁)
    · rw [abs_of_nonneg (by linarith)]; exact g1.le
    · rw [abs_of_nonneg (by linarith)]; exact g2.le
  obtain ⟨⟨m₁,a1,b1⟩,m₂,a2,b2⟩ := two_ways hR hbK e0' e2'
  -- the outer pieces are those of the witnesses of k
  have hv := (hk.wit.runs J).1
  have hv' := (hk.wit.runs true).1
  have on (i : Bool) {x : ℝ} (h1 : -(8*r) ≤ x) (h2 : x ≤ 8*r) : (qk i).On none (before x) :=
    run_on (hk.wit.runs i).1 (by linarith) (by linarith)
  have u1 := (outer_carry (CuttingPlanarity.cutting _) hv.1 outer
    (on J (by linarith) (by linarith))
    (on J (by linarith) (by linarith))).1
  have u2 := (outer_carry (CuttingPlanarity.cutting _) hv'.1 outer
    (on true (by linarith) (by linarith))
    (on true (by linarith) (by linarith))).2
  have ho := run_offered (hk.wit.runs J) tl tc
  have rt : t.rest = sk.rest := by
    change t.hor - t.cut.1 = sk.hor - sk.cut.1
    rw [th,tc]
  have f1 : (qk J).first = before (-t.cut.1) := by rw [hv.2.1,tc]
  have f2 : (qk true).last = before t.rest := by rw [hv'.2.2,rt]
  have c0 : (cost v ((qk J).restrict (qk J).first (before (-(2*r))))) - ck J ≤
      classCost sk v J - κ + leadAt S v r κ sk qk ck J (-(2*r))*S.B r := (lead_cost hB).le
  have c6 : (cost v ((qk true).restrict (before (2*r)) (qk true).last)) ≤
      κ + aft v (S.B r) κ (qk true) (2*r)*S.B r := (aft_cost hB).le
  nth_rewrite 1 [f1] at u1
  nth_rewrite 1 [f2] at u2
  have weak {m : Layer} (H : Through t v J m b (ck J) (classCost sk v J - (∑ i, σ i)*S.B r +
      (4*e+(6*η+2*τ))*S.B r)) :
      Through t v J m b (ck J) (classCost sk v J - (∑ i, σ i)*S.B r + ζ*S.B r) := by
    obtain ⟨x₀,y,u,w,H1,H2,H3,H4⟩ := H
    exact ⟨x₀,y,u,w,H1,H2,H3,H4.trans (by
      linarith [mul_le_mul_of_nonneg_right (show 4*e+(6*η+2*τ) ≤ ζ by linarith) hB.le])⟩
  exact ⟨ck J,
    weak (compare_lines hW ho u1 (f₁ J) (f₂ J) e0' a1 f₃ f₄ u2 c0 (b1.trans cm) c6),
    weak (compare_lines hW ho u1 (f₁ J) (f₂ J) a2 e2' f₃ f₄ u2 c0 (b2.trans cm) c6)⟩

end TetrominoDeposition.Sh.Upright.MatchPort
