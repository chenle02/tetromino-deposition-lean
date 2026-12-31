/-
Le Chen. The lines of E:tt-offsets are allowed for X09: they are bounded, and the witness
of A stays on the left of the other one, at a distance of more than δ W. Book, Chapter 16,
E:tt-separated and E:tt-offsets.
-/
module

public import TetrominoDeposition.Exchange.MatchFound
public import TetrominoDeposition.Exchange.MatchGap
public import TetrominoDeposition.Exchange.MatchRange
public import TetrominoDeposition.Shells.CuttingPlanarity.Reversal

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Shells Shells.Variables Shells.Lines

variable {S : Scales} {v r D₀ ξ ξ' w τ R K L δ η : ℝ} {s : System} {q : Bool → History}
  {c : Bool → ℝ}

/-- Before the cut the witness of A is on the left: the two do not meet, and they pass the
cut at 0 and 1. -/
theorem witness_order (hX : RegularAxis s.axis)
    (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) {x : ℝ}
    (hx : -(8*r) ≤ x) (hx0 : x < 0) :
    (q true).site (before x) < (q false).site (before x) := by
  by_contra hlt
  rw [not_lt] at hlt
  have hc := CuttingPlanarity.cutting s.axis
  have hr := h.pos.1
  obtain ⟨r1,r2,-⟩ := h.orig.room
  have o1 (J) : (q J).On none (before x) := run_on (h.wit.runs J).1 (by linarith) (by linarith)
  have o2 (J) : (q J).On none (before 0) := run_on (h.wit.runs J).1 (by linarith) (by linarith)
  have hle : before x ≤ before 0 := Interior.cyl_before hx0.le
  have e (J) := cut_endpoints hc (h.wit.runs J).1.1 (o1 J) (o2 J) hle
  obtain ⟨l1,l2⟩ := h.wit.left
  obtain ⟨d,m1,m2,m3⟩ := CuttingPlanarity.crossing hX (e false).1 (e true).1
    (by rw [(e false).2.1,(e true).2.1]; exact hlt)
    (by rw [(e false).2.2,(e true).2.2,l1,l2]; norm_num)
  have hd : d ∈ Icc (before x) (before 0) := ⟨(e false).1.2.1 ▸ m1.2.1,(e false).1.2.2 ▸ m1.2.2⟩
  rw [cut_site hc (h.wit.runs false).1.1 (o1 false) (o2 false) hd,
    cut_site hc (h.wit.runs true).1.1 (o1 true) (o2 true) hd] at m3
  have on (J) : (q J).On none d :=
    ⟨m1.1,(o1 J).2.1.trans hd.1,hd.2.trans (o2 J).2.2⟩
  rcases (show time d ≤ 0 from Prod.Lex.monotone_fst _ _ hd.2).lt_or_eq with ht | ht
  · exact h.wit.apart true false (by decide) d ht ⟨on false,on true,m3⟩
  · have hd0 : d = before 0 := by
      rcases m1.1 with k | k | ⟨k,-⟩
      · rwa [ht] at k
      · rw [ht] at k
        exact absurd (k ▸ hd.2) (not_le.mpr (before_after 0))
      · exact absurd rfl k
    subst hd0
    rw [l1,l2] at m3
    exact absurd m3 (by norm_num)

/-- E:tt-separated: at the times -2r and -r/2 the distance is more than δ W. -/
theorem witness_gap (hX : RegularAxis s.axis)
    (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (hs : 2*τ+2*η ≤ ξ) (hτ : 0 ≤ τ) (hη : 0 ≤ η) {x : ℝ} (hx : -(3*r) ≤ x) (hx0 : x ≤ -(r/2)) :
    δ*S.W r < (q false).site (before x) - (q true).site (before x) := by
  have ord := witness_order hX h (x := x) (by linarith [h.pos.1]) (by linarith [h.pos.1])
  obtain ⟨hO,hw,hC,hP,⟨hr,hW,hB,hδ,-⟩,⟨-,hξ⟩,⟨-,hL⟩⟩ := h
  obtain ⟨r1,r2,r3⟩ := hO.room
  have hor := hO.good.time.2
  have hc := CuttingPlanarity.cutting s.axis
  have on {y : ℝ} (h1 : -(8*r) ≤ y) (h2 : y ≤ 8*r) (J) : (q J).On none (before y) :=
    run_on (hw.runs J).1 (by linarith) (by linarith)
  have o1 := on (y := x) (by linarith) (by linarith)
  have o2 := on (y := x+r/8) (by linarith) (by linarith)
  have nx : nearTime (8*r) (before x) :=
    abs_le.mpr ⟨show -(8*r) ≤ x by linarith,show x ≤ 8*r by linarith⟩
  have ny : nearTime (8*r) (before (x+r/8)) :=
    abs_le.mpr ⟨show -(8*r) ≤ x+r/8 by linarith,show x+r/8 ≤ 8*r by linarith⟩
  have hξ' : ξ*S.B r ≤ S.B r := mul_le_of_le_one_left hB hξ
  have sl : τ*S.B r + τ*S.B r + 2*(η*S.B r) ≤ ξ*S.B r := by
    have := mul_le_mul_of_nonneg_right hs hB
    linarith
  have key := separated hO.good hc (hw.runs true) (hw.runs false)
    (Interior.cyl_before (by linarith)) (o1 true) (o2 true) (o1 false) (o2 false)
    (hw.slack true) (hw.slack false) hC (mul_nonneg hδ hr.le) (mul_nonneg hδ hW)
    (by
      rintro i (rfl | rfl) y (rfl | rfl) <;>
      exact ⟨before_layer _ _,before_layer _ _,nx,ny,show 1/16*r ≤ x+r/8-x by linarith,
        hw.range _ _ (o1 _) nx,hw.range _ _ (o2 _) ny⟩)
    hO.meets (mul_le_mul_of_nonneg_right (by linarith) hB) sl
    (fun u hu e he d hd ht => by
      have h1 := (long_control hO.good hu (by linarith) hu (by linarith) r3 hO.sites hP
        ⟨before x,run_on hu.1 (by linarith) (by linarith),nx,by
          rw [e]; exact hw.range true _ (o1 true) nx⟩).1 d hd ht
      exact h1.trans (mul_le_mul_of_nonneg_right hL hW))
    (x := x+r/8) (z := x+r/4) (by linarith) (by linarith) (by linarith) le_rfl
    (fun d hd => hw.apart false true (by decide) d (by linarith [hd.2]))
  have ord' : ((q true).site (before x):ℝ) < (q false).site (before x) := by exact_mod_cast ord
  rwa [abs_of_neg (by linarith),neg_sub] at key

/-- The places s_i of the two lines at the time -r. The other two lines meet at 0. -/
def meetAt (J : Bool) : ℝ := cond J (-1) 1

lemma meetAt_abs (J : Bool) : |meetAt J| = 1 := by cases J <;> simp [meetAt]

/-- A witness position and an offset are bounded. -/
lemma datum_bounds (hB : 0 < S.B r) (hW : 0 < S.W r)
    (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (h2 : 2 ≤ δ*S.W r) (hs : 2*τ+2*η ≤ ξ)
    (hη : 0 ≤ η) {D : ℝ} (hL : L+4 ≤ D) (J : Bool) {x : ℝ} (hx : |x| ≤ 8*r)
    (hx' : 1/16*r ≤ |x|) :
    |((q J).site (before x):ℝ)/S.W r| ≤ K ∧
      |leadAt S v r (tail v (q true) 0) s q c J x| ≤ D ∧
      |aft v (S.B r) (tail v (q true) 0) (q J) x| ≤ D := by
  obtain ⟨r1,r2,-⟩ := h.orig.room
  obtain ⟨x1,x2⟩ := abs_le.mp hx
  have hξ := h.small.2
  obtain ⟨b1,b2⟩ := offsets_bounded hB h h2 J hx hx'
  obtain ⟨f1,f2⟩ := fore_lead hB h (tail v (q true) 0) J hx
  obtain ⟨g1,g2⟩ := abs_le.mp b1
  refine ⟨?_,abs_le.mpr ⟨by linarith,by linarith⟩,b2.trans (by linarith)⟩
  rw [abs_div,abs_of_pos hW,div_le_iff₀ hW]
  exact h.wit.range J _ (run_on (h.wit.runs J).1 (by linarith) (by linarith)) hx

/-- The two positions in units W, in order with the separation δs. -/
lemma sites_apart (hX : RegularAxis s.axis) (hW : 0 < S.W r)
    (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (hs : 2*τ+2*η ≤ ξ) (hτ : 0 ≤ τ)
    (hη : 0 ≤ η) {δs : ℝ} (hδ : δs ≤ δ) {x : ℝ} (hx : -(3*r) ≤ x) (hx0 : x ≤ -(r/2)) :
    ((q true).site (before x):ℝ)/S.W r + δs ≤ ((q false).site (before x):ℝ)/S.W r := by
  have h1 := witness_gap hX h hs hτ hη hx hx0
  have h3 := mul_le_mul_of_nonneg_right hδ hW.le
  rw [div_add' _ _ _ hW.ne']
  exact div_le_div_of_nonneg_right (by linarith) hW.le

lemma fin_two_lt {i j : Fin 2} (h : i < j) : i = 0 ∧ j = 1 := by omega

theorem allowed₁ (hX : RegularAxis s.axis) (hB : 0 < S.B r) (hW : 0 < S.W r)
    (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (h2 : 2 ≤ δ*S.W r) (hs : 2*τ+2*η ≤ ξ)
    (hτ : 0 ≤ τ) (hη : 0 ≤ η) {D δs : ℝ} (hK : 2*K+2 ≤ D) (hL : L+4 ≤ D) (hδ : δs ≤ δ)
    (hδ' : δs ≤ 2) :
    Allowed D δs 1 fun j => line₁ S v r (tail v (q true) 0) s q c meetAt (cls j) := by
  have hr := h.pos.1
  refine ⟨fun j => ?_,fun i j hij => ?_⟩
  · obtain ⟨b1,b2,-⟩ := datum_bounds hB hW h h2 hs hη hL (cls j) (x := -(2*r))
      (by rw [abs_neg,abs_of_pos (by linarith)]; linarith)
      (by rw [abs_neg,abs_of_pos (by linarith)]; linarith)
    have hK0 := (abs_nonneg _).trans b1
    have m := meetAt_abs (cls j)
    refine ⟨b1.trans (by linarith),m.trans_le (by linarith),(abs_sub _ _).trans ?_,?_⟩
    · change |meetAt (cls j)| + |((q (cls j)).site (before (-(2*r))):ℝ)/S.W r| ≤ _
      linarith
    · change |-leadAt S v r (tail v (q true) 0) s q c (cls j) (-(2*r))| ≤ D
      rwa [abs_neg]
  · obtain ⟨rfl,rfl⟩ := fin_two_lt hij
    exact ⟨sites_apart hX hW h hs hτ hη hδ (by linarith) (by linarith),
      show (-1:ℝ)+δs ≤ 1 by linarith⟩

theorem allowed₂ (hX : RegularAxis s.axis) (hB : 0 < S.B r) (hW : 0 < S.W r)
    (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (h2 : 2 ≤ δ*S.W r) (hs : 2*τ+2*η ≤ ξ)
    (hτ : 0 ≤ τ) (hη : 0 ≤ η) {D δs : ℝ} (hK : 2*K+2 ≤ D) (hL : L+4 ≤ D) (hδ : δs ≤ δ)
    (hδ' : δs ≤ 2) :
    Allowed D δs (1/2) fun j => line₂ S v r (tail v (q true) 0) s q c meetAt (cls j) := by
  have hr := h.pos.1
  refine ⟨fun j => ?_,fun i j hij => ?_⟩
  · obtain ⟨b1,b2,-⟩ := datum_bounds hB hW h h2 hs hη hL (cls j) (x := -(r/2))
      (by rw [abs_neg,abs_of_pos (by linarith)]; linarith)
      (by rw [abs_neg,abs_of_pos (by linarith)]; linarith)
    have hK0 := (abs_nonneg _).trans b1
    have m := meetAt_abs (cls j)
    refine ⟨m.trans_le (by linarith),b1.trans (by linarith),(abs_sub _ _).trans ?_,b2⟩
    change |((q (cls j)).site (before (-(r/2))):ℝ)/S.W r| + |meetAt (cls j)| ≤ _
    linarith
  · obtain ⟨rfl,rfl⟩ := fin_two_lt hij
    exact ⟨show (-1:ℝ)+δs ≤ 1 by linarith,
      sites_apart hX hW h hs hτ hη hδ (by linarith) (by linarith)⟩

theorem allowed₃ (hB : 0 < S.B r) (hW : 0 < S.W r)
    (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (h2 : 2 ≤ δ*S.W r) (hs : 2*τ+2*η ≤ ξ)
    (hη : 0 ≤ η) {D : ℝ} (δs : ℝ) (hK : 2*K+2 ≤ D) (hL : L+4 ≤ D) :
    Allowed D δs (1/2) fun _ : Fin 1 => line₃ S v r (tail v (q true) 0) q 0 := by
  have hr := h.pos.1
  obtain ⟨b1,-,b3⟩ := datum_bounds hB hW h h2 hs hη hL true (x := r/2)
    (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; linarith)
  have hK0 := (abs_nonneg _).trans b1
  refine ⟨fun _ => ⟨b1.trans (by linarith),?_,?_,b3⟩,fun i j hij => absurd hij (by omega)⟩
  · change |(0:ℝ)| ≤ D
    rw [abs_zero]; linarith
  · change |0-((q true).site (before (r/2)):ℝ)/S.W r| ≤ _
    rw [zero_sub,abs_neg]; linarith

theorem allowed₄ (hB : 0 < S.B r) (hW : 0 < S.W r)
    (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (h2 : 2 ≤ δ*S.W r) (hs : 2*τ+2*η ≤ ξ)
    (hη : 0 ≤ η) {D : ℝ} (δs : ℝ) (hK : 2*K+2 ≤ D) (hL : L+4 ≤ D) :
    Allowed D δs 1 fun _ : Fin 1 => line₄ S v r (tail v (q true) 0) q 0 := by
  have hr := h.pos.1
  obtain ⟨b1,-,b3⟩ := datum_bounds hB hW h h2 hs hη hL true (x := 2*r)
    (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; linarith)
  have hK0 := (abs_nonneg _).trans b1
  refine ⟨fun _ => ⟨?_,b1.trans (by linarith),?_,?_⟩,fun i j hij => absurd hij (by omega)⟩
  · change |(0:ℝ)| ≤ D
    rw [abs_zero]; linarith
  · change |((q true).site (before (2*r)):ℝ)/S.W r-0| ≤ _
    rw [sub_zero]; linarith
  · change |-aft v (S.B r) (tail v (q true) 0) (q true) (2*r)| ≤ D
    rwa [abs_neg]

end TetrominoDeposition.Exchange.Match
