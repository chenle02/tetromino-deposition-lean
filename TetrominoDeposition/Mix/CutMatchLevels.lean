/-
Le Chen. A part of the proof: `Exchange/MatchLevels` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchLevels
public import TetrominoDeposition.Mix.CutMatchCentre
public import TetrominoDeposition.Exchange.MatchCentre
public import TetrominoDeposition.Exchange.MatchCrude

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Shells Shells.Variables

variable {S : Spans} {v r D₀ ξ ξ' w τ R K L δ η : ℝ} {s : System} {q : Bool → History}
  {c : Bool → ℝ}

theorem witness_piece (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (J : Bool) {x y : ℝ}
    (hx : -(8*r) ≤ x) (hy : y ≤ 8*r) (hxy : 1/16*r ≤ y-x) :
    |((q J).restrict (before x) (before y)).cost v| ≤ (L+τ)*S.B r := by
  have hB := h.pos.2.2.1
  obtain ⟨hO,hw,hC,-,⟨hr,-,-,-,-⟩,-,-⟩ := h
  obtain ⟨r1,r2,-⟩ := hO.room
  have hc := CuttingPlanarity.cutting s.axis
  have hle : x ≤ y := by linarith
  have o1 : (q J).On none (before x) := run_on (hw.runs J).1 (by linarith) (by linarith)
  have o2 : (q J).On none (before y) := run_on (hw.runs J).1 (by linarith) (by linarith)
  have nx : nearTime (8*r) (before x) := abs_le.mpr ⟨hx,hle.trans hy⟩
  have ny : nearTime (8*r) (before y) := abs_le.mpr ⟨hx.trans hle,hy⟩
  have hs : Separated none r (S.W r) 8 K (1/16) (before x) (before y) ((q J).site (before x))
      ((q J).site (before y)) :=
    ⟨before_layer _ _,before_layer _ _,nx,ny,hxy,hw.range J _ o1 nx,hw.range J _ o2 ny⟩
  have e := cut_endpoints hc (hw.runs J).1.1 o1 o2 (Interior.cyl_before hle)
  have hτ : 0 ≤ τ*S.B r := by
    have h1 := hw.slack J
    have h2 := runs_best hO.good (hw.runs J)
    linarith
  -- from above, by the connection
  obtain ⟨p,hp,cp⟩ := cheap_join hC hs
  have h3 := runs_best hO.good (detour_runs hc (hw.runs J) (hw.runs J) o1 o2 hp)
  have h4 := detour_cost (p := q J) (q := q J) hp.1.2.1 hp.1.2.2 v
  have h5 := cost_split hc (hw.runs J).1.1 o1 v
  have h6 := cut_cost hc (hw.runs J).1.1 o1 o2 (on_last (hw.runs J).1.1)
    (Interior.cyl_before hle) o2.2.2 v
  have h7 : (detour (q J) p (q J) (before x) (before y)).duration = (q J).duration := by
    simp only [detour,History.duration,History.join,History.restrict]
  have h8 : (detour (q J) p (q J) (before x) (before y)).cost v =
      v*(q J).duration - (detour (q J) p (q J) (before x) (before y)).reward := by
    rw [History.cost,h7]
  have h9 : (q J).cost v = v*(q J).duration - (q J).reward := rfl
  have h10 := hw.slack J
  -- from below, by the least cost
  obtain ⟨⟨m,hm,hL⟩,-⟩ := hC _ _ _ _ hs
  have h11 : m ≤ ((q J).restrict (before x) (before y)).cost v := by
    rcases hm with ⟨-,h'⟩ | ⟨u,hu,eu,hmin⟩
    · exact absurd h' WithTop.coe_ne_top
    · rw [WithTop.coe_injective eu]
      exact hmin _ e
  have h12 := (abs_le.mp hL).1
  rw [add_mul]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The suffix of each witness from the time x, away from the cut, against the level κ. -/
theorem level_near (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (hW : 2 ≤ δ*S.W r)
    (i : Bool) {x : ℝ} (hx : |x| ≤ 8*r) (hx' : 1/16*r ≤ |x|) :
    |tail v (q i) x - tail v (q true) 0| ≤ (L+2*τ+η)*S.B r := by
  have t1 := tail_zero h hW i true
  have t2 := tail_zero h hW true i
  have hr := h.pos.1
  obtain ⟨x1,x2⟩ := abs_le.mp hx
  have hc := CuttingPlanarity.cutting s.axis
  obtain ⟨r1,r2,-⟩ := h.orig.room
  have on {x : ℝ} (h1 : -(8*r) ≤ x) (h2 : x ≤ 8*r) : (q i).On none (before x) :=
    run_on (h.wit.runs i).1 (by linarith) (by linarith)
  have o0 := on (x := 0) (by linarith) (by linarith)
  have o1 := on x1 x2
  have hl := on_last (h.wit.runs i).1.1
  have key : |tail v (q i) x - tail v (q i) 0| ≤ (L+τ)*S.B r := by
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx'
      have e := cut_cost hc (h.wit.runs i).1.1 o0 o1 hl (Interior.cyl_before h0) o1.2.2 v
      have p := witness_piece h i (x := 0) (y := x) (by linarith) x2 (by linarith)
      rw [abs_sub_comm]
      simp only [tail]
      rwa [e,add_sub_cancel_right]
    · rw [abs_of_nonpos h0] at hx'
      have e := cut_cost hc (h.wit.runs i).1.1 o1 o0 hl (Interior.cyl_before h0) o0.2.2 v
      have p := witness_piece h i (x := x) (y := 0) x1 (by linarith) (by linarith)
      simp only [tail]
      rwa [e,add_sub_cancel_right]
  obtain ⟨k1,k2⟩ := abs_le.mp key
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- E:tt-offsets: all offsets are bounded by L+2τ+η. -/
theorem offsets_bounded (hB : 0 < S.B r) (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c)
    (hW : 2 ≤ δ*S.W r) (i : Bool) {x : ℝ} (hx : |x| ≤ 8*r) (hx' : 1/16*r ≤ |x|) :
    |fore v (S.B r) (tail v (q true) 0) (q i) x| ≤ L+2*τ+η ∧
      |aft v (S.B r) (tail v (q true) 0) (q i) x| ≤ L+2*τ+η := by
  have h1 := level_near h hW i hx hx'
  constructor
  · rw [fore,abs_div,abs_of_pos hB,div_le_iff₀ hB,abs_sub_comm]
    exact h1
  · rw [aft,abs_div,abs_of_pos hB,div_le_iff₀ hB]
    exact h1

end TetrominoDeposition.Mix.CutMatching
