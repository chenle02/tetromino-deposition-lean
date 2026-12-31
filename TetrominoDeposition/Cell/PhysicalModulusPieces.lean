/-
Le Chen. B09 piece chains along routes, sub-piece bound from an enclosing full cell test via
stay extensions, and reduction of modCutPos junctions to ordinary modOrdCut junctions (exact
for clause (a), near cut for clause (b)).
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusCellProb
public import TetrominoDeposition.Cell.PhysicalModulusCuts
public import TetrominoDeposition.Cell.CutRoute
public import TetrominoDeposition.Cell.JoinRoute
public import TetrominoDeposition.Cell.Stay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalModulus

/-- Data of one piece of a route partition: piece window (u, v], enclosing cell
window (U, V], piece sites and weight, and dyadic level/bin labels. -/
structure PieceData where
  u : Time
  v : Time
  U : Time
  V : Time
  xin : ℤ
  yout : ℤ
  d : ℤ
  l : List ℤ
  j : ℕ
  isPart : Bool

/-- Consecutive route pieces on (u, v] tiling (s, t] from left site x to right
site y with total weight q. -/
inductive PieceChain (n : Counts) (b : Marks) :
    List PieceData → Time → ℤ → Time → ℤ → ℤ → Prop
  | nil {s : Time} {x : ℤ} : PieceChain n b [] s x s x 0
  | cons {p : PieceData} {ps : List PieceData} {s t : Time} {x y q' : ℤ}
      (hu : p.u = s) (hx : p.xin = x)
      (hr : Route n b p.u p.yout (Ioc p.u p.v) p.l p.xin p.d)
      (ht : PieceChain n b ps p.v p.yout t y q') :
      PieceChain n b (p :: ps) s x t y (p.d + q')

lemma pieceChain_q_eq {n : Counts} {b : Marks} {ps : List PieceData}
    {s t : Time} {x y q : ℤ} (h : PieceChain n b ps s x t y q) :
    q = (ps.map PieceData.d).sum := by
  induction h with
  | nil => rfl
  | cons _hu _hx _hr _ht ih =>
      simp only [List.map_cons, List.sum_cons, ih]

lemma pieceChain_time_bounds {n : Counts} {b : Marks} {ps : List PieceData}
    {s t : Time} {x y q : ℤ} (h : PieceChain n b ps s x t y q)
    (hmono : ∀ p ∈ ps, p.u ≤ p.v) : ∀ p ∈ ps, s ≤ p.u ∧ p.v ≤ t := by
  revert hmono
  induction h with
  | @nil _s _x =>
      intro _hmono p hp
      simp at hp
  | @cons pc ps s t _x _y _q' hu _hx _hr _ht ih =>
      intro hmono p hp
      have hih : ∀ r ∈ ps, pc.v ≤ r.u ∧ r.v ≤ t :=
        fun r hr' => ih (fun z hz => hmono z (by simp [hz])) r hr'
      rcases List.mem_cons.mp hp with rfl | hp'
      · constructor
        · exact le_of_eq hu.symm
        · cases ps with
          | nil =>
              cases _ht with
              | nil => exact le_rfl
          | cons pc2 _ps2 =>
              have hb := hih pc2 (by simp)
              have h2u : pc2.u ≤ pc2.v := hmono pc2 (by simp)
              exact le_trans hb.1 (le_trans h2u hb.2)
      · have hs_pc : s ≤ pc.v := by
          rw [← hu]
          exact hmono pc (by simp)
        have hb := hih p hp'
        exact ⟨le_trans hs_pc hb.1, hb.2⟩

lemma pieceChain_sum_ineq {n : Counts} {b : Marks} {ps : List PieceData}
    {s t : Time} {x y q : ℤ} (h : PieceChain n b ps s x t y q) (v0 : ℝ)
    (D E : PieceData → ℝ)
    (hdE : ∀ p ∈ ps,
      (p.d : ℝ) - ((p.v : ℝ) - (p.u : ℝ)) * v0 + D p ≤ E p) :
    ((q : ℝ) - ((t : ℝ) - (s : ℝ)) * v0 + (ps.map D).sum ≤ (ps.map E).sum) := by
  revert hdE
  induction h with
  | @nil _s _x =>
      intro _hdE
      simp
  | @cons p ps _s _t _x _y _q' _hu _hx _hr _ht ih =>
      intro hdE
      have hhead := hdE p (by simp)
      have htail := ih (fun r hr' => hdE r (by simp [hr']))
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      rw [← _hu]
      linarith

lemma pieceChain_abs_disp {n : Counts} {b : Marks} {ps : List PieceData}
    {s t : Time} {x y q : ℤ} (h : PieceChain n b ps s x t y q) :
    |(y : ℝ) - (x : ℝ)| ≤
      (ps.map (fun p => |(p.xin : ℝ) - (p.yout : ℝ)|)).sum := by
  induction h with
  | @nil _s _x =>
      simp
  | @cons p _ps _s _t x y _q' _hu hx _hr _ht ih =>
      have hxr : (p.xin : ℝ) = (x : ℝ) := by exact_mod_cast hx
      have htri : |(y : ℝ) - (x : ℝ)| ≤
          |(y : ℝ) - (p.yout : ℝ)| + |(p.yout : ℝ) - (x : ℝ)| := by
        have heq : (y : ℝ) - (x : ℝ) =
            ((y : ℝ) - (p.yout : ℝ)) + ((p.yout : ℝ) - (x : ℝ)) := by ring
        rw [heq]
        exact abs_add_le _ _
      have habs : |(p.yout : ℝ) - (x : ℝ)| =
          |(p.xin : ℝ) - (p.yout : ℝ)| := by
        rw [← hxr]
        exact abs_sub_comm _ _
      simp only [List.map_cons, List.sum_cons]
      linarith

/-- Piece window times are sub-interval endpoints of a list of pairs. -/
def TimesCover (ivs : List (Time × Time)) (s t : Time) : Prop :=
  match ivs with
  | [] => s = t
  | iv :: tl => iv.1 = s ∧ TimesCover tl iv.2 t

lemma timesCover_bounds {ivs : List (Time × Time)} {s t : Time}
    (hcov : TimesCover ivs s t) (hiv : ∀ iv ∈ ivs, iv.1 ≤ iv.2) :
    s ≤ t ∧ ∀ iv ∈ ivs, s ≤ iv.1 ∧ iv.2 ≤ t := by
  induction ivs generalizing s with
  | nil =>
      change s = t at hcov
      subst t
      exact ⟨le_rfl, by simp⟩
  | cons iv tl ih =>
      change iv.1 = s ∧ TimesCover tl iv.2 t at hcov
      obtain ⟨hiv1, htl⟩ := hcov
      have hiv_tail : ∀ q ∈ tl, q.1 ≤ q.2 := fun q hq => hiv q (by simp [hq])
      obtain ⟨hst_tl, hb_tl⟩ := ih htl hiv_tail
      have hiv0 : iv.1 ≤ iv.2 := hiv iv (by simp)
      have hs_le : s ≤ iv.2 := by rw [← hiv1]; exact hiv0
      have hs_t : s ≤ t := le_trans hs_le hst_tl
      refine ⟨hs_t, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨le_of_eq hiv1.symm, hst_tl⟩
      · have hb := hb_tl q hq'
        exact ⟨le_trans hs_le hb.1, hb.2⟩

/-- Build a piece chain from template pieces tmpls (whose u, v windows tile (s, t]),
keeping static fields (u, v, U, V, j) of each template and filling route fields. -/
lemma build_pieceChain {n : Counts} {b : Marks}
    (tmpls : List PieceData)
    {s t : Time} {cs : List ℤ} {x y q : ℤ}
    (h : Route n b s y (Ioc s t) cs x q)
    (hcov : TimesCover (tmpls.map (fun p => (p.u, p.v))) s t)
    (hiv : ∀ p ∈ tmpls, p.u ≤ p.v) :
    ∃ ps : List PieceData, PieceChain n b ps s x t y q ∧
      List.map (fun p => (p.u, p.v, p.U, p.V, p.j, p.isPart)) ps =
        List.map (fun p => (p.u, p.v, p.U, p.V, p.j, p.isPart)) tmpls := by
  induction tmpls generalizing s x cs q with
  | nil =>
      simp only [List.map_nil] at hcov
      change s = t at hcov
      subst t
      have hne : (Ioc s s : Set Time) = ∅ := by simp
      obtain ⟨_hcs0, hx0, hq0⟩ := route_empty_window hne h
      subst y
      subst q
      exact ⟨[], PieceChain.nil, rfl⟩
  | cons tv tl ih =>
      simp only [List.map_cons] at hcov
      change tv.u = s ∧ TimesCover (tl.map (fun p => (p.u, p.v))) tv.v t at hcov
      obtain ⟨hu1, htl⟩ := hcov
      have hiv_tail : ∀ p ∈ tl, p.u ≤ p.v := fun p hp => hiv p (by simp [hp])
      have hiv_pair_tl : ∀ iv ∈ tl.map (fun p => (p.u, p.v)), iv.1 ≤ iv.2 := by
        intro iv hiv'
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hiv'
        exact hiv p (by simp [hp])
      have hv1_le : tv.v ≤ t := (timesCover_bounds htl hiv_pair_tl).1
      have hs_v1 : s ≤ tv.v := by
        rw [← hu1]
        exact hiv tv (by simp)
      obtain ⟨z, l, e, a, d, hl, he, hcs, hq⟩ := cut_route hs_v1 hv1_le h
      subst cs
      subst q
      obtain ⟨ps_tail, hchain_tl, hmap⟩ := ih hl htl hiv_tail
      let p0 : PieceData := { tv with xin := x, yout := z, d := a, l := e }
      have he' : Route n b tv.u z (Ioc tv.u tv.v) e x a := by
        rw [hu1]
        exact he
      have hp0u : p0.u = s := hu1
      have hp0x : p0.xin = x := rfl
      have hp0f : (p0.u, p0.v, p0.U, p0.V, p0.j, p0.isPart) = (tv.u, tv.v, tv.U, tv.V, tv.j, tv.isPart) := rfl
      refine ⟨p0 :: ps_tail, ?_, ?_⟩
      · exact PieceChain.cons hp0u hp0x he' hchain_tl
      · simp only [List.map_cons, hmap, hp0f]

lemma piece_map_correspond {ps tmpls : List PieceData}
    (hmap : List.map (fun p => (p.u, p.v, p.U, p.V, p.j, p.isPart)) ps =
      List.map (fun p => (p.u, p.v, p.U, p.V, p.j, p.isPart)) tmpls)
    {p : PieceData} (hp : p ∈ ps) :
    ∃ t ∈ tmpls, (p.u, p.v, p.U, p.V, p.j, p.isPart) = (t.u, t.v, t.U, t.V, t.j, t.isPart) := by
  have hmem : (p.u, p.v, p.U, p.V, p.j, p.isPart) ∈
      List.map (fun p => (p.u, p.v, p.U, p.V, p.j, p.isPart)) ps :=
    List.mem_map_of_mem hp
  rw [hmap] at hmem
  obtain ⟨t, ht, hteq⟩ := List.mem_map.mp hmem
  exact ⟨t, ht, hteq.symm⟩

lemma countP_j_eq_of_map {ps tmpls : List PieceData}
    (hmap : List.map (fun p => (p.u, p.v, p.U, p.V, p.j, p.isPart)) ps =
      List.map (fun p => (p.u, p.v, p.U, p.V, p.j, p.isPart)) tmpls) (k : ℕ) :
    ps.countP (fun p => decide (p.j = k)) =
      tmpls.countP (fun t => decide (t.j = k)) := by
  have hcount := congrArg
    (fun L : List (Time × Time × Time × Time × ℕ × Bool) =>
      L.countP (fun t => match t with | (_, _, _, _, j, _) => decide (j = k))) hmap
  rw [List.countP_map, List.countP_map] at hcount
  exact hcount

/-- Bound a sub-route on (u, v] inside a tested full cell (U, V] by extending
with stays at both ends. hloss bounds the extra centring cost in real time. -/
lemma piece_bound_of_enclosing {n : Counts} {b : Marks} (hn : good n)
    {U u v V : Time} (hUu : U ≤ u) (huv : u ≤ v) (hvV : v ≤ V)
    {v0 B_L pen z_c extra : ℝ} {X Y d_k : ℤ} {l_piece : List ℤ}
    (hpen : penWinPred n b v0 B_L pen U V z_c)
    (hy : |(Y : ℝ) - z_c| ≤ B_L ^ 2)
    (hsub : Route n b u Y (Ioc u v) l_piece X d_k)
    (hloss : ((V : ℝ) - (U : ℝ)) * v0 - ((v : ℝ) - (u : ℝ)) * v0 ≤ extra) :
    (d_k : ℝ) - ((v : ℝ) - (u : ℝ)) * v0 +
        |(X : ℝ) - (Y : ℝ)| / (2 * B_L) ≤ pen * B_L + extra := by
  obtain ⟨csL, qL, hLroute, hqL⟩ :=
    self_route (flow_answer reads_raise hn b U 0 u X)
  obtain ⟨csR, qR, hRroute, hqR⟩ :=
    self_route (flow_answer reads_raise hn b v 0 V Y)
  have hstep1 : Route n b u Y (Ioc u V) (csR ++ l_piece) X (d_k + qR) :=
    join_route huv hvV hRroute hsub
  have huV : u ≤ V := le_trans huv hvV
  have hstep2 : Route n b U Y (Ioc U V) ((csR ++ l_piece) ++ csL) X
      (qL + (d_k + qR)) :=
    join_route hUu huV hstep1 hLroute
  have hq_full : (qL + (d_k + qR)) ∈ weightsAt n b U V X Y := by
    exact ⟨_, hstep2⟩
  unfold penWinPred at hpen
  have hp := hpen X Y (qL + (d_k + qR)) hy hq_full
  have hqd : (d_k : ℝ) ≤ ((qL + (d_k + qR) : ℤ) : ℝ) := by
    have h1 : d_k ≤ qL + (d_k + qR) := by omega
    exact_mod_cast h1
  push_cast at hp hqd
  linarith

/-- Every modCutPos junction is the junction of an ordinary modOrdCut at some
r' in [s, r]. -/
lemma modCutPos_ordCut {n : Counts} {b : Marks} {s t : Time} {cs : List ℤ}
    {x y q p : ℤ} {r : Time} {e : Bool}
    (hmc : modCutPos n b s t cs x y q r e p) (hr : r ∈ Icc s t) :
    ∃ r' : Time, r' ∈ Icc s r ∧ modOrdCut n b s t cs x y q r' p := by
  cases e with
  | false => exact ⟨r, ⟨hr.1, le_rfl⟩, hmc⟩
  | true =>
      rcases modCutPos_true_cases hmc with ⟨hrs, ho⟩ | ⟨r₀, hs₀, hr₀r, hev⟩
      · subst r
        exact ⟨s, ⟨le_rfl, le_rfl⟩, ho⟩
      · exact ⟨r₀, ⟨hs₀, le_of_lt hr₀r⟩, hev r₀ le_rfl hr₀r hs₀⟩

/-- Same reduction with r' within real distance delta below r. -/
lemma modCutPos_near_ordCut {n : Counts} {b : Marks} {s t : Time} {cs : List ℤ}
    {x y q p : ℤ} {r : Time} {e : Bool}
    (hmc : modCutPos n b s t cs x y q r e p) (hr : r ∈ Icc s t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r' : Time, r' ∈ Icc s r ∧ 0 ≤ (r : ℝ) - (r' : ℝ) ∧
      (r : ℝ) - (r' : ℝ) ≤ δ ∧ modOrdCut n b s t cs x y q r' p := by
  cases e with
  | false =>
      exact ⟨r, ⟨hr.1, le_rfl⟩, by simp, by linarith, hmc⟩
  | true =>
      rcases modCutPos_true_cases hmc with ⟨hrs, ho⟩ | ⟨r₀, hs₀, hr₀r, hev⟩
      · subst r
        exact ⟨s, ⟨le_rfl, le_rfl⟩, by simp, by linarith, ho⟩
      · have hr₀rr : (r₀ : ℝ) < (r : ℝ) := by exact_mod_cast hr₀r
        have hcval_lt : max (r₀ : ℝ) ((r : ℝ) - δ) < (r : ℝ) :=
          max_lt_iff.mpr ⟨hr₀rr, by linarith⟩
        let c : Time := ⟨max (r₀ : ℝ) ((r : ℝ) - δ), by
          have h0 : (0 : ℝ) ≤ (r₀ : ℝ) := by positivity
          exact le_trans h0 (le_max_left _ _)⟩
        have hc_coe : (c : ℝ) = max (r₀ : ℝ) ((r : ℝ) - δ) := rfl
        have hcr : c < r := by
          have h1 : (c : ℝ) < (r : ℝ) := by rw [hc_coe]; exact hcval_lt
          exact_mod_cast h1
        have hr₀c : r₀ ≤ c := by
          have h1 : (r₀ : ℝ) ≤ (c : ℝ) := by
            rw [hc_coe]; exact le_max_left _ _
          exact_mod_cast h1
        obtain ⟨r', hcr', hrr'⟩ := exists_between hcr
        have hr₀r' : r₀ ≤ r' := le_trans hr₀c (le_of_lt hcr')
        have hsr' : s ≤ r' := le_trans hs₀ hr₀r'
        have hr'r : r' ≤ r := le_of_lt hrr'
        refine ⟨r', ⟨hsr', hr'r⟩, ?_, ?_, hev r' hr₀r' hrr' hsr'⟩
        · have h1 : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr'r
          linarith
        · have h1 : (c : ℝ) < (r' : ℝ) := by exact_mod_cast hcr'
          rw [hc_coe] at h1
          have h2 : (r : ℝ) - δ < (r' : ℝ) :=
            lt_of_le_of_lt (le_max_right _ _) h1
          linarith

end PhysicalModulus

end TetrominoDeposition.Cell
