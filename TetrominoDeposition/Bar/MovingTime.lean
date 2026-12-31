/-
Le Chen. Passages up to and from a moving time, read jointly from the clocks and the time.
The clocks are good on a set `G` that need not be measurable, so every event is read by a
measurable set that agrees with it on `G` (`RelMeas`), as in the one-cell files
Exchange/PriceIdentity/{RelRWbMeas,RelWbBasic,RelPosMeas}.lean, whose combinators do not see the
model and are used here. The passages from and to a time are for any marks; the passage up to
just before a time is for edge-first contact. A moving time is replaced by the dyadic times just
above it, or just below it.
-/
module

public import TetrominoDeposition.Bar.SampleMeas
public import TetrominoDeposition.Bar.RingStep
public import TetrominoDeposition.Exchange.PriceIdentity.RelJumpModels

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Exchange.PriceTable (gridTime gridRaw)
open Speed.AffineTails (ringTimesSet ringTimesSet_finite)
open Exchange.PriceIdentity (RelMeas RWbMeas relMeas_of_set relMeas_ex relMeas_all relMeas_const)

universe u

/-! ### Dyadic times near a time -/

section Grid

variable {n : Counts} {m : Marks} {r s t : Time} {x y : ℤ}

/-- The dyadic time just below. -/
def gridBelow (k : ℕ) (r : ℝ) : Time :=
  Real.toNNReal (((⌈r * (2:ℝ) ^ k⌉ : ℤ) - 1 : ℝ) / (2:ℝ) ^ k)

lemma grid_above (r : Time) (k : ℕ) : r ≤ gridTime k r := by
  have h := Real.toNNReal_le_toNNReal (Exchange.PriceTable.gridRaw_bounds (m := k) r.coe_nonneg).1
  rwa [Real.toNNReal_coe] at h

lemma grid_above_near (r : Time) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ((gridTime k r : Time) : ℝ) < r + δ := by
  filter_upwards [(Exchange.PriceTable.gridRaw_tendsto r.coe_nonneg).eventually
    (Iio_mem_nhds (by linarith : (r:ℝ) < r + δ))] with k hk
  change ((Real.toNNReal (gridRaw k r) : Time) : ℝ) < _
  rwa [Real.coe_toNNReal _ (Exchange.PriceTable.gridRaw_nonneg r.coe_nonneg)]

lemma grid_below (hr : 0 < r) (k : ℕ) : gridBelow k r < r := by
  have hp : (0:ℝ) < 2 ^ k := by positivity
  rw [← Real.toNNReal_coe (r := r)]
  refine (Real.toNNReal_lt_toNNReal_iff (NNReal.coe_pos.2 hr)).2 ?_
  rw [Real.toNNReal_coe]
  rw [div_lt_iff₀ hp]
  linarith [Int.ceil_lt_add_one ((r:ℝ) * 2 ^ k)]

lemma grid_below_near (hs : s < r) : ∀ᶠ k : ℕ in atTop, s < gridBelow k r := by
  have h := (Exchange.PriceTable.gridRaw_tendsto r.coe_nonneg).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
  rw [sub_zero] at h
  filter_upwards [h.eventually (Ioi_mem_nhds (NNReal.coe_lt_coe.2 hs))] with k hk
  refine Real.lt_toNNReal_iff_coe_lt.2 (lt_of_lt_of_eq hk ?_)
  change ((⌈(r:ℝ) * 2 ^ k⌉ : ℤ) : ℝ) / 2 ^ k - (1/2 : ℝ) ^ k = _
  rw [div_pow, one_pow, sub_div]

/-- No ring of `y` just after a time. -/
lemma exists_gap (hn : good n) (r t : Time) (y : ℤ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ ringTimesSet n t ({y} : Finset ℤ), (r:ℝ) < v → r + δ ≤ v := by
  have hf := ringTimesSet_finite (n := n) (t := t) (J := ({y} : Finset ℤ)) hn.1
  obtain ⟨δ, h0, h⟩ := Exchange.PriceTable.finset_gap hf.toFinset (r:ℝ)
  exact ⟨δ, h0, fun v hv => h v (hf.mem_toFinset.2 hv)⟩

lemma passage_from_grid (hn : good n) (r hor : Time) (x y : ℤ) :
    ∀ᶠ k : ℕ in atTop, passage n m (gridTime k r) hor x y = passage n m r hor x y := by
  rcases le_or_gt hor r with h | h
  · refine .of_forall fun k => ?_
    rw [Exchange.PriceTable.passage_le h, Exchange.PriceTable.passage_le (h.trans (grid_above r k))]
  · obtain ⟨δ, h0, hδ⟩ := exists_gap hn r hor y
    have h1 : (0:ℝ) < hor - r := sub_pos.2 (NNReal.coe_lt_coe.2 h)
    filter_upwards [grid_above_near r (lt_min h0 h1)] with k hk
    have h2 : ((gridTime k r : Time) : ℝ) ≤ hor := by linarith [min_le_right δ ((hor:ℝ) - r)]
    have e := Exchange.PriceTable.passage_eq_all_of_no_ring_good (n := n) (b := m) (t := hor)
      (J := {y}) (u1 := r) (u2 := gridTime k r) hn r.coe_nonneg
      (NNReal.coe_le_coe.2 (grid_above r k)) h2
      (fun v hv h' => by linarith [hδ v hv h'.1, min_le_left δ ((hor:ℝ) - r)])
      x y (Finset.mem_singleton_self y)
    rw [Real.toNNReal_coe, Real.toNNReal_coe] at e
    exact e.symm

lemma passage_to_grid (hn : good n) (hs : s ≤ r) (x y : ℤ) :
    ∀ᶠ k : ℕ in atTop, passage n m s (gridTime k r) x y = passage n m s r x y := by
  obtain ⟨δ, h0, hδ⟩ := exists_gap hn r (r+1) y
  filter_upwards [grid_above_near r (lt_min h0 one_pos)] with k hk
  have h2 : gridTime k r ≤ r + 1 :=
    NNReal.coe_le_coe.1 (by push_cast; linarith [min_le_right δ 1])
  exact (Exchange.PriceTable.passage_eq_right_end_good (n := n) (b := m) (s := r+1)
    (J := {y}) hn hs (grid_above r k) h2
    (fun v hv h' => by linarith [hδ v hv h'.1, min_le_left δ 1])
    x y (Finset.mem_singleton_self y)).symm

/-- Up to just before `r` the open passage is the one up to a dyadic time just below. -/
lemma passOpen_grid (hn : good n) (hr : 0 < r) (x y : ℤ) :
    ∀ᶠ k : ℕ in atTop, passage n edgeMarks 0 (gridBelow k r) x y = passOpen n 0 r x y := by
  obtain ⟨s₀, h0, h⟩ := Exchange.PriceIdentity.exists_low_avoiding_finset hn.1 hr {y}
  filter_upwards [grid_below_near h0] with k hk
  have hw : weightsAt n edgeMarks 0 (gridBelow k r) x y =
      {q | ∃ cs, Route n edgeMarks 0 y (Ioo 0 r) cs x q} := by
    refine Set.ext fun q => exists_congr fun cs => edge_window fun v hv => ?_
    exact ⟨fun h' => ⟨h'.1, h'.2.trans_lt (grid_below hr k)⟩, fun h' => ⟨h'.1, not_lt.1 fun h3 =>
      h v (hk.trans h3) h'.2 y (Finset.mem_singleton_self y) hv⟩⟩
  unfold passOpen passage
  rw [hw]
  rfl

end Grid

/-! ### Values read on a set -/

section Read

variable {X : Type u} [MeasurableSpace X] {G : Set X} {N : X → Counts} {M : X → Marks}
  {R : X → Time} {f g : X → WithBot ℤ}

/-- Each value of `f` is an event that a measurable set reads on `G`. -/
def Reads (G : Set X) (f : X → WithBot ℤ) : Prop := ∀ v, RelMeas G fun x => f x = v

lemma reads_of_int (h : ∀ q : ℤ, RelMeas G fun x => f x = (q : WithBot ℤ)) : Reads G f := by
  intro v
  cases v with
  | coe q => exact h q
  | bot =>
    refine (relMeas_all fun q => (h q).not).congr fun x _ => ?_
    exact ⟨fun h' => by_contra fun h0 =>
      let ⟨q, hq⟩ := WithBot.ne_bot_iff_exists.1 h0; h' q hq.symm,
      fun h' q hq => WithBot.coe_ne_bot (hq.symm.trans h')⟩

lemma reads_lim {f : ℕ → X → WithBot ℤ} (hf : ∀ k, Reads G (f k))
    (h : ∀ x ∈ G, ∀ᶠ k in atTop, f k x = g x) : Reads G g := by
  intro v
  refine (relMeas_ex fun K : ℕ => relMeas_all fun k : ℕ =>
    (relMeas_const (K ≤ k)).imp (hf k v)).congr fun x hx => ?_
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h x hx)
  exact ⟨fun ⟨K', h'⟩ => (hK _ (le_max_left K K')).symm.trans (h' _ (le_max_right _ _)),
    fun h' => ⟨K, fun k hk => (hK k hk).trans h'⟩⟩

lemma reads_at {f : ℤ → X → WithBot ℤ} {c : X → ℤ} (hc : Measurable c)
    (hf : ∀ j, Reads G (f j)) : Reads G fun x => f (c x) x := by
  intro v
  refine (relMeas_ex fun j : ℤ =>
    (relMeas_of_set G (hc (measurableSet_singleton j))).and (hf j v)).congr fun x _ => ?_
  exact ⟨fun ⟨j, hj, h⟩ => by rwa [← (show c x = j from hj)] at h, fun h => ⟨c x, rfl, h⟩⟩

lemma reads_passage (hN : Measurable N) (hM : Measurable M) (hg : ∀ ω ∈ G, good (N ω))
    (s t : Time) (x y : ℤ) : Reads G fun ω => passage (N ω) (M ω) s t x y := by
  rcases le_or_gt s t with hst | hst
  · obtain ⟨U, hC, hU⟩ := passageComposition
    have hUm (h : Profile ℝ) : Measurable fun ω => U (N ω) (M ω) s h t y := by
      obtain ⟨read, hr, he⟩ := hC s t y
      have hp : Measurable fun ω => (stopped (N ω) (M ω) t, h) :=
        ((Exchange.PriceTable.stopped_meas t).comp (hN.prodMk hM)).prodMk measurable_const
      have e : (fun ω => U (N ω) (M ω) s h t y) = read ∘ fun ω => (stopped (N ω) (M ω) t, h) :=
        funext fun ω => he _ _ _
      exact e ▸ hr.comp hp
    refine reads_of_int fun q => (relMeas_ex fun K : ℕ => relMeas_all fun k : ℕ =>
      (relMeas_const (K ≤ k)).imp (relMeas_of_set G ((hUm (fun z : ℤ =>
        if z = x then (0:ℝ) else -(k : ℝ))) (measurableSet_singleton (q:ℝ))))).congr
      fun ω hω => ?_
    have h := (hU (N ω) (hg ω hω) (M ω)).2 s t hst y
    exact ⟨Exchange.PriceTable.passage_eq_of_U_ev (hg ω hω) hst h.2.2.2.1 h.1,
      Exchange.PriceTable.U_ev_of_passage (hg ω hω) hst h.2.2.2.1 h.1⟩
  · intro v
    simp only [Exchange.PriceTable.passage_lt hst]
    exact relMeas_const _

lemma ceil_meas (hR : Measurable R) (k : ℕ) : Measurable fun x => ⌈(R x : ℝ) * (2:ℝ) ^ k⌉ :=
  (Exchange.PriceTable.ceil_mul_meas k).comp (measurable_coe_nnreal_real.comp hR)

lemma reads_from (hN : Measurable N) (hM : Measurable M) (hR : Measurable R)
    (hg : ∀ ω ∈ G, good (N ω)) (hor : Time) (x y : ℤ) :
    Reads G fun ω => passage (N ω) (M ω) (R ω) hor x y :=
  reads_lim (fun k => reads_at (ceil_meas hR k) fun j =>
      reads_passage hN hM hg (Real.toNNReal ((j:ℝ) / 2 ^ k)) hor x y)
    fun ω hω => passage_from_grid (hg ω hω) (R ω) hor x y

lemma reads_to (hN : Measurable N) (hM : Measurable M) (hR : Measurable R)
    (hg : ∀ ω ∈ G, good (N ω)) (x y : ℤ) :
    Reads G fun ω => passage (N ω) (M ω) 0 (R ω) x y :=
  reads_lim (fun k => reads_at (ceil_meas hR k) fun j =>
      reads_passage hN hM hg 0 (Real.toNNReal ((j:ℝ) / 2 ^ k)) x y)
    fun ω hω => passage_to_grid (hg ω hω) zero_le x y

lemma reads_open (hN : Measurable N) (hR : Measurable R)
    (hg : ∀ ω ∈ G, good (N ω) ∧ 0 < R ω) (x y : ℤ) :
    Reads G fun ω => passOpen (N ω) 0 (R ω) x y :=
  reads_lim (fun k => reads_at (ceil_meas hR k) fun j =>
      reads_passage hN measurable_const (fun ω h => (hg ω h).1) 0
        (Real.toNNReal (((j:ℝ) - 1) / 2 ^ k)) x y)
    fun ω hω => passOpen_grid (hg ω hω).1 (hg ω hω).2 x y

/-! ### Models of the scores -/

lemma modelOf (hf : Reads G f) :
    Nonempty (RWbMeas G fun x => Option.map (fun q : ℤ => (q : ℝ)) (f x)) :=
  RWbMeas.rwbOfDisc hf

lemma modelBest {f : X → ℤ → WithBot ℤ} (hf : ∀ y, Reads G fun x => f x y) :
    Nonempty (RWbMeas G fun x => sSup (range fun y => Option.map (fun q : ℤ => (q : ℝ)) (f x y))) :=
  (RWbMeas.rwbOfDisc (RWbMeas.bestRel hf)).map fun w => w.congr fun x _ =>
    (Exchange.PriceTable.DoubleRing.best_eq (f x)).symm

lemma relEq {F H : X → WithBot ℝ} (hF : RWbMeas G F) (hH : RWbMeas G H) :
    RelMeas G fun x => F x = H x :=
  ((hF.leRel hH).and (hH.leRel hF)).congr fun _ _ => le_antisymm_iff.symm

lemma model_hMax (hN : Measurable N) (hM : Measurable M) (hR : Measurable R)
    (hg : ∀ ω ∈ G, good (N ω)) (y : ℤ) :
    Nonempty (RWbMeas G fun ω => hMax (N ω) (M ω) (R ω) y) :=
  modelBest fun x => reads_to hN hM hR hg x y

lemma model_hOpen (hN : Measurable N) (hR : Measurable R)
    (hg : ∀ ω ∈ G, good (N ω) ∧ 0 < R ω) (y : ℤ) :
    Nonempty (RWbMeas G fun ω => hOpen (N ω) (R ω) y) :=
  modelBest fun x => reads_open hN hR hg x y

lemma model_dA (hN : Measurable N) (hM : Measurable M) (hR : Measurable R)
    (hg : ∀ ω ∈ G, good (N ω)) (hor : Time) (l : Ordered.Offers) (y : ℤ) :
    Nonempty (RWbMeas G fun ω => dA (N ω) (M ω) (R ω) hor l y) :=
  RWbMeas.finSupW Finset.univ fun k : Fin l.size =>
    (RWbMeas.constW (l.offer k)).addW (modelOf (reads_from hN hM hR hg hor y (l.site k))).some

lemma model_dJ (hN : Measurable N) (hM : Measurable M) (hR : Measurable R)
    (hg : ∀ ω ∈ G, good (N ω)) (hor : Time) (l : Ordered.Offers) (y : ℤ) :
    Nonempty (RWbMeas G fun ω => dJ (N ω) (M ω) (R ω) hor l y) :=
  modelOf (reads_from hN hM hR hg hor y l.j)

/-! ### The rightmost winners at a moving time -/

lemma reads_winners (hN : Measurable N) (hM : Measurable M) (hR : Measurable R)
    (hg : ∀ ω ∈ G, good (N ω)) (hor : Time) (l : Ordered.Offers) (z : ℤ) :
    (RelMeas G fun ω => posA (N ω) (M ω) hor l (R ω) = z) ∧
      RelMeas G fun ω => posJ (N ω) (M ω) hor l (R ω) = z := by
  have hh (i : ℤ) : Nonempty (RWbMeas G fun ω => hMax (N ω) (M ω) hor i) :=
    model_hMax hN hM measurable_const hg i
  have p1 (x w : ℤ) := (modelOf (reads_to hN hM hR hg x w)).some
  have p2 (w i : ℤ) := (modelOf (reads_from hN hM hR hg hor w i)).some
  constructor
  · refine Exchange.PriceIdentity.rel_sup_value
      (fun w => relMeas_ex fun k => relMeas_ex fun x => ?_) z
    exact relEq (((RWbMeas.constW (l.offer k)).addW (p1 x w)).addW (p2 w (l.site k)))
      (RWbMeas.finSupW Finset.univ fun i : Fin l.size =>
        (RWbMeas.constW (l.offer i)).addW (hh (l.site i)).some).some
  · refine Exchange.PriceIdentity.rel_sup_value (fun w => relMeas_ex fun x => ?_) z
    exact relEq ((p1 x w).addW (p2 w l.j)) (hh l.j).some

end Read

end TetrominoDeposition.Bar
