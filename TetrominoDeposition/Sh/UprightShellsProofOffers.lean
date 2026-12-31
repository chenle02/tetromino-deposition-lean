/-
Le Chen. T:sh-order, I10g, P:sh-bar-count IV.2. Book, Chapter 20. Attainment in quarter
units and the ordinary comparison at an offer. Adapted from Shells.Variables, modules Extrema,
Replacement, Ordinary.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofPace

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.BarSwap

section Extrema

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

variable {v v₁ : ℝ} {q : History}

lemma empty_cut (p : History) (a : Layer) (v : ℝ) : (p.restrict a a).uprightCost v = 0 := by
  have h : p.steps.filter (fun z => decide (a < z.post ∧ z.post ≤ a)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z _
    simp only [decide_eq_true_eq]
    exact fun hz => hz.1.not_ge hz.2
  rw [History.restrict,h]
  simp [History.uprightCost, Sh.Upright.cost, Sh.Upright.pay, Bar.historyReward,History.duration]

def Optimal (X : AxisZ) (o : ZeroOption) (v : ℝ) (p : History) :=
  ∀ q : History, Endpoints X o p.first p.last p.start p.finish q → p.uprightCost v ≤ q.uprightCost v

lemma optimum_of_least {m : ℝ} (h : Sh.Upright.Swaps.Minimum (Endpoints X o a b x y) v m) :
    ∃ p, Endpoints X o a b x y p ∧ m = p.uprightCost v ∧ Optimal X o v p := by
  rcases h with ⟨p,⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩,hm,hq⟩
  exact ⟨p,⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩,hm.symm,fun q hr => hm.le.trans (hq q hr)⟩

/-- Multiplying by four recovers integral rewards at the fixed pair
of layers. The endpoint comparison has no initial offer. -/
lemma least_of_bound (hn : ∃ p, Endpoints X o a b x y p)
    (hl : ∀ p, Endpoints X o a b x y p → v₁ ≤ p.uprightCost v) :
    ∃ m : ℝ, Sh.Upright.Swaps.Minimum (Endpoints X o a b x y) v m := by
  let P : ℤ → Prop := fun z => ∃ p, Endpoints X o a b x y p ∧ z = Bar.historyReward p
  have hb : ∃ n, ∀ z : ℤ, P z → z ≤ n := by
    refine ⟨⌊4 * (v * (time b - time a) - v₁)⌋,?_⟩
    rintro z ⟨p,hp,rfl⟩
    have h := hl _ hp
    rw [History.uprightCost, Sh.Upright.cost, Sh.Upright.pay, History.duration,
      hp.1.2.2, hp.1.2.1] at h
    exact Int.le_floor.mpr (by linarith)
  obtain ⟨q,hq⟩ := hn
  obtain ⟨_,⟨p,hp,rfl⟩,h⟩ := Int.exists_greatest_of_bdd hb ⟨_,q,hq,rfl⟩
  refine ⟨_,p,hp,rfl,?_⟩
  intro r hr
  simp only [Sh.Upright.cost, Sh.Upright.pay, History.duration, hp.1.2.2, hp.1.2.1,
    hr.1.2.1, hr.1.2.2]
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (Int.cast_le.mpr (h _ ⟨r,hr,rfl⟩)) (by norm_num)) _

end Extrema

section Replacement

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

variable {l g r q : History} {e : Layer} {v s : ℝ} {z : ℤ}

lemma paste (hc : Cutting X)
    (hl : Endpoints X o a b i x l) (hg : Endpoints X o b d x y g)
    (hr : Endpoints X o d e y z r) (v : ℝ) :
    ∃ q, Endpoints X o a e i z q ∧ q.uprightCost v = l.uprightCost v + g.uprightCost v + r.uprightCost v := by
  have hmid := join_endpoints hc hl hg
  exact ⟨_,join_endpoints hc hmid hr,
    (cost_join v (hmid.1.2.2.trans hr.1.2.1.symm)).trans
    (congrArg (· + r.uprightCost v) (cost_join v (hl.1.2.2.trans hg.1.2.1.symm)))⟩

/-- The option and the layers can depend on the comparison. Their
times, and both sites, must be the same as on the segment under test. -/
def Comparison (X : AxisZ) (v s : ℝ) (p : History) : Prop :=
  ∃ (o : ZeroOption) (a b : Layer), IsLayer o a ∧ IsLayer o b ∧
    time a = time p.first ∧ time b = time p.last ∧
    ∀ q, Endpoints X o a b p.start p.finish q → p.uprightCost v ≤ q.uprightCost v + s

lemma Optimal.piece (h : Optimal X o v p) (hc : Cutting X) (hp : p.Valid X o)
    (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) :
    Comparison X v 0 (p.restrict a b) := by
  refine ⟨o,a,b,ha.1,hb.1,rfl,rfl,?_⟩
  intro q hq
  have hl := cut_endpoints hc hp (on_first hp) ha ha.2.1
  rw [at_first hp] at hl
  have hr := cut_endpoints hc hp hb (on_last hp) hb.2.2
  rw [(cut_endpoints hc hp ha hb hab).2.2] at hq
  obtain ⟨w,hw,he⟩ := paste hc hl hq hr v
  have hh := h w hw
  rw [he,cost_three hc hp ha hb hab] at hh
  linarith

lemma Frame.efficient (f : Frame D j X T A) (sm : SlowEnough D T A)
    (hp : p.Valid X o) (t : Fits p T (A^D.N*T)) (box : Framed D T A o p)
    (len : p.duration = T) (pace : Paced D T A p)
    (test : Comparison X D.v s p) (slack : s ≤ A^3*D.S.B T) : Efficient D T A p := by
  obtain ⟨o',a,b,ha,hb,ta,tb,h⟩ := test
  have hlen : elapsed a b = T := by rw [elapsed,tb,ta]; exact len
  obtain ⟨q,hq,hq'⟩ := f.small_conn sm ha hb (t.1.trans ta.ge) (tb.le.trans t.2.1)
    hlen (box_first hp box) (box_finish hp box)
    (le_trans pace (mul_le_mul_of_nonneg_right (f.A_power (by decide : 4 ≤ 5)) f.hW.le))
  rw [Efficient,PriceAt,len]
  unfold displacement
  linarith only [h _ hq,hq',slack]

end Replacement

section Ordinary

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

lemma preserve_exterior (hc : Cutting X) (hp : p.Valid X o)
    (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b)
    (h : a = b ∨ Passive a b) (v : ℝ) :
    ∃ w, Endpoints X none (ordinary a) (ordinary b) (p.site a) (p.site b) w ∧
      w.uprightCost v = (p.restrict a b).uprightCost v := by
  rcases h with rfl|h
  · exact ⟨_,identity_valid X (ordinary_layer ha.1) _,by
      rw [empty_cut];simp [History.uprightCost, Sh.Upright.cost, Sh.Upright.pay, Bar.historyReward,History.duration,idle]⟩
  rw [ordinary,ite_eq_right (h.sub le_rfl hab).not_between,
    ordinary,ite_eq_right (h.sub hab le_rfl).not_between]
  exact ⟨_,h.endpoints (cut_endpoints hc hp ha hb hab) none,rfl⟩

variable {m : ℕ} {site : Fin m → ℤ} {offer : Fin m → ℝ}

def Offered (X : AxisZ) (o : ZeroOption) (v s : ℝ) (p : History) :=
  p.Valid X o ∧ ∀ q : History, q.Across X none (ordinary p.first) (ordinary p.last) →
    q.start = p.start → p.uprightCost v ≤ q.uprightCost v + s

lemma Competes.offered (h : Sh.Upright.Swaps.Competes X o (Free site offer) B p) (v : ℝ)
    (bound : ∀ k, nearSite R (site k)) : Offered X o v B p ∧ nearSite R p.start := by
  rcases h with ⟨hp,w,s,hw,⟨r,⟨l,t,⟨k,hk,hk'⟩,ht,he⟩,hs⟩,hslack⟩
  refine ⟨⟨hp,?_⟩,hk ▸ bound k⟩
  intro q hq hstart
  have hx : Sh.Upright.scored (Free site offer) q (r + Sh.Upright.pay q) :=
    ⟨r,⟨l,t,⟨k,hk.trans hstart.symm,hk'⟩,ht,he⟩,rfl⟩
  have h' : r + Sh.Upright.pay q ≤ w := hw.2 ⟨q,hq,hx⟩
  have hd : q.duration = p.duration := by
    rw [History.duration,hq.2.2,hq.2.1,ordinary_time,ordinary_time];rfl
  simp only [History.uprightCost, Sh.Upright.cost, hd]
  linarith only [h',hslack,hs]

/-- All of the permitted difference between the two scores can
be charged to any one subinterval that contains the change at zero. -/
lemma Offered.piece {v s : ℝ} (h : Offered X o v s p) (hc : Cutting X)
    (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b)
    (hl : p.first = a ∨ a ≤ before 0) (hr : b = p.last ∨ after 0 ≤ b) :
    Comparison X v s (p.restrict a b) := by
  have hp := h.1
  refine ⟨none,ordinary a,ordinary b,ordinary_layer ha.1,ordinary_layer hb.1,
    ordinary_time _,ordinary_time _,?_⟩
  intro q hq
  obtain ⟨l,he,hl'⟩ := preserve_exterior hc hp (on_first hp) ha ha.2.1
    (hl.imp_right Or.inl) v
  obtain ⟨r,hf,hr'⟩ := preserve_exterior hc hp hb (on_last hp) hb.2.2
    (hr.imp_right Or.inr) v
  rw [(cut_endpoints hc hp ha hb hab).2.2] at hq
  obtain ⟨w,hw,hw'⟩ := paste hc he hq hf v
  have g := h.2 w hw.1 (hw.2.1.trans (at_first hp))
  rw [hw',hl',hr',cost_three hc hp ha hb hab] at g
  linarith

end Ordinary

end TetrominoDeposition.Shells.Variables.BarSwap
