/-
Le Chen. Square IV.2. A shorter interval retaining the visit. The two exterior pieces are read
as ordinary decisions when testing a replacement. Book, Chapters 16 and 20. Adapted from
Shells.Variables, FastPrice, Contract, InsideCone, Construction, Replacement, Ordinary, Child,
Track, Descent.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Range

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.Square

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

/-- The slack B(r), when present, is included in the second error unit. -/
def Efficient (D : Setup) (T A : ℝ) (p : History) :=
  p.anchorCost D.v ≤ (1+D.ε)*PriceAt D p + 2*(A^3*D.S.B T)

namespace Frame
variable (f : Frame D j X T A)
include f

lemma slow_speed {x : ℝ} (h : SlowEnough D T A) (hx : |x| ≤ A^6*D.S.W T) :
    |x| ≤ D.q*T ∧ |x/T| ≤ D.F.δ := by
  have h1 := hx.trans h
  rw [abs_div,abs_of_pos f.ht0,div_le_iff₀ f.ht0]
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) f.ht0.le),
    h1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) f.ht0.le)⟩

lemma fast_price (hp : p.Valid X o) (t : Fits p T (A^D.N*T))
    (bx : Framed D T A o p) (length : p.duration = T)
    (eff : Efficient D T A p) (pace : Paced D T A p) (small : SlowEnough D T A)
    (ha : p.On o a) (hb : p.On o b) (h : D.J * elapsed a b = T)
    (hw : D.B₀ * |displacement p / p.duration| ≤ |jump p a b / elapsed a b|) :
    D.F.Φ (elapsed a b) (jump p a b) ≤ 20*(A^3*D.S.B T) := by
  have hh : 0 < elapsed a b := pos_of_mul_pos_right (h.trans_gt f.ht0) D.J_pos.le
  have hab := (earlier (a:=a) (b:=b) (sub_pos.mp hh)).le
  have hv : |displacement p / p.duration| ≤ D.F.δ := by
    rw [length]
    exact (f.slow_speed small (le_trans pace (mul_le_mul_of_nonneg_right
      (f.A_power (by decide : 4 ≤ 6)) f.hW.le))).2
  refine fast_algebra D (D.shape.nonneg _ _ hh.le)
    (compare_speed D hh (h.trans length.symm) hw) (curvature D hp ha hb hh hv hw) ?_
  have hl := f.slice hp t bx (on_first hp) ha ha.2.1
  have hm := f.slice hp t bx ha hb hab
  have hr := f.slice hp t bx hb (on_last hp) hb.2.2
  unfold fare at hl hm hr
  unfold Efficient PriceAt at eff
  rw [cost_three f.cut hp ha hb hab] at eff
  linarith only [hl,hm,hr,eff]

end Frame

end

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

/-- A step is tied to the actual duration, without rounding the
number of steps in advance. -/
structure Step (D : Setup) (j : ℕ) (X : AxisZ) (o : ZeroOption)
    (T A : ℝ) (p : History) : Prop extends Frame D j X T A where
  small : SlowEnough D T A
  far : 2+40*D.F.C*D.J ≤ A
  valid : p.Valid X o
  fit : Fits p T (A^D.N*T)
  box : Framed D T A o p
  length : p.duration = T
  eff : Efficient D T A p
  pace : Paced D T A p

namespace Step
variable (f : Step D j X o T A p)
include f

lemma contract (ha : p.On o a) (hb : p.On o b)
    (h : D.J*elapsed a b = T) (hL : D.L ≤ elapsed a b) :
    |jump p a b| ≤ A^4/2 * D.S.W (elapsed a b) := by
  rcases le_total (D.B₀ * |displacement p / p.duration|) |jump p a b / elapsed a b| with hw|hw
  · exact fast_case D hL h f.hA1 f.far
      (f.fast_price f.valid f.fit f.box f.length f.eff f.pace f.small ha hb h hw)
  · rw [f.length] at hw
    exact slow_case D hL h f.pace hw

lemma paced_sub (ha : p.On o a) (hb : p.On o b)
    (h : D.J*elapsed a b = T) (hL : D.L ≤ elapsed a b) (hB : A^4 ≤ 2*B^4) :
    Paced D (elapsed a b) B (p.restrict a b) := by
  have hab := (earlier (a:=a) (b:=b) (sub_pos.mp (zero_lt_one.trans_le (D.unit.trans hL)))).le
  have he : (p.restrict a b).finish = p.site b := cut_site f.cut f.valid ha hb
    ⟨hab,le_rfl⟩
  rw [Paced,displacement,he]
  exact (f.contract ha hb h hL).trans (mul_le_mul_of_nonneg_right
    (by linarith : A^4/2 ≤ B^4) (D.phys.W_pos (zero_lt_one.trans_le (D.unit.trans hL))).le)

end Step

end

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

namespace Frame
variable (f : Frame D j X T A)
include f

lemma rate_pow {l : ℕ} (hl : l ≤ D.k) :
    A^l * D.S.B T ≤ A^D.k * D.S.B T :=
  mul_le_mul_of_nonneg_right (f.A_ex hl) f.hB.le

lemma small_error (sm : SlowEnough D T A) : 2*(A^3 * D.S.B T) ≤ D.q*T := by
  have hb : D.S.B T ≤ D.S.W T := by
    change D.S.B T ≤ D.S.B T ^ 2
    nlinarith [f.hB1]
  have h23 : 2*A^3 ≤ A^6 := by
    have ht : 2*A^3 ≤ A^4 := by
      rw [pow_succ A 3,mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [f.hA8]) (pow_nonneg f.hA0.le _)
    exact ht.trans (f.A_power (by decide))
  rw [← mul_assoc]
  exact (mul_le_mul h23 hb f.hB.le (pow_nonneg f.hA0.le 6)).trans
    (le_trans sm (mul_le_mul_of_nonneg_right (min_le_left _ _) f.ht0.le))

lemma cheap_power :
    2*D.F.C*(A^6)^D.F.m + 2*A^3 ≤ A^D.k := by
  have h1 : 2*D.F.C+2 ≤ A := by linarith [f.margin,D.C_pos]
  have h2 : A^3 ≤ A^(6*D.F.m) :=
    f.A_power (by have := D.shape.m_ge; omega)
  rw [← pow_mul]
  have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg f.hA0.le (6*D.F.m))
  have h4 := f.A_power (show 6*D.F.m + 1 ≤ D.k by unfold Setup.k expense; omega)
  rw [pow_succ A (6*D.F.m)] at h4
  linarith only [h2,h3,h4]

lemma cone_poly (sm : SlowEnough D T A) {z : ℝ} (hz : |z| ≤ A^5*D.S.W T) :
    |z| ≤ D.q*T ∧
    (1+D.ε)*D.F.Φ T z + 2*(A^3*D.S.B T) ≤ A^D.k*D.S.B T := by
  have hq := (f.slow_speed sm (hz.trans (mul_le_mul_of_nonneg_right
    (f.A_power (by decide : 5 ≤ 6)) f.hW.le))).1
  refine ⟨hq,?_⟩
  have hq' : D.q ≤ D.F.q := by linarith [cap_small D.shape,D.q_pos]
  have hc := D.poly T f.ht z (hq.trans (mul_le_mul_of_nonneg_right hq' f.ht0.le))
  have h1 : 1 + |z| / D.S.W T ≤ A^6 := by
    have h2 := mul_le_mul_of_nonneg_right f.hA8 (pow_nonneg f.hA0.le 5)
    rw [pow_succ A 5]
    linarith [f.A_one 5,(div_le_iff₀ f.hW).mpr hz]
  have h4 := D.shape.nonneg _ z f.ht0.le
  have h3 := pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (abs_nonneg z) f.hW.le))
    h1 D.F.m
  linarith only [hc,h4,mul_le_mul_of_nonneg_left h3 (mul_nonneg D.C_pos.le f.hB.le),
    mul_le_mul_of_nonneg_right f.cheap_power f.hB.le,mul_le_mul_of_nonneg_right D.half h4]

lemma limited (sm : SlowEnough D T A) (pace : Paced D T A p)
    (len : p.duration = T) (he : Efficient D T A p) : Limited D T A p := by
  unfold Efficient PriceAt at he
  rw [len] at he
  exact he.trans (f.cone_poly sm (le_trans pace (mul_le_mul_of_nonneg_right
    (f.A_power (by decide : 4 ≤ 5)) f.hW.le))).2

end Frame

end

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

namespace Frame
variable (f : Frame D j X T A)
include f

lemma small_conn (sm : SlowEnough D T A)
    (ha : IsLayer o a) (hb : IsLayer o b) (hl : - (A^D.N*T) ≤ time a)
    (hr : time b ≤ A^D.N*T) (he : elapsed a b = T)
    (hx : nearSite (A^D.N*D.S.W T) x) (hy : nearSite (A^D.N*D.S.W T) y)
    (hz : |(y:ℝ)-x| ≤ A^5*D.S.W T) :
    ∃ q, Endpoints X o a b x y q ∧
      q.anchorCost D.v ≤ (1+D.ε)*D.F.Φ T ((y:ℝ)-x) + A^3*D.S.B T := by
  obtain ⟨h1,h2⟩ := f.cone_poly sm hz
  refine f.act.upper T A f.ht f.la f.c (f.small_error sm) o a b ha hb hl hr he x y hx hy h1 ?_
  have h3 := mul_le_mul_of_nonneg_right
    (f.A_power ((Nat.le_add_right _ 2).trans D.gap)) f.hB.le
  have h4 := mul_nonneg (pow_nonneg f.hA0.le 3) f.hB.le
  linarith only [h2,h3,h4,mul_nonneg D.tol.le (D.shape.nonneg T ((y:ℝ)-x) f.ht0.le)]

lemma affordable (sm : SlowEnough D T A)
    (ha : IsLayer o a) (hb : IsLayer o b) (hl : -(A^D.N*T) ≤ time a)
    (hr : time b ≤ A^D.N*T) (he : elapsed a b = T)
    (hx : nearSite (A^D.N*D.S.W T) x) (hy : nearSite (A^D.N*D.S.W T) y)
    (hz : |(y:ℝ)-x| ≤ A^5*D.S.W T) :
    ∃ q, Endpoints X o a b x y q ∧ Limited D T A q := by
  obtain ⟨q,hq,hp⟩ := f.small_conn sm ha hb hl hr he hx hy hz
  refine ⟨q,hq,le_trans hp ?_⟩
  linarith only [(f.cone_poly sm hz).2,mul_nonneg (pow_nonneg f.hA0.le 3) f.hB.le]

lemma same_site (sm : SlowEnough D T A)
    (ha : IsLayer o a) (hb : IsLayer o b) (hl : -(A^D.N*T) ≤ time a)
    (hr : time b ≤ A^D.N*T) (he : elapsed a b = T)
    (hx : nearSite (A^D.N*D.S.W T) x) :
    ∃ q, Endpoints X o a b x x q ∧ q.anchorCost D.v ≤ A^3*D.S.B T := by
  have hz : |(x:ℝ)-x| ≤ A^5*D.S.W T := by
    rw [sub_self,abs_zero]
    exact mul_nonneg (pow_nonneg f.hA0.le _) f.hW.le
  obtain ⟨q,hq,hp⟩ := f.small_conn sm ha hb hl hr he hx hx hz
  rw [sub_self,D.shape.at_origin f.ht0.le,mul_zero,zero_add] at hp
  exact ⟨q,hq,hp⟩

lemma weak_pace (t : Fits p T (A^D.N*T)) (hp : p.Valid X o)
    (bx : Framed D T A o p) (len : p.duration = T)
    (h : p.anchorCost D.v ≤ 2*(A^3*D.S.B T)) : Paced D T A p := by
  have h1 := f.lower o p hp t.1 t.2.1 t.2.2 bx
  rw [len] at h1
  have h2 := mul_le_of_le_one_right (mul_nonneg (pow_nonneg f.hA0.le 3) f.hB.le)
    (toll_one f.ht1 D.phys.decay_pos le_rfl)
  have h3 := half_price D.shape D.half f.ht0.le ((sub_le_sub_left h2 _).trans h1)
  change D.F.Φ T (displacement p) ≤ _ at h3
  have h4 : D.F.Φ T (displacement p) ≤ 6*A^3*D.S.B T := by linarith only [h3,h]
  apply ((D.linear T f.ht).disp D.phys D.shape f.ht0 f.ht0.le le_rfl h4).trans
  apply mul_le_mul_of_nonneg_right _ f.hW.le
  rw [pow_succ A 3]
  have ht : 1+6*D.F.C ≤ A := by linarith [f.margin,D.C_pos]
  linarith only [f.A_one 3,mul_le_mul_of_nonneg_right ht (pow_nonneg f.hA0.le 3)]

end Frame

end

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

variable {l g r q : History} {e : Layer} {v s : ℝ} {z : ℤ}

lemma paste (hc : Cutting X)
    (hl : Endpoints X o a b i x l) (hg : Endpoints X o b d x y g)
    (hr : Endpoints X o d e y z r) (v : ℝ) :
    ∃ q, Endpoints X o a e i z q ∧ q.anchorCost v = l.anchorCost v + g.anchorCost v + r.anchorCost v := by
  have hmid := join_endpoints hc hl hg
  exact ⟨_,join_endpoints hc hmid hr,
    (cost_join v (hmid.1.2.2.trans hr.1.2.1.symm)).trans
    (congrArg (· + r.anchorCost v) (cost_join v (hl.1.2.2.trans hg.1.2.1.symm)))⟩

/-- The option and the layers can depend on the comparison. Their
times, and both sites, must be the same as on the segment under test. -/
def Comparison (X : AxisZ) (v s : ℝ) (p : History) : Prop :=
  ∃ (o : ZeroOption) (a b : Layer), IsLayer o a ∧ IsLayer o b ∧
    time a = time p.first ∧ time b = time p.last ∧
    ∀ q, Endpoints X o a b p.start p.finish q → p.anchorCost v ≤ q.anchorCost v + s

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

end

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

lemma preserve_exterior (hc : Cutting X) (hp : p.Valid X o)
    (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b)
    (h : a = b ∨ Passive a b) (v : ℝ) :
    ∃ w, Endpoints X none (ordinary a) (ordinary b) (p.site a) (p.site b) w ∧
      w.anchorCost v = (p.restrict a b).anchorCost v := by
  rcases h with rfl|h
  · exact ⟨_,identity_valid X (ordinary_layer ha.1) _,by
      rw [empty_cut];simp [History.anchorCost,History.anchorReward,History.duration,idle]⟩
  rw [ordinary,ite_eq_right (h.sub le_rfl hab).not_between,
    ordinary,ite_eq_right (h.sub hab le_rfl).not_between]
  exact ⟨_,h.endpoints (cut_endpoints hc hp ha hb hab) none,rfl⟩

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

end

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}

namespace Step
variable (f : Step D j X o T A p)
include f

lemma wide (hv : WideVisit D T A o p) : Box p o (A^(D.N-1)*D.S.W T) := by
  obtain ⟨a,ha,hx⟩ := hv
  have pr := f.limited f.small f.pace f.length f.eff
  intro b hb
  apply from_anchor hx (f.slice_jump f.valid f.fit f.box pr ha hb)
  have g : D.k + 2 ≤ D.N := D.gap
  rw [← add_mul,show D.N-1 = D.N-2+1 by omega,pow_succ]
  apply mul_le_mul_of_nonneg_right _ f.hW.le
  have hn := f.A_one (D.N-2)
  linarith only [hn,mul_le_mul_of_nonneg_right f.margin (zero_le_one.trans hn),
    mul_le_mul_of_nonneg_left (f.A_power (by omega : D.k ≤ D.N-2)) D.C_pos.le]

lemma transfer (hv : WideVisit D T A o p) (g : Frame D j X t B)
    (h : D.J*t = T) (hA : A ≤ 2*B) (hB : 2^(D.N-1)*D.J ≤ B) :
    Framed D t B o p := by
  apply (f.wide hv).mono
  have h1 := mul_le_mul (pow_le_pow_left₀ f.hA0.le hA (D.N-1))
    (D.adjacent g.ht h).2.2.1 f.hW.le (by have := g.hA0; positivity)
  refine h1.trans ?_
  calc (2*B)^(D.N-1)*(D.J*D.S.W t)
      = (2^(D.N-1)*D.J)*(B^(D.N-1)*D.S.W t) := by rw [mul_pow]; ring
    _ ≤ B*(B^(D.N-1)*D.S.W t) :=
      mul_le_mul_of_nonneg_right hB (mul_nonneg (pow_nonneg g.hA0.le _) g.hW.le)
    _ = _ := by rw [← mul_assoc,← pow_succ', Nat.sub_add_cancel (by have := D.gap; omega)]

lemma child (hv : WideVisit D T A o p) (ha : p.On o a) (hb : p.On o b)
    (h : D.J*elapsed a b = T) (g : Frame D j X (elapsed a b) B)
    (hA : A ≤ 2*B) (h4 : A^4 ≤ 2*B^4) (hB : 2^(D.N-1)*D.J ≤ B)
    (sm : SlowEnough D (elapsed a b) B) (far : 2+40*D.F.C*D.J ≤ B)
    (fit : Fits (p.restrict a b) (elapsed a b) (B^D.N*elapsed a b))
    (test : Comparison X D.v s (p.restrict a b)) (slack : s ≤ B^3*D.S.B (elapsed a b)) :
    Step D j X o (elapsed a b) B (p.restrict a b) := by
  have hab := (earlier (a:=a) (b:=b) (sub_pos.mp g.ht0)).le
  have hp := cut_valid f.cut f.valid ha hb hab
  have bx := cut_box f.cut f.valid ha hb (f.transfer hv g h hA hB)
  have pace := f.paced_sub ha hb h g.ht h4
  exact ⟨g,sm,far,hp,fit,bx,rfl,g.efficient sm hp fit bx rfl pace test slack,pace⟩

end Step

end

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}

structure Ready (D : Setup) (j : ℕ) (X : AxisZ) (T A : ℝ) : Prop extends Frame D j X T A where
  small : SlowEnough D T A
  far : 2+40*D.F.C*D.J ≤ A
  marginJ : 2^(D.N-1)*D.J ≤ A

/-- Only the central pair of layers must be retained. The lower
duration and the comparison allowance are fixed throughout the descent. -/
structure Track (D : Setup) (j : ℕ) (X : AxisZ) (o : ZeroOption) (p : History)
    (l r : Layer) (u s : ℝ) (F : ℝ → ℝ) : Prop extends Core p o l r where
  valid : p.Valid X o
  positive : 0 < u
  short : elapsed l r ≤ u
  frames : ∀ t, u ≤ t → t ≤ p.duration → Ready D j X t (F t)
  ratio : ∀ t, u ≤ t → D.J*t ≤ p.duration →
    F (D.J*t) ≤ 2*F t ∧ F (D.J*t)^4 ≤ 2*(F t)^4
  slack : ∀ t, u ≤ t → t ≤ p.duration → s ≤ (F t)^3*D.S.B t
  visits : ∀ a b, Around p o l r a b → u ≤ elapsed a b →
    WideVisit D (elapsed a b) (F (elapsed a b)) o (p.restrict a b)
  fits : ∀ a b, Around p o l r a b → u ≤ elapsed a b →
    Fits (p.restrict a b) (elapsed a b) (F (elapsed a b)^D.N*elapsed a b)
  test : ∀ a b, Around p o l r a b → Comparison X D.v s (p.restrict a b)

abbrev Reached (D : Setup) (j : ℕ) (X : AxisZ) (o : ZeroOption) (p : History)
    (F : ℝ → ℝ) (a b : Layer) :=
  Step D j X o (elapsed a b) (F (elapsed a b)) (p.restrict a b)

namespace Track
variable (g : Track D j X o p l r u s F)
include g

lemma next (h : Around p o l r a b) (st : Reached D j X o p F a b)
    (hu : D.J*u ≤ elapsed a b) :
    ∃ d e, Around p o l r d e ∧ u ≤ elapsed d e ∧ D.J*elapsed d e = elapsed a b ∧
      Reached D j X o p F d e := by
  have h₁ : u ≤ elapsed a b / D.J :=
    (le_div_iff₀ D.J_pos).mpr (by rw [mul_comm]; exact hu)
  have hj : 1 ≤ D.J := by linarith [D.shrink]
  have h₂ := (le_mul_of_one_le_left g.positive.le hj).trans hu
  have h₃ := div_le_self (g.positive.le.trans h₂) hj
  obtain ⟨d,e,h',hd,he,ht⟩ := h.inside g.toCore (g.short.trans h₁) h₃
  have hlen : D.J*elapsed d e = elapsed a b := by rw [ht,mul_div_cancel₀ _ D.J_pos.ne']
  have hmin := h₁.trans_eq ht.symm
  refine ⟨d,e,h',hmin,hlen,?_⟩
  have f := g.frames _ hmin h'.duration
  have hr := g.ratio _ hmin (hlen.le.trans h.duration)
  rw [hlen] at hr
  have hde := h'.le g.toCore
  have h₄ : (p.restrict a b).On o d := ⟨h'.left.1,hd,hde.trans he⟩
  have h₅ : (p.restrict a b).On o e := ⟨h'.right.1,hd.trans hde,he⟩
  have hsub := cut_cut f.cut g.valid h.left h.right hd hde he
  have hfit := g.fits d e h' hmin
  have htest := g.test d e h'
  rw [← hsub] at hfit htest
  have hc := st.child (g.visits a b h h₂) h₄ h₅ hlen f.toFrame hr.1 hr.2 f.marginJ
    f.small f.far hfit htest (g.slack _ hmin h'.duration)
  rw [hsub] at hc
  exact hc

end Track

end

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}

lemma Track.descend (g : Track D j X o p l r u s F)
    (hl : u ≤ p.duration) (st : Step D j X o p.duration (F p.duration) p) :
    ∃ a b, Around p o l r a b ∧ u ≤ elapsed a b ∧ elapsed a b ≤ D.J*u ∧
      Reached D j X o p F a b := by
  have hj : 1 < D.J := by linarith [D.shrink]
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (p.duration/u) hj
  have h (n : ℕ) : ∀ a b, Around p o l r a b → u ≤ elapsed a b →
      Reached D j X o p F a b → elapsed a b ≤ D.J^n*u →
      ∃ d e, Around p o l r d e ∧ u ≤ elapsed d e ∧ elapsed d e ≤ D.J*u ∧
        Reached D j X o p F d e := by
    induction n with
    | zero =>
      intro a b ha hu step ht
      rw [pow_zero,one_mul] at ht
      exact ⟨a,b,ha,hu,ht.trans (le_mul_of_one_le_left g.positive.le hj.le),step⟩
    | succ n ih =>
      intro a b ha hu step ht
      rcases le_total (elapsed a b) (D.J*u) with h'|h'
      · exact ⟨a,b,ha,hu,h',step⟩
      obtain ⟨d,e,he,hu',hlen,step'⟩ := g.next ha step h'
      rw [pow_succ',mul_assoc,← hlen] at ht
      exact ih d e he hu' step' (le_of_mul_le_mul_left ht D.J_pos)
  apply h m _ _ (g.full g.valid) hl _ ((div_lt_iff₀ g.positive).mp hm).le
  rw [Reached,full_cut g.valid]
  exact st

lemma control_around {C E δ η : ℝ} (h : Around p o l r a b)
    (hp : p.Valid X o) (hc : Cutting X)
    (hg : ∀ d, p.On o d → nearTime T d → d ∈ Icc l r)
    (bound : Controlled (p.restrict a b) o R T C E δ η) :
    Controlled p o R T C E δ η := by
  constructor
  · intro d hd ht
    have h' := h.on hd (hg d hd ht)
    rw [← cut_site hc hp h.left h.right h'.2]
    exact bound.1 d h' ht
  intro d e hd he hde hdt het
  have h1 := h.on hd (hg d hd hdt)
  have h2 := h.on he (hg e he het)
  have h3 := bound.2 d e h1 h2 hde hdt het
  rw [cut_cut hc hp h.left h.right h1.2.1 hde h2.2.2,
    cut_site hc hp h.left h.right h2.2, cut_site hc hp h.left h.right h1.2] at h3
  exact h3

end

end TetrominoDeposition.Shells.Variables.Square
