/-
Le Chen. T:sh-order, I10g, P:sh-bar-count IV.2. Book, Chapter 20. Displacement control
and construction in a cone. Adapted from Shells.Variables, modules FastPrice, Contract,
InsideCone, Construction.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofBounded

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.BarSwap

section FastPrice

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

/-- The slack b(r), when present, is included in the second error unit. -/
def Efficient (D : Setup) (T A : ℝ) (p : History) :=
  p.uprightCost D.v ≤ (1+D.ε)*PriceAt D p + 2*(A^3*D.S.B T)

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

end FastPrice

section Contract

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

end Contract

section InsideCone

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

namespace Frame
variable (f : Frame D j X T A)
include f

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

end InsideCone

section Construction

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
      q.uprightCost D.v ≤ (1+D.ε)*D.F.Φ T ((y:ℝ)-x) + A^3*D.S.B T := by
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
    ∃ q, Endpoints X o a b x x q ∧ q.uprightCost D.v ≤ A^3*D.S.B T := by
  have hz : |(x:ℝ)-x| ≤ A^5*D.S.W T := by
    rw [sub_self,abs_zero]
    exact mul_nonneg (pow_nonneg f.hA0.le _) f.hW.le
  obtain ⟨q,hq,hp⟩ := f.small_conn sm ha hb hl hr he hx hx hz
  rw [sub_self,D.shape.at_origin f.ht0.le,mul_zero,zero_add] at hp
  exact ⟨q,hq,hp⟩

lemma weak_pace (t : Fits p T (A^D.N*T)) (hp : p.Valid X o)
    (bx : Framed D T A o p) (len : p.duration = T)
    (h : p.uprightCost D.v ≤ 2*(A^3*D.S.B T)) : Paced D T A p := by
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

end Construction

end TetrominoDeposition.Shells.Variables.BarSwap
