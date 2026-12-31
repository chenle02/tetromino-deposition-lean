/-
Le Chen. T:sh-order, W1–W3, IV.2 for two copies. Book, Chapter 20. Least costs of the
ordinary connections and the optimal paths near both ends. Adapted to the square cost from
Sh.UprightShellsProof.{Offers, Minimum}, which adapt Shells.Variables.{Extrema, Block, Bounds,
Least, EndPieces}.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Approach

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.Square

section Least

open Cell (AxisZ)
variable {X : AxisZ} {o : ZeroOption} {p : History} {a b : Layer} {x y : ℤ} {v v₁ : ℝ}

/-- An attained least cost among the given paths. -/
def Minimum (P : History → Prop) (v m : ℝ) : Prop :=
  (∃ p, P p ∧ p.anchorCost v = m) ∧ ∀ q, P q → m ≤ q.anchorCost v

/-- Finite least costs, continuous in both ends. -/
def Connections (X : AxisZ) (o : ZeroOption) (v r w b T K gap L δ η : ℝ) : Prop :=
  ∀ a c i y, Separated o r w T K gap a c i y →
    (∃ m : ℝ, Minimum (Endpoints X o a c i y) v m ∧ |m| ≤ L*b) ∧
    ∀ a' c' i' y', Separated o r w T K gap a' c' i' y' →
      |time a - time a'| ≤ δ*r → |time c - time c'| ≤ δ*r →
      |(i : ℝ) - i'| ≤ δ*w → |(y : ℝ) - y'| ≤ δ*w →
      ∀ m m' : ℝ, Minimum (Endpoints X o a c i y) v m →
        Minimum (Endpoints X o a' c' i' y') v m' → |m-m'| ≤ η*b

/-- A cheap return across the cut which stays near its site. -/
def Returns (X : AxisZ) (o : ZeroOption) (v r w b K h η : ℝ) : Prop :=
  ∀ i, nearSite (K*w) i → ∀ a c, IsLayer o a → IsLayer o c →
    time a = -(h*r) → time c = h*r →
    ∃ p, Endpoints X o a c i i p ∧ |p.anchorCost v| ≤ η*b ∧
      p.Confined o (siteWindow i (η*w))

def Optimal (X : AxisZ) (o : ZeroOption) (v : ℝ) (p : History) :=
  ∀ q : History, Endpoints X o p.first p.last p.start p.finish q → p.anchorCost v ≤ q.anchorCost v

lemma optimum_of_least {m : ℝ} (h : Minimum (Endpoints X o a b x y) v m) :
    ∃ p, Endpoints X o a b x y p ∧ m = p.anchorCost v ∧ Optimal X o v p := by
  rcases h with ⟨⟨p,⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩,hm⟩,hq⟩
  exact ⟨p,⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩,hm.symm,fun q hr => hm.le.trans (hq q hr)⟩

/-- The rewards at a fixed pair of layers are natural numbers, bounded
above by the lower bound on the cost. The greatest one is attained. -/
lemma least_of_bound (hn : ∃ p, Endpoints X o a b x y p)
    (hl : ∀ p, Endpoints X o a b x y p → v₁ ≤ p.anchorCost v) :
    ∃ m : ℝ, Minimum (Endpoints X o a b x y) v m := by
  let P : ℤ → Prop := fun z => ∃ p, Endpoints X o a b x y p ∧ z = p.anchorReward
  have hb : ∃ n, ∀ z : ℤ, P z → z ≤ n := by
    refine ⟨⌊v * (time b - time a) - v₁⌋,?_⟩
    rintro z ⟨p,hp,rfl⟩
    have h := hl _ hp
    rw [History.anchorCost,History.duration,hp.1.2.2,hp.1.2.1] at h
    refine Int.le_floor.mpr ?_
    push_cast
    linarith
  obtain ⟨q,hq⟩ := hn
  obtain ⟨_,⟨p,hp,rfl⟩,h⟩ := Int.exists_greatest_of_bdd hb ⟨_,q,hq,rfl⟩
  refine ⟨_,⟨p,hp,rfl⟩,?_⟩
  intro r hr
  simp only [History.anchorCost,History.duration,hp.1.2.2,hp.1.2.1,hr.1.2.1,hr.1.2.2]
  exact sub_le_sub_left (by exact_mod_cast h _ ⟨r,hr,rfl⟩) _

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

end Least

section Block

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}

structure Block (D : Setup) (j : ℕ) (X : AxisZ) (o : ZeroOption) (A : ℝ)
    (a b : Layer) (x y : ℤ) : Prop extends Ready D j X (elapsed a b) A where
  left : IsLayer o a
  right : IsLayer o b
  lower : -(A^D.N*elapsed a b) ≤ time a
  upper : time b ≤ A^D.N*elapsed a b
  site : nearSite (A^D.k*D.S.W (elapsed a b)) x
  site' : nearSite (A^D.k*D.S.W (elapsed a b)) y
  dist : |(y:ℝ)-x| ≤ A^4*D.S.W (elapsed a b)

lemma Frame.bottom (f : Frame D j X T A) (hp : p.Valid X o)
    (t : Fits p T (A^D.N*T)) (hv : BaseVisit D T A o p) :
    -(A^D.k*D.S.B T) ≤ p.anchorCost D.v := by
  have hu := toll_one f.ht1 D.phys.decay_pos t.2.2
  exact (neg_le_neg ((mul_le_of_le_one_right
    (mul_nonneg (pow_nonneg f.hA0.le 3) f.hB.le) hu).trans f.error_small)).trans
    (f.price_floor hp t hv)

namespace Block
variable (f : Block D j X o A a b x y)
include f

lemma cheap : ∃ p, Endpoints X o a b x y p ∧ Limited D (elapsed a b) A p := by
  have h := mul_le_mul_of_nonneg_right (D.caps f.ha).2 f.hW.le
  exact f.affordable f.small f.left f.right f.lower f.upper rfl
    (le_trans f.site h) (le_trans f.site' h) (f.dist.trans
      (mul_le_mul_of_nonneg_right (f.A_power (by decide : 4 ≤ 5)) f.hW.le))

lemma cost_lb (hp : Endpoints X o a b x y p) :
    -(A^D.k*D.S.B (elapsed a b)) ≤ p.anchorCost D.v := by
  rcases hp with ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
  exact f.bottom hp ⟨f.lower,f.upper,le_rfl⟩ (endpoint_anchor hp (.inl f.site))

lemma attained : ∃ m : ℝ, Minimum (Endpoints X o a b x y) D.v m ∧
    |m| ≤ A^D.k*D.S.B (elapsed a b) := by
  obtain ⟨q,hq,pr⟩ := f.cheap
  obtain ⟨m,hm⟩ := least_of_bound ⟨q,hq⟩ (fun _ => f.cost_lb)
  obtain ⟨p,hp,rfl,ho⟩ := optimum_of_least hm
  refine ⟨_,hm,abs_le.mpr ⟨f.cost_lb hp,?_⟩⟩
  rcases hp with ⟨⟨_,rfl,rfl⟩,rfl,rfl⟩
  exact (ho q hq).trans pr

lemma step (hp : p.Valid X o) (he : a = p.first) (hf : b = p.last)
    (hx : x = p.start) (hy : y = p.finish) (h : Optimal X o D.v p) :
    Step D j X o p.duration A p := by
  subst a b x y
  obtain ⟨q,hq,pr⟩ := f.cheap
  have t : Fits p p.duration (A^D.N*p.duration) := ⟨f.lower,f.upper,le_rfl⟩
  have hv := endpoint_anchor hp (Or.inl f.site)
  have bx := f.narrow (f.bound hp t hv (le_trans (h _ hq) pr))
  have test := h.piece f.cut hp (on_first hp) (on_last hp) hp.2.2.1
  rw [full_cut hp] at test
  exact ⟨f.toFrame,f.small,f.far,hp,t,bx,rfl,f.efficient f.small hp t bx rfl f.dist test
    (mul_nonneg (pow_nonneg f.hA0.le _) f.hB.le),f.dist⟩

end Block

end Block

section Bounds

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}
variable {C gap : ℝ}

namespace Bounds
variable (h : Bounds D H K gap M C)
include h

lemma width (g : Regime D j X σ M U u) (ht : u ≤ t) (hg : gap*radius j ≤ t) :
    D.S.W (radius j) ≤ C*D.S.W t := by
  have f := g.ready ht
  rcases le_total (radius j) t with e|e
  · exact (D.phys.W_mono (radius_pos _) e).trans (le_mul_of_one_le_left f.hW.le h.c_one)
  · exact (D.phys.upperWidth f.c.ht e).trans
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ f.ht0).mpr (h.ratio hg)) f.hW.le)

lemma width_bounds (g : Regime D j X σ M U u) (ht : u ≤ t) (hg : gap*radius j ≤ t) :
    K*D.S.W (radius j) ≤ reserve σ M j t^D.k*D.S.W t ∧
    2*(K*D.S.W (radius j)) ≤ reserve σ M j t^4*D.S.W t := by
  have f := g.ready ht
  have h₁ := mul_le_mul_of_nonneg_left (Bounds.width h g ht hg) (zero_le_one.trans h.k1)
  rw [← mul_assoc] at h₁
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right
    (h.kc.trans ((g.above ht).trans (D.caps f.ha).1)) f.hW.le),?_⟩
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)
  rw [← mul_assoc 2 (K*C),← mul_assoc 2 K C] at h₂
  have h₃ := (pow_one _).symm.le.trans (f.A_power (by decide : 1 ≤ 4))
  exact h₂.trans (mul_le_mul_of_nonneg_right
    (h.sites.trans ((g.above ht).trans h₃)) f.hW.le)

end Bounds

end Bounds

section Least

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}
variable {C gap : ℝ}

namespace Bounds
variable (w : Bounds D H K gap M C) (g : Regime D j X σ M U u)
  (floor : u ≤ gap*radius j)
include w g floor

lemma block (hp : PairAt D j o H K gap a b x y) :
    Block D j X o (reserve σ M j (elapsed a b)) a b x y := by
  obtain ⟨ha,hb,ha',hb',hlen,hx,hy⟩ := hp
  have ht := floor.trans hlen
  have f := g.ready ht
  have hs := g.span ht w.hm
  obtain ⟨hs₁,hs₂⟩ := Bounds.width_bounds w g ht hlen
  refine ⟨f,ha,hb,(neg_le_neg hs).trans (abs_le.mp ha').1,
    (abs_le.mp hb').2.trans hs,le_trans hx hs₁,le_trans hy hs₁,?_⟩
  unfold nearSite at hx hy
  linarith only [abs_sub (y:ℝ) x,hx,hy,hs₂]

lemma price_units (ht : gap*radius j ≤ t) (hl : t ≤ C*radius j) :
    reserve σ M j t^D.k*D.S.B t ≤ account D (M*C) * D.S.B (radius j) := by
  have f := g.ready (floor.trans ht)
  have h1 := reserve_hi j g.tune.one g.margin.pos.le f.ht0 (w.ratio ht) hl
  have h2 : C ≤ M*C := le_mul_of_one_le_left w.cp.le g.margin.one
  have h3 : D.S.B t ≤ M*C * D.S.B (radius j) := by
    rcases le_total (radius j) t with hr|hr
    · exact Measuring.B_le ⟨f.toFrame,g.large,hr,
        hl.trans (mul_le_mul_of_nonneg_right h2 (radius_pos _).le),h1⟩
    · exact (D.phys.mono (mem_Ioi.mpr f.ht0) (mem_Ioi.mpr (radius_pos _)) hr).trans
        (le_mul_of_one_le_left (D.phys.pos _ (radius_pos _)).le (w.c_one.trans h2))
  rw [account,pow_succ (M*C) (D.k+1),mul_assoc]
  exact mul_le_mul ((f.A_power (Nat.le_succ D.k)).trans
    (pow_le_pow_left₀ f.hA0.le h1 _)) h3 f.hB.le (pow_nonneg (f.hA0.le.trans h1) _)

lemma least (hp : PairAt D j o H K gap a b x y) :
    ∃ m : ℝ, Minimum (Endpoints X o a b x y) D.v m ∧
      |m| ≤ account D (M*C)*D.S.B (radius j) := by
  obtain ⟨m,hm,hm'⟩ := (Bounds.block w g floor hp).attained
  exact ⟨m,hm,hm'.trans (Bounds.price_units w g floor hp.2.2.2.2.1
    (w.ceiling hp.2.2.1 hp.2.2.2.1))⟩

end Bounds

end Least

section EndPieces

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}
variable {C gap : ℝ}

lemma fits_radius (f : Regime D j X σ M U u) (hh : H ≤ M)
    (ha : nearTime (H*radius j) a) (hb : nearTime (H*radius j) b)
    (ht : u ≤ elapsed a b) :
    -(reserve σ M j (elapsed a b)^D.N*elapsed a b) ≤ time a ∧
      time b ≤ reserve σ M j (elapsed a b)^D.N*elapsed a b := by
  have h := f.span ht hh
  exact ⟨(neg_le_neg h).trans (abs_le.mp ha).1,(abs_le.mp hb).2.trans h⟩

lemma Regime.focus (g : Regime D j X σ M U u)
    (hh : H ≤ M) (ha : nearTime (H*radius j) p.first) (hb : nearTime (H*radius j) p.last)
    (h : Optimal X o D.v p)
    (st : Step D j X o p.duration (reserve σ M j p.duration) p)
    (hd : p.On o d) (hx : nearSite (M*D.S.W (radius j)) (p.site d))
    (ht : u ≤ t) (ht' : t ≤ p.duration) :
    ∃ a b, Around p o d d a b ∧ t ≤ elapsed a b ∧ elapsed a b ≤ D.J*t ∧
      Reached D j X o p (reserve σ M j) a b := by
  have ht0 := g.pos.le.trans ht
  apply (g.raise ht).descend (s:=0) ⟨hd,hd,le_rfl⟩ (by simpa [elapsed] using ht0) ht'
    ⟨d,hd,⟨le_rfl,le_rfl⟩,hx⟩ _ _ _ st
  · intro t' h'
    have f := g.ready (ht.trans h')
    exact mul_nonneg (pow_nonneg f.hA0.le _) f.hB.le
  · intro a b e h'
    obtain ⟨hl,hr⟩ := fits_radius g hh (inner_time ha hb e.left)
      (inner_time ha hb e.right) (ht.trans h')
    exact ⟨hl,hr,le_rfl⟩
  · intro a b e
    exact h.piece g.act.cut st.valid e.left e.right (e.lo.trans e.hi)

def EndPiece (D : Setup) (j : ℕ) (X : AxisZ) (o : ZeroOption) (σ M u : ℝ)
    (p : History) (a b : Layer) :=
  2*u ≤ elapsed a b ∧ elapsed a b ≤ D.J*(2*u) ∧ Reached D j X o p (reserve σ M j) a b

lemma Bounds.ends (w : Bounds D H K gap M C) (g : Regime D j X σ M U u)
    (floor : 2*(D.J*(2*u)) < gap*radius j)
    (hp : p.Valid X o) (pair : PairAt D j o H K gap p.first p.last p.start p.finish)
    (h : Optimal X o D.v p) :
    ∃ a b, p.On o a ∧ p.On o b ∧ a ≤ b ∧
      EndPiece D j X o σ M u p p.first a ∧ EndPiece D j X o σ M u p b p.last := by
  obtain ⟨_,_,ha,hb,hl,hx,hy⟩ := id pair
  have hu := g.pos
  have h₁ : 2*u ≤ gap*radius j := by
    linarith only [floor,hu,mul_le_mul_of_nonneg_right D.shrink hu.le]
  have h₂ : u ≤ 2*u := by linarith only [hu]
  have st := (Bounds.block w g (h₂.trans h₁) pair).step hp rfl rfl rfl rfl h
  have hv := mul_le_mul_of_nonneg_right w.km (D.phys.W_pos (radius_pos j)).le
  obtain ⟨a₀,a,hla,ua,va,sa⟩ := g.focus w.hm ha hb h st (on_first hp)
    (by rw [at_first hp]; exact le_trans hx hv) h₂ (h₁.trans hl)
  obtain ⟨b,b₀,hlb,ub,vb,sb⟩ := g.focus w.hm ha hb h st (on_last hp) (le_trans hy hv)
    h₂ (h₁.trans hl)
  have h₃ := le_antisymm hla.lo hla.left.2.1
  have h₄ := le_antisymm hlb.right.2.2 hlb.hi
  subst a₀ b₀
  refine ⟨a,b,hla.right,hlb.left,(earlier ?_).le,⟨ua,va,sa⟩,⟨ub,vb,sb⟩⟩
  unfold elapsed at va vb
  linarith only [va,vb,hl,floor]

end EndPieces

end TetrominoDeposition.Shells.Variables.Square
