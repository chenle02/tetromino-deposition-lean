/-
Le Chen. Attain a least cost in a box. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Long

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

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
    -(A^D.k*D.S.B T) ≤ p.cost D.v := by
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
    -(A^D.k*D.S.B (elapsed a b)) ≤ p.cost D.v := by
  rcases hp with ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
  exact f.bottom hp ⟨f.lower,f.upper,le_rfl⟩ (endpoint_anchor hp (.inl f.site))

lemma attained : ∃ m : ℝ, LeastCost (Endpoints X o a b x y) D.v ↑m ∧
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

end TetrominoDeposition.Shells.Variables
