/-
Le Chen. Attainment in radius units and initial step of a minimizing path. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Bounds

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
variable {C gap : ℝ}

abbrev PairAt (D : Setup) (j : ℕ) (o : ZeroOption) (H K gap : ℝ) (a b : Layer) (x y : ℤ) :=
  Separated o (radius j) (D.S.W (radius j)) H K gap a b x y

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
  obtain ⟨hs₁,hs₂⟩ := w.width_bounds g ht hlen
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
    ∃ m : ℝ, LeastCost (Endpoints X o a b x y) D.v ↑m ∧
      |m| ≤ account D (M*C)*D.S.B (radius j) := by
  obtain ⟨m,hm,hm'⟩ := (w.block g floor hp).attained
  exact ⟨m,hm,hm'.trans (w.price_units g floor hp.2.2.2.2.1
    (w.ceiling hp.2.2.1 hp.2.2.2.1))⟩

end Bounds

end TetrominoDeposition.Shells.Variables
