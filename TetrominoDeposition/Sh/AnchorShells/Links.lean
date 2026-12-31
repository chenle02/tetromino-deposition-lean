/-
Le Chen. Square IV.2. Ordinary links and lower costs with a fixed separation, and the
long-path constant chosen before the size of the connection box. Book, Chapter 20. The time
and price comparisons specialize Shells.Variables.Bounds and Least to a gap of one time unit
in the rescaled variables.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Approach

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.Square

open Cell (AxisZ)

variable {D : Setup} {X : AxisZ} {j : ℕ} {H K M C σ U d P t : ℝ}
  {a b : Layer} {x y : ℤ}

def Links (X : AxisZ) (v r W B H K L : ℝ) : Prop :=
  ∀ a b x y, IsLayer none a → IsLayer none b → nearTime (H*r) a → nearTime (H*r) b →
    nearSite (K*W) x → nearSite (K*W) y →
    (r ≤ elapsed a b → ∃ p, Endpoints X none a b x y p ∧
      p.anchorCost v ≤ L*B ∧ p.Confined none {i | nearSite (L*W) i}) ∧
    ∀ p, Endpoints X none a b x y p → -(L*B) ≤ p.anchorCost v

section
variable (w : Bounds D H K 1 M C) (g : Regime D j X σ M U (radius j))
include w g

lemma link_width (ht : radius j ≤ t) :
    K*D.S.W (radius j) ≤ reserve σ M j t^D.k*D.S.W t ∧
    2*(K*D.S.W (radius j)) ≤ reserve σ M j t^4*D.S.W t := by
  have f := g.ready ht
  have hw := (D.phys.W_mono (radius_pos j) ht).trans (le_mul_of_one_le_left f.hW.le w.c_one)
  have h₁ := mul_le_mul_of_nonneg_left hw (zero_le_one.trans w.k1)
  rw [← mul_assoc] at h₁
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right
    (w.kc.trans ((g.above ht).trans (D.caps f.ha).1)) f.hW.le),?_⟩
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)
  rw [← mul_assoc 2 (K*C),← mul_assoc 2 K C] at h₂
  have h₃ := (pow_one _).symm.le.trans (f.A_power (by decide : 1 ≤ 4))
  exact h₂.trans (mul_le_mul_of_nonneg_right
    (w.sites.trans ((g.above ht).trans h₃)) f.hW.le)

lemma link_price (ht : radius j ≤ t) (hl : t ≤ C*radius j) :
    reserve σ M j t^D.k*D.S.B t ≤ account D (M*C) * D.S.B (radius j) := by
  have f := g.ready ht
  have h1 := reserve_hi j g.tune.one g.margin.pos.le f.ht0
    (w.ratio (by rwa [one_mul])) hl
  have h2 : C ≤ M*C := le_mul_of_one_le_left w.cp.le g.margin.one
  have h3 : D.S.B t ≤ M*C * D.S.B (radius j) :=
    Measuring.B_le ⟨f.toFrame,g.large,ht,
      hl.trans (mul_le_mul_of_nonneg_right h2 (radius_pos _).le),h1⟩
  rw [account,pow_succ (M*C) (D.k+1),mul_assoc]
  exact mul_le_mul ((f.A_power (Nat.le_succ D.k)).trans
    (pow_le_pow_left₀ f.hA0.le h1 _)) h3 f.hB.le (pow_nonneg (f.hA0.le.trans h1) _)

lemma link_exists (ha : IsLayer none a) (hb : IsLayer none b)
    (ha' : nearTime (H*radius j) a) (hb' : nearTime (H*radius j) b)
    (hx : nearSite (K*D.S.W (radius j)) x) (hy : nearSite (K*D.S.W (radius j)) y)
    (ht : radius j ≤ elapsed a b) :
    ∃ p, Endpoints X none a b x y p ∧
      p.anchorCost D.v ≤ account D (M*C)*D.S.B (radius j) := by
  have f := g.ready ht
  have hs := g.span ht w.hm
  obtain ⟨hs₁,hs₂⟩ := link_width w g ht
  have hu := mul_le_mul_of_nonneg_right (D.caps f.ha).2 f.hW.le
  have hz : |(y:ℝ)-x| ≤ 2*(K*D.S.W (radius j)) := by
    unfold nearSite at hx hy
    linarith only [abs_sub (y:ℝ) x,hx,hy]
  obtain ⟨p,hp,pr⟩ := f.affordable f.small ha hb
    ((neg_le_neg hs).trans (abs_le.mp ha').1) ((abs_le.mp hb').2.trans hs) rfl
    (le_trans hx (hs₁.trans hu)) (le_trans hy (hs₁.trans hu))
    ((hz.trans hs₂).trans (mul_le_mul_of_nonneg_right (f.A_power (by decide : 4 ≤ 5)) f.hW.le))
  exact ⟨p,hp,le_trans pr (link_price w g ht (w.ceiling ha' hb'))⟩

lemma links_of_regime :
    let R := account D (M*C)
    Links X D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j)) H K (account D R) := by
  intro R
  have hMC : 1 ≤ M*C := one_le_mul_of_one_le_of_one_le g.margin.one w.c_one
  have hR : M*C ≤ R := (pow_one _).symm.le.trans (pow_le_pow_right₀ hMC (by omega : 1 ≤ D.k+2))
  have hMR := (le_mul_of_one_le_right g.margin.pos.le w.c_one).trans hR
  have hCR := (le_mul_of_one_le_left w.cp.le g.margin.one).trans hR
  have hr := hMC.trans hR
  have hR' : R ≤ account D R :=
    (pow_one _).symm.le.trans (pow_le_pow_right₀ hr (by omega : 1 ≤ D.k+2))
  have hh : Resolution D R 1 (account D R * D.S.R * 1^D.γ) :=
    ⟨one_pos,le_rfl,le_rfl⟩
  have hb := bounded_at g.act g.large hh (by rw [one_mul]; exact g.large)
    (g.margin.head.trans hMR) w.h1 (w.two.trans hCR) (w.km.trans hMR) le_rfl none
  intro a b x y ha hc ta tb hx hy
  have aux (p : History) (hp : Endpoints X none a b x y p) :=
    hb p hp.1.1 (hp.1.2.1.symm ▸ ta) (hp.1.2.2.symm ▸ tb) (Or.inl (hp.2.1.symm ▸ hx))
  refine ⟨?_,fun p hp => (aux p hp).1⟩
  intro ht
  obtain ⟨p,hp,pr⟩ := link_exists w g ha hc ta tb hx hy ht
  have ctrl := (aux p hp).2.2 pr
  refine ⟨p,hp,pr.trans (mul_le_mul_of_nonneg_right hR' (D.phys.pos _ (radius_pos _)).le),?_⟩
  intro c h
  apply ctrl.1 c h
  have he : a ≤ c ∧ c ≤ b := by rw [← hp.1.2.1,← hp.1.2.2]; exact h.2
  exact abs_le.mpr ⟨(abs_le.mp ta).1.trans (time_mono he.1),
    (time_mono he.2).trans (abs_le.mp tb).2⟩

end

theorem links_eventual (s : Sustained D σ d P) (hd : 0 < d) (hh : 1 ≤ H) (hk : 1 ≤ K) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ n : ℝ in atTop, ∀ j, n^d ≤ radius j → ∀ X, Active D j X →
      Links X D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j)) H K L := by
  obtain ⟨R,C,_,hh'⟩ := constants D hh (gap := 1) one_pos
  obtain ⟨w,m,_⟩ := hh' K 1 hk le_rfl
  refine ⟨_,one_le_pow₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le m.one w.c_one)
    (n := D.k+2)) (n := D.k+2),?_⟩
  filter_upwards [regime_eventual s hd m (θ := 1) one_pos le_rfl] with n hn
  intro j hj X hX
  have hg := hn j hj X hX
  rw [one_mul] at hg
  exact links_of_regime w hg

theorem long_eventual (s : Sustained D σ d P) (hd : 0 < d) (hh : 1 ≤ H) (hk : 1 ≤ K) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n : ℝ in atTop, ∀ j, n^d ≤ radius j → ∀ X, Active D j X →
        ∀ o, LongPaths X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j))
          H K L δ η (n^P) := by
  obtain ⟨R,C,_,hh'⟩ := constants D hh (gap := 1) one_pos
  obtain ⟨w,m,_⟩ := hh' K 1 hk le_rfl
  have hR := one_le_mul_of_one_le_of_one_le m.one w.c_one
  refine ⟨_,one_le_pow₀ hR (n := D.k+2),?_⟩
  intro η hη
  obtain ⟨δ,res⟩ := exists_resolution D (zero_lt_one.trans_le hR) hη
  refine ⟨δ,res.pos,?_⟩
  filter_upwards [regime_eventual s hd m res.pos res.one] with n hn
  intro j hj X hX o
  have g := hn j hj X hX
  exact g.long (mul_le_of_le_one_left (radius_pos j).le res.one) res g.floor
    hh w.km (mul_le_mul_of_nonneg_left w.span_hi m.pos.le) o

end TetrominoDeposition.Shells.Variables.Square
