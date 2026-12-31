/-
Le Chen. T:sh-order, I10g, P:sh-bar-count IV.2. Book, Chapter 20. Descent through
subintervals containing the visit. Adapted from Shells.Variables, modules Child, Track,
Descent, Regime.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofOffers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.BarSwap

section Child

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

end Child

section Track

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

end Track

section Descent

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

lemma Around.control {C E δ η : ℝ} (h : Around p o l r a b)
    (hp : p.Valid X o) (hc : Cutting X)
    (hg : ∀ d, p.On o d → nearTime T d → d ∈ Icc l r)
    (bound : Sh.Upright.Swaps.Controlled (p.restrict a b) o R T C E δ η) :
    Sh.Upright.Swaps.Controlled p o R T C E δ η := by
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

end Descent

section Regime

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}

/-- Here U bounds the positions of the offered sources in physical
units. For a free path of duration at least the radius, a larger
reserve G will cover every offer, even before the box is known. -/
structure Regime (D : Setup) (j : ℕ) (X : AxisZ) (σ M U u : ℝ) : Prop where
  act : Active D j X
  tune : Tuning D σ
  margin : Margin D M
  large : D.L ≤ radius j
  floor : D.L ≤ u
  safe : ∀ t, u ≤ t → SlowEnough D t (reserve σ M j t)
  cover : ∀ t, radius j ≤ t → ∃ G, reserve σ M j t ≤ G ∧ U ≤ G^D.N ∧ SlowEnough D t G

namespace Regime
variable (g : Regime D j X σ M U u)
include g

lemma raise (ht : u ≤ t) : Regime D j X σ M U t :=
  ⟨g.act,g.tune,g.margin,g.large,g.floor.trans ht,fun _ h => g.safe _ (ht.trans h),g.cover⟩

lemma pos : 0 < u := zero_lt_one.trans_le (D.unit.trans g.floor)

lemma above (ht : u ≤ t) : M ≤ reserve σ M j t :=
  reserve_lo j g.tune.pos g.margin.pos.le (g.pos.trans_le ht)

lemma ready (ht : u ≤ t) : Ready D j X t (reserve σ M j t) := by
  have hl := g.floor.trans ht
  have ha := g.above ht
  exact ⟨⟨g.act,hl,g.margin.head.trans ha,g.tune.scope j g.margin.one hl⟩,g.safe _ ht,
    g.margin.far.trans ha,g.margin.jump.trans ha⟩

lemma size (ht : u ≤ t) (hk : K ≤ M) :
    K * D.S.W (radius j) ≤ reserve σ M j t^(D.N-2) * D.S.W t := by
  have ht0 := g.pos.trans_le ht
  have hc := stretch_lo j ht0
  have h1 : D.S.W (radius j) ≤ stretch j t * D.S.W t := by
    rcases le_total (radius j) t with h|h
    · exact (D.phys.W_mono (radius_pos _) h).trans
        (le_mul_of_one_le_left (D.phys.W_pos ht0).le hc)
    · exact (D.phys.upperWidth (D.threshold.trans (g.floor.trans ht)) h).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (D.phys.W_pos ht0).le)
  refine (mul_le_mul_of_nonneg_right hk (D.phys.W_pos (radius_pos j)).le).trans ?_
  refine (mul_le_mul_of_nonneg_left h1 g.margin.pos.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (g.tune.reach j g.margin.one ht0) (D.phys.W_pos ht0).le

lemma sizeN (ht : u ≤ t) (hk : K ≤ M) :
    K * D.S.W (radius j) ≤ reserve σ M j t^D.N * D.S.W t :=
  (g.size ht hk).trans (mul_le_mul_of_nonneg_right
    ((g.ready ht).A_power (Nat.sub_le _ _)) (g.ready ht).hW.le)

lemma span (ht : u ≤ t) (hh : H ≤ M) :
    H*radius j ≤ reserve σ M j t^D.N * t := by
  have ht0 := g.pos.trans_le ht
  have h := (le_max_right (t/radius j) (radius j/t))
  have h1 := (g.tune.reach j g.margin.one ht0).trans ((g.ready ht).A_power (Nat.sub_le _ _))
  apply (mul_le_mul_of_nonneg_right hh (radius_pos j).le).trans
  rw [← div_le_iff₀ ht0, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left h g.margin.pos.le).trans h1

lemma anchor (hc : p.Valid X o) (hv : ∃ d, p.On o d ∧ d ∈ Icc l r ∧
    nearSite (K*D.S.W (radius j)) (p.site d))
    (h : Around p o l r a b) (ht : u ≤ elapsed a b) (hk : K ≤ M) :
    WideVisit D (elapsed a b) (reserve σ M j (elapsed a b)) o (p.restrict a b) := by
  obtain ⟨d,hd,hi,hx⟩ := hv
  have h' := h.on hd hi
  refine ⟨d,h',?_⟩
  rw [cut_site g.act.cut hc h.left h.right h'.2]
  exact le_trans hx (g.size ht hk)

end Regime

end Regime

end TetrominoDeposition.Shells.Variables.BarSwap
