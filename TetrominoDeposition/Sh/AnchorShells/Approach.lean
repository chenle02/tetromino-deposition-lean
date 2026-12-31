/-
Le Chen. Square IV.2. Control paths with a free terminal site by comparing with every ordinary
path from the given start. Book, Chapters 16 and 20. Adapted from Shells.Variables, Regime,
Localize, FreeStart, FreeCut, Long, Eventual.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Descent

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

end

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}

/-- The paid slack in the one free comparison never exceeds the
second error unit, since these intervals are at least as long as r. -/
lemma Frame.spare (f : Frame D j X T A) (h : radius j ≤ T) :
    D.S.B (radius j) ≤ A^3*D.S.B T :=
  (D.phys.mono (mem_Ioi.mpr (radius_pos _)) (mem_Ioi.mpr f.ht0) h).trans
    (le_mul_of_one_le_left f.hB.le (f.A_one _))

lemma crossing_fits (f : Frame D j X p.duration A)
    (ha : time p.first ≤ 0) (hb : 0 ≤ time p.last) :
    Fits p p.duration (A^D.N*p.duration) := by
  have h := le_mul_of_one_le_left f.ht0.le (f.A_one D.N)
  unfold History.duration at h ⊢
  exact ⟨by linarith,by linarith,le_rfl⟩

lemma Regime.descend (g : Regime D j X σ M U u)
    (G : Core p o l r) (hl : elapsed l r ≤ u) (hu : u ≤ p.duration)
    (hv : ∃ d, p.On o d ∧ d ∈ Icc l r ∧ nearSite (M*D.S.W (radius j)) (p.site d))
    (sl : ∀ t, u ≤ t → s ≤ reserve σ M j t^3*D.S.B t)
    (fit : ∀ a b, Around p o l r a b → u ≤ elapsed a b →
      Fits (p.restrict a b) (elapsed a b) (reserve σ M j (elapsed a b)^D.N*elapsed a b))
    (test : ∀ a b, Around p o l r a b → Comparison X D.v s (p.restrict a b))
    (st : Step D j X o p.duration (reserve σ M j p.duration) p) :
    ∃ a b, Around p o l r a b ∧ u ≤ elapsed a b ∧ elapsed a b ≤ D.J*u ∧
      Reached D j X o p (reserve σ M j) a b := by
  have tr : Track D j X o p l r u s (reserve σ M j) :=
    ⟨G,st.valid,g.pos,hl,fun _ h _ => g.ready h,
      fun _ h _ => g.tune.change _ g.margin.pos.le (g.pos.trans_le h),
      fun _ h _ => sl _ h,
      fun _ _ h ht => g.anchor st.valid hv h ht le_rfl,fit,test⟩
  exact tr.descend hu st

end

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}

lemma Offered.upper (h : Offered X o D.v (D.S.B (radius j)) p)
    (f : Frame D j X p.duration A) (sm : SlowEnough D p.duration A)
    (fit : Fits p p.duration (A^D.N*p.duration)) (long : radius j ≤ p.duration)
    (hx : nearSite (A^D.N*D.S.W p.duration) p.start) :
    p.anchorCost D.v ≤ 2*(A^3*D.S.B p.duration) := by
  have hp := h.1
  obtain ⟨q,hq,hq'⟩ := f.same_site sm (ordinary_layer hp.1) (ordinary_layer hp.2.1)
    (fit.1.trans (ordinary_time _).ge) ((ordinary_time _).le.trans fit.2.1)
    (by rw [elapsed,ordinary_time,ordinary_time]; rfl) hx
  linarith only [h.2 q hq.1 hq.2.1,hq',f.spare long]

/-- The larger reserve is used only up to G. Beyond that,
the original offer already fits the ordinary comparison at G. -/
lemma Offered.limit (h : Offered X o D.v (D.S.B (radius j)) p)
    (f : Frame D j X p.duration A)
    (fit : Fits p p.duration (A^D.N*p.duration)) (long : radius j ≤ p.duration)
    (hg : A ≤ G) (hx : nearSite (G^D.N) p.start) (sm : SlowEnough D p.duration G)
    (hb : A ≤ B) (bx : Framed D p.duration B o p) : Limited D p.duration B p := by
  let q := f.lift hb
  have hu : p.anchorCost D.v ≤ 2*(B^3*D.S.B p.duration) := by
    rcases le_total B G with h₁|h₁
    · exact h.upper q (sm.smaller q.hA0.le h₁) (f.time_raise fit hb) long (box_first h.1 bx)
    · have q' := f.lift hg
      have h₂ := h.upper q' sm (f.time_raise fit hg) long
        (le_trans hx (le_mul_of_one_le_right (pow_nonneg q'.hA0.le _) f.hW1))
      exact h₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ q'.hA0.le h₁ _) f.hB.le) (by norm_num))
  rw [← mul_assoc] at hu
  refine hu.trans (mul_le_mul_of_nonneg_right ?_ f.hB.le)
  exact (mul_le_mul_of_nonneg_right (by linarith [q.hA8] : 2 ≤ B)
    (pow_nonneg q.hA0.le 3)).trans ((pow_succ' B 3).ge.trans
      (q.A_ex ((by decide : 4 ≤ 8).trans D.k_large)))

lemma Regime.free_step (g : Regime D j X σ M U u) (hr : u ≤ radius j)
    (h : Offered X o D.v (D.S.B (radius j)) p)
    (long : radius j ≤ p.duration) (hx : nearSite U p.start)
    (ha : time p.first ≤ 0) (hb : 0 ≤ time p.last)
    (hv : Anchor p o (M*D.S.W (radius j))) :
    Step D j X o p.duration (reserve σ M j p.duration) p := by
  have f := g.ready (hr.trans long)
  have t := crossing_fits f.toFrame ha hb
  obtain ⟨G,hg,hG,sm⟩ := g.cover _ long
  have v : BaseVisit D p.duration (reserve σ M j p.duration) o p := by
    apply hv.mono
    exact mul_le_mul ((g.above (hr.trans long)).trans (D.caps f.ha).1)
      (D.phys.W_mono (radius_pos j) long) (D.phys.W_pos (radius_pos j)).le
      (zero_le_one.trans (f.A_one _))
  have bx := f.narrow (f.remove_box h.1 t v
    (fun _ => h.limit f.toFrame t long hg (le_trans hx hG) sm))
  have he := h.upper f.toFrame f.small t long (box_first h.1 bx)
  refine ⟨f.toFrame,f.small,f.far,h.1,t,bx,rfl,?_,f.weak_pace t h.1 bx rfl he⟩
  exact he.trans (le_add_of_nonneg_left (mul_nonneg
    (add_nonneg zero_le_one D.tol.le) (D.shape.nonneg _ _ f.ht0.le)))

end

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}

lemma Regime.free_cut (g : Regime D j X σ M U u) (hr : u ≤ radius j)
    (h : Offered X o D.v (D.S.B (radius j)) p)
    (sl : time p.first ≤ 0) (sr : 0 ≤ time p.last)
    (z : Central p o T l r) (ht : radius j ≤ 2*T)
    (hv : ∃ d, p.On o d ∧ d ∈ Icc l r ∧ nearSite (M*D.S.W (radius j)) (p.site d))
    (st : Step D j X o p.duration (reserve σ M j p.duration) p)
    (long : radius j ≤ p.duration) :
    ∃ a b, Around p o l r a b ∧ radius j ≤ elapsed a b ∧ elapsed a b ≤ D.J*(2*T) ∧
      Reached D j X o p (reserve σ M j) a b := by
  rcases le_total p.duration (2*T) with ht'|ht'
  · have le : 2*T ≤ D.J*(2*T) := le_mul_of_one_le_left
      ((radius_pos _).le.trans ht) (by linarith [D.shrink])
    refine ⟨p.first,p.last,z.full h.1,long,ht'.trans le,?_⟩
    rw [Reached,full_cut h.1]
    exact st
  obtain ⟨a,b,ha,h₁,h₂,h₃⟩ :=
    (g.raise (hr.trans ht)).descend (s:=D.S.B (radius j)) z.toCore z.short ht' hv
      (fun _ h' => (g.ready (hr.trans (ht.trans h'))).spare (ht.trans h'))
      (fun _ _ h' hlen => crossing_fits
        (A:=reserve σ M j _) (p:=p.restrict _ _)
        (g.ready (hr.trans (ht.trans hlen))).toFrame (z.crosses h' sl sr).1 (z.crosses h' sl sr).2)
      (fun _ _ h' => h.piece g.act.cut h'.left h'.right (h'.le z.toCore)
        (z.outside h').1 (z.outside h').2) st
  exact ⟨a,b,ha,ht.trans h₁,h₂,h₃⟩

lemma Regime.free_terminal (g : Regime D j X σ M U u) (hr : u ≤ radius j)
    (res : Resolution D R δ η) (big : D.L ≤ δ*radius j)
    (hm : M*G ≤ R) (lo : radius j ≤ T) (hi : T ≤ G*radius j)
    (hv : Anchor p o (M*D.S.W (radius j)))
    (st : Step D j X o T (reserve σ M j T) p) (w : ℝ) :
    Controlled p o D.v w (account D R*D.S.W (radius j)) (account D R*D.S.B (radius j))
      (δ*radius j) (η*D.S.W (radius j)) := by
  have hG : 1 ≤ G := (le_of_mul_le_mul_right (by simpa using lo.trans hi :
    1*radius j ≤ G*radius j) (radius_pos _))
  have cap := (reserve_hi j g.tune.one g.margin.pos.le st.ht0
    (lo.trans (le_mul_of_one_le_left st.ht0.le hG)) hi).trans hm
  have f : Measuring D j X T (reserve σ M j T) R :=
    ⟨st.toFrame,g.large,lo,hi.trans (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left (zero_le_one.trans hG) g.margin.one).trans hm) (radius_pos _).le),cap⟩
  have pr := st.limited st.small st.pace st.length st.eff
  exact f.control res big st.valid st.fit (st.strong st.valid st.fit st.box pr
    (hv.mono (f.near_width (g.above (hr.trans lo))))) pr w

end

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}

theorem Regime.long (g : Regime D j X σ M U u) (hr : u ≤ radius j)
    (res : Resolution D R δ η) (big : D.L ≤ δ*radius j)
    (hh : 1 ≤ H) (hk : K ≤ M) (hm : M*(D.J*(2*H)) ≤ R) (o : ZeroOption) :
    LongPaths X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j)) H K
      (account D R) δ η U := by
  intro p long _ sl sr h hx visit
  obtain ⟨d,hd,hdt,hds⟩ := visit
  have ht0 := (radius_pos j).trans_le (le_mul_of_one_le_left (radius_pos _).le hh)
  obtain ⟨l,r,z⟩ := central_exists h.1 ht0 hd hdt
  have hv : nearSite (M*D.S.W (radius j)) (p.site d) := le_trans hds
    (mul_le_mul_of_nonneg_right hk (D.phys.W_pos (radius_pos _)).le)
  have st := g.free_step hr h long hx sl sr ⟨d,hd,hv⟩
  have hi := z.keep d hd hdt
  have hu := (le_mul_of_one_le_left (radius_pos j).le hh).trans
    (le_mul_of_one_le_left ht0.le (by norm_num : (1:ℝ) ≤ 2))
  obtain ⟨a,b,ar,lo,hb,hf⟩ := g.free_cut hr h sl sr z hu ⟨d,hd,hi,hv⟩ st long
  apply control_around ar h.1 g.act.cut z.keep
  rw [← mul_assoc (2:ℝ) H,← mul_assoc D.J] at hb
  apply g.free_terminal hr res big hm lo hb _ hf
  have hd' := ar.on hd hi
  refine ⟨d,hd',?_⟩
  rw [cut_site g.act.cut h.1 ar.left ar.right hd'.2]
  exact hv

end

section
open Cell (AxisZ Copies RecordZ)
variable {X : AxisZ} {j N m : ℕ} {S : Scales} {V : ℝ → ℝ} {F : Shape}
  {D : Setup} {B₀ J σ L ρ ε M U A H K C Z gap n d e P t T : ℝ}

/-- No upper duration cutoff is needed. The polynomial bound U=n^P
enters just once, for the initial sites of the offered paths. -/
theorem regime_eventual (s : Sustained D σ d P)
    (hd : 0 < d) (hm : Margin D M) {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1) :
    ∀ᶠ n : ℝ in atTop, ∀ j, n^d ≤ radius j → ∀ X, Active D j X →
      Regime D j X σ M (n^P) (θ*radius j) := by
  obtain ⟨t₀,ht₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop D.L).and ((eventually_ge_atTop (1/θ)).and
      (((tendsto_rpow_atTop s.pos).eventually (eventually_ge_atTop M)).and s.cone)))
  filter_upwards [eventually_ge_atTop (1:ℝ),
    ((tendsto_rpow_atTop hd).const_mul_atTop hθ).eventually (eventually_ge_atTop t₀)]
    with n hn h
  intro j hj X hx
  have hh : t₀ ≤ θ*radius j := le_trans h (mul_le_mul_of_nonneg_left hj hθ.le)
  have hl := (ht₀ _ hh).1
  have hr := mul_le_of_le_one_left (radius_pos j).le h1
  have hL := hl.trans hr
  have big (t : ℝ) (ht : θ*radius j ≤ t) :
      reserve σ M j t ≤ t^(2*σ) ∧ SlowEnough D t (t^(2*σ)) := by
    obtain ⟨_,h₁,h₂,h₃⟩ := ht₀ t (hh.trans ht)
    exact ⟨reserve_small s.toTuning hθ j (D.unit.trans hL) ht h₁ h₂,h₃⟩
  refine ⟨hx,s.toTuning,hm,hL,hl,?_,?_⟩
  · intro t ht
    have ht' := zero_lt_one.trans_le (D.unit.trans (hl.trans ht))
    exact (big t ht).2.smaller
      (hm.pos.le.trans (reserve_lo j s.pos hm.pos.le ht')) (big t ht).1
  · intro t ht
    obtain ⟨he,hs⟩ := big t (hr.trans ht)
    exact ⟨t^(2*σ),he,power_sites s.pos s.power hn (hj.trans ht),hs⟩

end

end TetrominoDeposition.Shells.Variables.Square
