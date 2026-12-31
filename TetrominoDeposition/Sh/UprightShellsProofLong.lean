/-
Le Chen. T:sh-order, I10g, P:sh-bar-count IV.2. Book, Chapter 20. Localization and
control of paths from arbitrary finite lists. Adapted from Shells.Variables, modules Localize,
FreeStart, FreeCut, Long.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofDescent

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.BarSwap

section Localize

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

end Localize

section FreeStart

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}

lemma Offered.upper (h : Offered X o D.v (D.S.B (radius j)) p)
    (f : Frame D j X p.duration A) (sm : SlowEnough D p.duration A)
    (fit : Fits p p.duration (A^D.N*p.duration)) (long : radius j ≤ p.duration)
    (hx : nearSite (A^D.N*D.S.W p.duration) p.start) :
    p.uprightCost D.v ≤ 2*(A^3*D.S.B p.duration) := by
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
  have hu : p.uprightCost D.v ≤ 2*(B^3*D.S.B p.duration) := by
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

end FreeStart

section FreeCut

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
    Sh.Upright.Swaps.Controlled p o D.v w (account D R*D.S.W (radius j)) (account D R*D.S.B (radius j))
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

end FreeCut

section Long

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}

theorem Regime.long (g : Regime D j X σ M U u) (hr : u ≤ radius j)
    (res : Resolution D R δ η) (big : D.L ≤ δ*radius j)
    (hh : 1 ≤ H) (hk : K ≤ M) (hm : M*(D.J*(2*H)) ≤ R) (o : ZeroOption) :
    Sh.Upright.Swaps.LongPaths X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j)) H K
      (account D R) δ η U := by
  intro m site offer sites p long _ sl sr he visit
  obtain ⟨h,hx⟩ := Competes.offered he D.v sites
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
  apply Around.control ar h.1 g.act.cut z.keep
  rw [← mul_assoc (2:ℝ) H,← mul_assoc D.J] at hb
  apply g.free_terminal hr res big hm lo hb _ hf
  have hd' := ar.on hd hi
  refine ⟨d,hd',?_⟩
  rw [cut_site g.act.cut h.1 ar.left ar.right hd'.2]
  exact hv

end Long

end TetrominoDeposition.Shells.Variables.BarSwap
