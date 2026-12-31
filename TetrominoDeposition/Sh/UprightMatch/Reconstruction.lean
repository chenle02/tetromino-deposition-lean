/-
Le Chen. T:sh-order, I14b. W2 of L:sh-i14: an ordinary path of the inner original from a
path of a changed assignment. Book, Chapter 20, with (L:sh-w2).
-/
module

public import TetrominoDeposition.Sh.UprightReconstructTarget
public import TetrominoDeposition.Sh.UprightMatch.Assemble

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match
open Cell (AxisZ Copies Tag fillAt)
open Shells Shells.Variables

universe u

section Range

variable {s : System} {S : Scales} {v r K D₀ L δ η τ : ℝ} {q : Bool → History}
  {b : Bool → ℝ} {i : Bool} {u z : History} {e C₁ : ℝ}

/-- A layer of |t| ≤ 8r beyond the last one shows the site of the last one. -/
lemma to_last {X : AxisZ} {o : ZeroOption} {p : History} {T : ℝ} (hp : p.Valid X o)
    {c : Layer} (lc : IsLayer o c) (h0 : p.first ≤ c) (hc : |time c| ≤ T)
    (hl : -T ≤ time p.last) :
    ∃ c', p.On o c' ∧ |time c'| ≤ T ∧ p.site c = p.site c' := by
  rcases le_total c p.last with g | g
  · exact ⟨c,⟨lc,h0,g⟩,hc,rfl⟩
  · exact ⟨p.last,on_last hp,
      abs_le.mpr ⟨hl,(Prod.Lex.monotone_fst _ _ g).trans (abs_le.mp hc).2⟩,site_late hp g⟩

/-- The rebuilt path stays within D₀ W on [-8r,8r]: outside [-r/2,r/2] it is a witness, and
the piece between has a bounded cost. -/
theorem rebuilt_range (hr : 0 < r) (hW : 0 ≤ S.W r) (hq : Witnesses s r (S.W r) (S.B r) K τ q b)
    (room : 8*r ≤ s.cut.1 ∧ 8*r ≤ s.rest) (hu : s.Runs none i u e) (hK : K ≤ D₀)
    (hL : L ≤ D₀)
    (o₁ : ∀ a ∈ Icc (q i).first (before (-(r/2))), u.site a = (q i).site a)
    (o₂ : ∀ a ∈ Icc (before (r/2)) (q true).last, u.site a = (q true).site a)
    (hz : Endpoints s.axis none (before (-(r/2))) (before (r/2))
      ((q i).site (before (-(r/2)))) ((q true).site (before (r/2))) z)
    (o₃ : ∀ a ∈ Icc (before (-(r/2))) (before (r/2)), u.site a = z.site a)
    (hT : Swaps.Controlled z none v (8*r) (L*S.W r) C₁ δ (η*S.W r)) {c : Layer}
    (lc : IsLayer none c) (hc : |time c| ≤ 8*r) : |(u.site c:ℝ)| ≤ D₀*S.W r := by
  have qf (J : Bool) : (q J).first = before (-s.cut.1) := (hq.runs J).1.2.1
  have ql (J : Bool) : (q J).last = before s.rest := (hq.runs J).1.2.2
  have uf : u.first = before (-s.cut.1) := hu.1.2.1
  have ul : u.last = before s.rest := hu.1.2.2
  obtain ⟨c',⟨l1,l2,l3⟩,h1,h2⟩ := to_last hu.1.1 lc
    (by rw [uf]
        exact Prod.Lex.le_iff.mpr ((show -s.cut.1 ≤ time c by
          linarith [(abs_le.mp hc).1]).lt_or_eq.imp id fun h => ⟨h,Fin.zero_le _⟩)) hc
    (by rw [ul]; change -(8*r) ≤ s.rest; linarith)
  rw [h2]
  rw [uf] at l2
  rw [ul] at l3
  have on (J : Bool) : (q J).On none c' := ⟨l1,by rw [qf]; exact l2,by rw [ql]; exact l3⟩
  have wit (J : Bool) := (hq.range J c' (on J) h1).trans (mul_le_mul_of_nonneg_right hK hW)
  rcases le_total c' (before (-(r/2))) with g | g
  · rw [o₁ c' ⟨by rw [qf]; exact l2,g⟩]
    exact wit i
  · rcases le_total (before (r/2)) c' with g' | g'
    · rw [o₂ c' ⟨g',by rw [ql]; exact l3⟩]
      exact wit true
    · rw [o₃ c' ⟨g,g'⟩]
      exact (hT.1 c' ⟨l1,by rw [hz.1.2.1]; exact g,by rw [hz.1.2.2]; exact g'⟩ h1).trans
        (mul_le_mul_of_nonneg_right hL hW)

end Range

variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'} {a : g.Last}
  {S : Scales} {v r D h θ : ℝ}

/-- An addition at the site of a path is a recorded step of the path. -/
lemma used_uses {Y : AxisZ} {o : ZeroOption} {p : History} {Q : Set (ℝ × Tag)} {x : ℝ}
    (hp : p.Valid Y o) (hQ : ∀ q ∈ Q, Launch Y q.1 q.2) (h : Used Q p x)
    (h1 : p.first ≤ before x) (h2 : after x ≤ p.last) : ∃ z, (x,z) ∈ Q ∧ p.Uses x z := by
  obtain ⟨e,he⟩ := h
  obtain ⟨d,hd,d1,d2⟩ := hp.2.2.2.2.2 (before x) (after x) (some (p.site (before x),e)) h1 h2
    (.inl ⟨x,e,hQ _ he,rfl,rfl,rfl⟩)
  exact ⟨_,he,d,hd,by rw [d1]; rfl,d2⟩

theorem rebuilds_at (paths : UprightPaths.{u}) (hz : Sizes g S r) (hD : c.D₁ ≤ D) (h1 : ξ ≤ 1)
    (h' : ξ' ≤ ξ) (h0 : 0 < h) (hh : h ≤ g.h₀) (hθ : 0 < θ) (hξθ : ξ' ≤ θ)
    (hDL : 4*c.L₀ < D) {q : Matching.Parameters}
    (qE : q.E = E) (qΦ : insert (c.K,c.A₀+1,θ/2) (g.tests D) ⊆ q.Φ) (qD₀ : c.D₀ ≤ q.D₀)
    (qL : E.bound c.K (c.A₀+1) ≤ q.D₀) (qD : q.D = D) (qξ : q.ξ = ξ)
    (qh : q.h = h) (qτ : q.τ = a.τ) (qe : q.e ≤ a.e) (qH : c.Hc D ≤ q.Hc) {σ : Fin 4 → ℝ}
    (hσ : ∀ i, 10*q.Hc ≤ σ i) : Matching.Rebuilds q S v r θ σ := by
  intro O L R Z Y F pts hP hC k l t ht opt ho J p e hp target hs
  have qΦ' : g.tests D ⊆ q.Φ := (Finset.subset_insert _ _).trans qΦ
  have eq := equipped paths hz h1 h' qE qΦ' qD₀ qD qξ qh qτ hP
  have A := assignedAt hz h1 h' qE qΦ' qD₀ qD qξ qh qτ hP hC qe qH h0 hh ht
  have hr := hz.r_pos
  have hB := hz.B_pos
  have hW0 : 0 < S.W r := zero_lt_one.trans_le hz.one
  have hW := hW0.le
  subst qE qD qξ qh
  have hT : ∀ o, AllPass g S v r q.D q.h R
      (assigned S r q.D (fillAt (hole S r q.D q.h) Z F) k l) o := fun o =>
    all_pass (fun o φ hφ => (hC.filled k l).2.2 o φ (qΦ' hφ)) hr.le hW o
  have hTl : Tested q.E q.Φ S v r q.h R (side l Z) := by
    have := (hP.admitted l l).2.2
    rwa [assigned_self] at this
  have hz₂ := (hTl.passes hr.le hW (qΦ (Finset.mem_insert_self _ _)) none).paths
  have hX : Alike t (assigned S r q.D (fillAt (hole S r q.D q.h) Y F) k l) t.axis :=
    ht.2.2.2.2
  have el (i : Fin 4) : chosen S v r (base O Z (owner i k l)) (guide O (owner i k l))
      (O.a (owner i k l)) i =
      joint S v r (base O Z k) (base O Z l) (guide O k) (guide O l) (O.a k) (O.a l) i := by
    fin_cases i <;> rfl
  have full := A.full (eq k) (eq l) hz hD h1 h' h0 hh hT
    (fun i => (mul_le_mul_of_nonneg_left qH (by norm_num)).trans (hσ i))
    (fun i => el i ▸ (eq (owner i k l)).allowed hz h1 h' i)
  have hp' := (onAxis_runs hX).mpr hp
  have hrest : t.rest = (O.system k).rest := by unfold System.rest; rw [ht.2.1,ht.2.2.2.1]
  -- the cost of p in terms of its score
  have cp : cost v p - e = v*((O.system k).rest+(O.system k).cut.1) - (e+pay p) := by
    have : p.duration = (O.system k).rest+(O.system k).cut.1 := by
      unfold History.duration
      rw [hp.1.2.1,hp.1.2.2,ht.2.2.2.1,hrest]
      change (O.system k).rest - -(O.system k).cut.1 = _
      ring
    unfold cost
    rw [this]
    ring
  have cm : classCost (base O Z k) v J - (∑ i, σ i)*S.B r =
      v*((O.system k).rest+(O.system k).cut.1) - target := by
    change v*((O.system k).rest+(O.system k).cut.1) - Windows.best (O.system k) J - _ = _
    simp only [target]
    ring
  obtain ⟨t₀,t₁,hu,-,rg,i,y,u,y0,ur,yb,yc,a1,a2,n1,n2,o1,o2,z,hzE,cz,o3⟩ :=
    full opt ho J p e hp' (by dsimp only; rw [cm,cp]; linarith)
  dsimp only at yc
  rw [cm,cp] at yc
  obtain ⟨r1,r2,-⟩ := (hP.ready k).room
  have room : 8*r ≤ (O.system k).cut.1 ∧ 8*r ≤ (O.system k).rest :=
    ⟨r1,show 8*r ≤ ((O.d k).H:ℝ)-(O.o k).1 by linarith⟩
  obtain ⟨r3,r4,-⟩ := (hP.ready l).room
  have roomₗ : 8*r ≤ (base O Z l).cut.1 ∧ 8*r ≤ (base O Z l).rest :=
    ⟨r3,show 8*r ≤ ((O.d l).H:ℝ)-(O.o l).1 by linarith⟩
  have pf : p.first = before (-(O.system k).cut.1) := by rw [hp.1.2.1,ht.2.2.2.1]
  have pl : p.last = before (O.system k).rest := by rw [hp.1.2.2,hrest]
  have uses {j : Fin 4} {x : ℝ} (hx : x ∈ strips r j) (hU : Used (seen S r q.D pts k l) p x) :
      Matching.UsesAt S r q.D pts k l j p x := by
    obtain ⟨x1,x2⟩ := abs_lt.mp (strip_between hx).2
    refine ⟨hx,used_uses hp'.1.1 (fun w hw => (A.adds w.1 w.2).mpr (.inr hw)) hU ?_ ?_⟩
    · rw [pf]
      exact Interior.cyl_before (by linarith)
    · rw [pl]
      exact PassageAgreement.after_le_before.mpr (by linarith)
  have K0 := c.K_one
  have hK₁ : c.K₁ ≤ c.K := by linarith [c.sites,c.ends,c.one₁]
  -- the piece of the rebuilt path between the inner strips
  have hη : 7*g.η ≤ 1 := by linarith [g.seven,g.small,g.posε]
  have tz (x : ℝ) (hx : |x| ≤ r/2) : nearTime (8*r) (before x) :=
    show |x| ≤ 8*r by linarith
  have wl := (eq l).small.wit
  have hzC := (hz₂ z hzE.1.1 (by rw [hzE.1.2.1]; exact tz _ (by rw [abs_neg,abs_of_pos (by linarith)]))
    (by rw [hzE.1.2.2]; exact tz _ (by rw [abs_of_pos (by linarith)]))
    (.inl (by
      rw [hzE.2.1]
      refine (wl.range i _ ⟨before_layer _ _,?_,?_⟩ (tz _ (by
        rw [abs_neg,abs_of_pos (by linarith)]))).trans (mul_le_mul_of_nonneg_right hK₁ hW)
      · rw [(wl.runs i).1.2.1]
        exact Interior.cyl_before (by linarith [roomₗ.1])
      · rw [(wl.runs i).1.2.2]
        exact Interior.cyl_before (by linarith [roomₗ.2])))).2.2
    (cz.trans (mul_le_mul_of_nonneg_right (by linarith) hB.le))
  have ζθ : a.ζ ≤ θ := by
    unfold Radii.Wide.Fine.Last.ζ
    linarith [a.tiny,g.small,g.posε]
  have fθ : g.η₀+g.η ≤ θ/2 := by linarith [g.join,g.seven,g.small,g.posε,g.pos]
  have lt {b₁ b₂ : Layer} (h : time b₁ < time b₂) : b₁ ≤ b₂ := Prod.Lex.le_iff.mpr (.inl h)
  have h16 : q.h*r ≤ 1/16*r := mul_le_mul_of_nonneg_right (hh.trans g.sixteenth.le) hr.le
  refine ⟨fun j => ⟨t₀ j,uses (hu j).1.1 (hu j).2.1.1⟩,fun b lb hb1 hb2 => ?_,
    i,u,O.a l i,(onAxis_runs (hP.sees l)).mp ur,⟨fun b lb hb => ?_,fun b lb hb => ?_,
    fun b lb hb => ?_⟩,?_⟩
  · refine (rg b lb (hb1 _ (uses (hu 1).1.2 (hu 1).2.1.2))
      (hb2 _ (uses (hu 2).1.1 (hu 2).2.1.1))).trans_lt ?_
    exact mul_lt_mul_of_pos_right (by linarith) hW0
  · rcases hb with ⟨b1,b2⟩ | ⟨b1,b2⟩
    · exact a1 b ⟨lt (show -(7/16*r) < time b by linarith),
        lt (show time b < -(q.h*r) by linarith)⟩
    · exact a2 b ⟨lt (show r/8 < time b by linarith),lt (show time b < 7/16*r by linarith)⟩
  · exact rebuilt_range hr hW wl roomₗ ur (c.tame₁.1.trans qD₀) qL o1 o2 hzE o3 hzC lb hb
  · -- at the cut the two faces of the time 0 are within θ/2
    have b0 : before 0 ≤ b := Prod.Lex.le_iff.mpr (.inr ⟨hb.symm,Fin.zero_le _⟩)
    have b1 : before (-(r/2)) ≤ before 0 := Interior.cyl_before (by linarith)
    have b2 : before (0:ℝ) ≤ before (r/2) := Interior.cyl_before (by linarith)
    have b3 : b ≤ before (r/2) := lt (show time b < r/2 by linarith)
    have nb : nearTime (8*r) b := show |time b| ≤ 8*r by rw [hb,abs_zero]; positivity
    have mv := (hzC.2 (before 0) b ⟨before_layer _ _,by rw [hzE.1.2.1]; exact b1,
        by rw [hzE.1.2.2]; exact b2⟩
      ⟨lb,by rw [hzE.1.2.1]; exact b1.trans b0,by rw [hzE.1.2.2]; exact b3⟩ b0
      (tz 0 (by rw [abs_zero]; positivity)) nb).2 (by
        rw [hb]
        change (0:ℝ)-0 ≤ _
        rw [sub_zero]
        exact mul_nonneg (q.E.d_pos K0 (by linarith [c.A₀_one]) (by linarith)).le hr.le)
    rw [← o3 b ⟨b1.trans b0,b3⟩,← o3 (before 0) ⟨b1,b2⟩] at mv
    have fW := mul_le_mul_of_nonneg_right fθ hW
    obtain ⟨m1,m2⟩ := abs_le.mp mv
    obtain ⟨m3,m4⟩ := abs_le.mp (n1.trans fW)
    obtain ⟨m5,m6⟩ := abs_le.mp (n2.trans fW)
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · have yb' : Windows.best (O.system l) i - (O.a l i + pay u) = y*S.B r := yb
    have := mul_le_mul_of_nonneg_right ζθ hB.le
    rw [yb']
    by_cases hij : i = J
    · simp only [hij,↓reduceIte] at yc ⊢
      linarith
    · simp only [hij,↓reduceIte] at yc ⊢
      linarith

/-- W2 from the finite searches of the bar. -/
theorem reconstruction (paths : UprightPaths.{u}) {G : ℝ → ℝ} (hS : S.Physical G) :
    Matching.Reconstruction S (G 0) := by
  intro E Dc _
  obtain ⟨c⟩ := radii E
  have hL : 1 ≤ E.bound c.K (c.A₀+1) := E.one_le c.K_one (by linarith [c.A₀_one])
  refine ⟨c.D₀+E.bound c.K (c.A₀+1),by linarith [c.one₀],fun D₀ h₀ =>
    ⟨max (max c.D₁ (Dc+4)) (max D₀ (4*c.L₀+1)),?_,(le_max_left _ _).trans (le_max_right _ _),
      fun D hD => ?_⟩⟩
  · exact (by linarith : Dc+3 < Dc+4).trans_le ((le_max_right _ _).trans (le_max_left _ _))
  have hD₁ : c.D₁ ≤ D := ((le_max_left _ _).trans (le_max_left _ _)).trans hD
  have hD₂ : 4*c.L₀+1 ≤ D := ((le_max_right _ _).trans (le_max_right _ _)).trans hD
  refine ⟨max (c.Hc D) (Dc+2),(by linarith : Dc+1 < Dc+2).trans_le (le_max_right _ _),
    fun Hc hH ξ hξ δ hδ θ hθ => ?_⟩
  obtain ⟨f⟩ := c.wide hξ.1
  obtain ⟨g⟩ := f.fine (lt_min hξ.1 hθ)
  obtain ⟨a⟩ := g.last
  obtain ⟨r₁,hr⟩ := sizes g hS
  refine ⟨insert (c.K,c.A₀+1,θ/2) (g.tests D),1,g.h₀,min a.e (δ/40),?_,one_pos,
    ⟨g.posh,g.sixteenth⟩,
    ⟨lt_min a.pose (by linarith [hδ.1]),(min_le_right _ _).trans_lt (by linarith [hδ.1])⟩,
    fun h hh e he => ⟨a.τ,max r₁ S.t₀,a.posτ,le_max_right _ _,fun r hr₀ ξ' w σ hσ => ?_⟩⟩
  · intro φ hφ
    rcases Finset.mem_insert.mp hφ with rfl | hφ
    · exact ⟨c.K_one,by linarith [c.A₀_one],by linarith⟩
    · exact g.tests_pos hD₁ φ hφ
  have hz := hr r ((le_max_left _ _).trans hr₀) ((le_max_right _ _).trans hr₀)
  exact rebuilds_at (a := a) paths hz hD₁ hξ.2 (min_le_left _ _) hh.1 hh.2 hθ (min_le_right _ _)
    (by linarith) rfl subset_rfl (by linarith) (by linarith [c.one₀]) rfl rfl rfl
    rfl (he.2.trans (min_le_left _ _)) ((le_max_left _ _).trans hH) hσ

/-- I14b. -/
theorem uprightReconstruct : UprightReconstruct.{u} := fun paths _ _ _ hS _ =>
  reconstruction paths hS

end TetrominoDeposition.Sh.Upright.MatchPort
