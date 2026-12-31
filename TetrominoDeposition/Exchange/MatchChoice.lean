/-
Le Chen. The constants of `Joining`, in its order: the radii from the bounds of test 1;
the box D; given ξ the window w; given ξ' the list Φ of the triples and h₀; then τ and e; then
the size of r. No tolerance η of a triple depends on h, τ or e. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.MatchBoxSize
public import TetrominoDeposition.Exchange.MatchJoinTarget
public import TetrominoDeposition.Shells.Tilted.OneInterval

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Set Function
open Cell (Tag Copies fillAt)
open Shells Shells.Variables Shells.Lines

/-- The duration of test 1 at a triple, at most 1/4 as `Outside` asks. -/
def Bounds.d (E : Bounds) (K A η : ℝ) : ℝ := min (E.δ K A η) (1/4)

lemma Bounds.d_pos (E : Bounds) {K A η : ℝ} (hK : 1 ≤ K) (hA : 1 ≤ A) (hη : 0 < η) :
    0 < E.d K A η := lt_min (E.pos K A η hK hA hη) (by norm_num)

lemma Bounds.d_le (E : Bounds) (K A η : ℝ) : E.d K A η ≤ E.δ K A η := min_le_left _ _

lemma Bounds.d_quarter (E : Bounds) (K A η : ℝ) : E.d K A η ≤ 1/4 := min_le_right _ _

/-- The constants from E alone. K₁ is the site radius for the offsets, K₀ that for the joins
between the lines, with the cost A₀, and K that for the exteriors and the middle. A₂ is the
cost for the pieces carried to the changed clocks. -/
structure Radii (E : Bounds) where
  (K₁ Dc K₀ A₀ K A₂ D₀ D₁ : ℝ)
  one₁ : 1 ≤ K₁
  wit₁ : E.bound 1 1 ≤ K₁
  two : 2 ≤ Dc
  sites : 2*K₁+2 ≤ Dc
  offsets : E.bound K₁ 1 + 4 ≤ Dc
  eq₀ : K₀ = Dc+1
  cost₀ : A₀ = 9+6*Dc+2*E.bound K₀ 1
  ends : Dc+1 ≤ K
  middle : E.bound K₀ A₀ ≤ K
  wit : E.bound 1 1 ≤ K
  cost₂ : A₂ = 2*Dc+8+E.bound K 1
  one₀ : 1 ≤ D₀
  tame₁ : K₁ ≤ D₀ ∧ E.bound K₁ 1 ≤ D₀
  tame : K ≤ D₀ ∧ E.bound K 1 ≤ D₀
  visit : E.bound (E.bound K₀ A₀ + 2) 1 ≤ D₀
  box : D₀ < D₁ ∧ Dc+3 ≤ D₁ ∧ 2*E.bound K₀ A₀ < D₁ ∧ 2*E.bound K₀ 1 < D₁ ∧
    2*E.bound K 1 < D₁ ∧ 2*E.bound K A₂ < D₁

theorem radii (E : Bounds) : Nonempty (Radii E) := by
  have a1 := E.one_le le_rfl (le_refl (1:ℝ))
  set K₁ := E.bound 1 1 with hK₁
  have a2 := E.one_le a1 (le_refl (1:ℝ))
  set Dc := 2*K₁+2+(E.bound K₁ 1+4) with hDc
  have a3 := E.one_le (show 1 ≤ Dc+1 by linarith) (le_refl (1:ℝ))
  set A₀ := 9+6*Dc+2*E.bound (Dc+1) 1 with hA₀
  have a4 := E.one_le (show 1 ≤ Dc+1 by linarith) (show 1 ≤ A₀ by linarith)
  set K := Dc+1+E.bound (Dc+1) A₀+K₁ with hK
  have a5 := E.one_le (show 1 ≤ K by linarith) (le_refl (1:ℝ))
  set A₂ := 2*Dc+8+E.bound K 1 with hA₂
  have a6 := E.one_le (show 1 ≤ K by linarith) (show 1 ≤ A₂ by linarith)
  have a7 := E.one_le (show 1 ≤ E.bound (Dc+1) A₀ + 2 by linarith) (le_refl (1:ℝ))
  set D₀ := K+E.bound K₁ 1+E.bound K 1+E.bound (E.bound (Dc+1) A₀ + 2) 1 with hD₀
  exact ⟨{
    K₁ := K₁, Dc := Dc, K₀ := Dc+1, A₀ := A₀, K := K, A₂ := A₂, D₀ := D₀
    D₁ := D₀+Dc+3+2*E.bound (Dc+1) A₀+2*E.bound (Dc+1) 1+2*E.bound K 1+2*E.bound K A₂
    one₁ := a1, wit₁ := le_rfl, two := by linarith, sites := by linarith
    offsets := by linarith, eq₀ := rfl, cost₀ := rfl, ends := by linarith
    middle := by linarith, wit := by linarith, cost₂ := rfl, one₀ := by linarith
    tame₁ := ⟨by linarith,by linarith⟩, tame := ⟨by linarith,by linarith⟩
    visit := by linarith
    box := ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩ }⟩

namespace Radii

variable {E : Bounds} (c : Radii E)

lemma K_one : 1 ≤ c.K := by linarith [c.two,c.ends]
lemma K₀_one : 1 ≤ c.K₀ := by linarith [c.two,c.eq₀]
lemma A₀_one : 1 ≤ c.A₀ := by linarith [c.two,c.cost₀,E.one_le c.K₀_one (le_refl (1:ℝ))]
lemma A₂_one : 1 ≤ c.A₂ := by linarith [c.two,c.cost₂,E.one_le c.K_one (le_refl (1:ℝ))]

/-- The range of the middle, the bound of test 1 for the joins. -/
def L₀ : ℝ := E.bound c.K₀ c.A₀

lemma L₀_one : 1 ≤ c.L₀ := E.one_le c.K₀_one c.A₀_one

/-- The threshold of the savings. It depends on the box D, by the bound of test 1 at D+2. -/
def Hc (D : ℝ) : ℝ := 2+6*(3*E.bound (D+2) 1+2)+4*(c.Dc+1)

lemma Hc_large {D : ℝ} (hD : c.D₁ ≤ D) : c.Dc+1 < c.Hc D := by
  have := E.one_le (show 1 ≤ D+2 by linarith [c.box.2.1,c.two]) (le_refl (1:ℝ))
  unfold Hc
  linarith [c.two]

/-- The constants after ξ: the tolerance η₁ for the offsets and the lines, ηc for the
comparison through any site of the window, and the window w. -/
structure Wide (ξ : ℝ) where
  (η₁ ηc w : ℝ)
  pos₁ : 0 < η₁
  apart : 4*η₁ ≤ ξ
  posc : 0 < ηc
  errors : 200*ηc ≤ ξ
  pos : 0 < w
  quarter : w < 1/4
  near : 4*w ≤ E.d c.K 1 ηc

theorem wide {ξ : ℝ} (h : 0 < ξ) : Nonempty (c.Wide ξ) := by
  have h1 := E.d_pos c.K_one (le_refl (1:ℝ)) (show 0 < ξ/200 by positivity)
  have h2 := E.d_quarter c.K 1 (ξ/200)
  exact ⟨⟨ξ/4,ξ/200,E.d c.K 1 (ξ/200)/4,by positivity,by linarith,by positivity,by linarith,
    by positivity,by linarith,by linarith⟩⟩

end Radii

namespace Radii.Wide

variable {E : Bounds} {c : Radii E} {ξ : ℝ} (f : c.Wide ξ)

/-- The separation of the two lines, from the witnesses at the triple (K₁,1,η₁). -/
def δs : ℝ := E.d c.K₁ 1 f.η₁

lemma δs_pos : 0 < f.δs := E.d_pos c.one₁ le_rfl f.pos₁
lemma δs_quarter : f.δs ≤ 1/4 := E.d_quarter _ _ _

/-- The constants after ξ': the allowance ε, the tolerance η of the reconstruction, η' for the
motion of the witness between the windows, η₀ for the joins, and h₀. -/
structure Fine (ξ' : ℝ) where
  (ε η η' η₀ h₀ : ℝ)
  posε : 0 < ε
  small : 100*ε ≤ ξ'
  window : 4*ε ≤ f.w
  pos : 0 < η
  seven : 7*η ≤ ε
  pos' : 0 < η'
  move : 4*η' ≤ E.d c.K 1 η
  movec : 4*η' ≤ E.d c.K 1 f.ηc
  pos₀ : 0 < η₀
  join : η₀ ≤ ε
  join' : 2*η₀ ≤ E.d c.K 1 η
  lines : 4*η₀ ≤ f.δs
  posh : 0 < h₀
  sixteenth : h₀ < 1/16
  h_η : 2*h₀ ≤ E.d c.K 1 η
  h_η' : h₀ ≤ E.d c.K 1 η'
  h_ηc : h₀ ≤ E.d c.K 1 f.ηc
  h_η₀ : 2*h₀ ≤ E.d c.K₀ c.A₀ η₀

theorem fine {ξ' : ℝ} (h : 0 < ξ') : Nonempty (f.Fine ξ') := by
  have one := le_refl (1:ℝ)
  obtain ⟨ε,p,q⟩ := exists_between (lt_min (show 0 < ξ'/100 by positivity)
    (show 0 < f.w/4 by linarith [f.pos]))
  obtain ⟨q1,q2⟩ := lt_min_iff.mp q
  have d1 := E.d_pos c.K_one one (show 0 < ε/7 by positivity)
  have dc := E.d_pos c.K_one one f.posc
  obtain ⟨η',p',q'⟩ := exists_between (lt_min (show 0 < E.d c.K 1 (ε/7)/4 by positivity)
    (show 0 < E.d c.K 1 f.ηc/4 by positivity))
  obtain ⟨q3,q4⟩ := lt_min_iff.mp q'
  have d2 := E.d_pos c.K_one one p'
  obtain ⟨η₀,p₀,q₀⟩ := exists_between (lt_min p (lt_min
    (show 0 < E.d c.K 1 (ε/7)/2 by positivity) (show 0 < f.δs/4 by linarith [f.δs_pos])))
  obtain ⟨q5,q6⟩ := lt_min_iff.mp q₀
  obtain ⟨q7,q8⟩ := lt_min_iff.mp q6
  have d0 := E.d_pos c.K₀_one c.A₀_one p₀
  obtain ⟨h₀,ph,qh⟩ := exists_between (lt_min (show (0:ℝ) < 1/16 by norm_num) (lt_min
    (show 0 < E.d c.K 1 (ε/7)/2 by positivity) (lt_min d2 (lt_min dc
    (show 0 < E.d c.K₀ c.A₀ η₀/2 by positivity)))))
  obtain ⟨r1,r2⟩ := lt_min_iff.mp qh
  obtain ⟨r3,r4⟩ := lt_min_iff.mp r2
  obtain ⟨r5,r6⟩ := lt_min_iff.mp r4
  obtain ⟨r7,r8⟩ := lt_min_iff.mp r6
  exact ⟨⟨ε,ε/7,η',η₀,h₀,p,by linarith,by linarith,by positivity,by linarith,p',by linarith,
    by linarith,p₀,q5.le,by linarith,by linarith,ph,r1,by linarith,r5.le,r7.le,by linarith⟩⟩

end Radii.Wide

namespace Radii.Wide.Fine

variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} (g : f.Fine ξ')

open scoped Classical in
/-- The triples of test 1, for: the witnesses, the offsets, the comparison through any site,
the motion of the witness, the carried pieces, the reconstruction, the costs between the
lines, the joins, the visits near the cut, and the box. -/
def tests (D : ℝ) : Finset (ℝ × ℝ × ℝ) :=
  {(1,1,1),(c.K₁,1,f.η₁),(c.K,1,f.ηc),(c.K,1,g.η'),(c.K,c.A₂,1),(c.K,1,g.η),(c.K₀,1,1),
    (c.K₀,c.A₀,g.η₀),(c.L₀+2,1,1),(D+2,1,1)}

lemma tests_pos {D : ℝ} (hD : c.D₁ ≤ D) :
    ∀ φ ∈ g.tests D, 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2 := by
  have h1 := c.L₀_one
  have h2 : 1 ≤ D+2 := by linarith [c.box.2.1,c.two]
  intro φ hφ
  simp only [tests,Finset.mem_insert,Finset.mem_singleton] at hφ
  rcases hφ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨le_rfl,le_rfl,one_pos⟩
  · exact ⟨c.one₁,le_rfl,f.pos₁⟩
  · exact ⟨c.K_one,le_rfl,f.posc⟩
  · exact ⟨c.K_one,le_rfl,g.pos'⟩
  · exact ⟨c.K_one,c.A₂_one,one_pos⟩
  · exact ⟨c.K_one,le_rfl,g.pos⟩
  · exact ⟨c.K₀_one,le_rfl,one_pos⟩
  · exact ⟨c.K₀_one,c.A₀_one,g.pos₀⟩
  · exact ⟨by linarith,le_rfl,one_pos⟩
  · exact ⟨h2,le_rfl,one_pos⟩

/-- The last constants: the size τ of the o(1) terms and the error e of the lines. -/
structure Last where
  (τ e : ℝ)
  posτ : 0 < τ
  slack : 7*τ ≤ g.ε
  pose : 0 < e
  tiny : 20*e ≤ g.ε
  reach : 2*((1+c.Dc)*e) ≤ E.d c.K 1 g.η
  apart : 40*((1+c.Dc)*e) ≤ f.δs
  short : 2*e ≤ E.d c.K₀ c.A₀ g.η₀

theorem last : Nonempty g.Last := by
  have h0 : 0 < 1+c.Dc := by linarith [c.two]
  have h1 := E.d_pos c.K_one (le_refl (1:ℝ)) g.pos
  have h2 := E.d_pos c.K₀_one c.A₀_one g.pos₀
  have h3 := f.δs_pos
  have h4 := g.posε
  obtain ⟨e,p,q⟩ := exists_between (lt_min (show 0 < g.ε/20 by positivity) (lt_min
    (show 0 < E.d c.K 1 g.η/2/(1+c.Dc) by positivity) (lt_min
    (show 0 < f.δs/40/(1+c.Dc) by positivity)
    (show 0 < E.d c.K₀ c.A₀ g.η₀/2 by positivity))))
  obtain ⟨q1,q2⟩ := lt_min_iff.mp q
  obtain ⟨q3,q4⟩ := lt_min_iff.mp q2
  obtain ⟨q5,q6⟩ := lt_min_iff.mp q4
  have q7 := (lt_div_iff₀' h0).mp q3
  have q8 := (lt_div_iff₀' h0).mp q5
  exact ⟨⟨g.ε/7,e,by positivity,by linarith,p,by linarith,by linarith,by linarith,by linarith⟩⟩

end Radii.Wide.Fine

namespace Radii.Wide.Fine.Last

variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'} (a : g.Last)

/-- The error of the reconstruction and of the comparison through zero. -/
def ζ : ℝ := 4*a.e+5*g.ε

/-- The error of the comparison through any site of the window. -/
def ω : ℝ := 4*a.e+6*f.ηc+2*a.τ

lemma lines_error : 0 < (1+c.Dc)*a.e := mul_pos (by linarith [c.two]) a.pose

/-- The conditions of `ArraysAgree`, with the two errors. -/
theorem arrays (h' : ξ' ≤ ξ) : 0 ≤ a.ζ ∧ 8*(a.ζ+a.τ) < ξ' ∧ 0 ≤ a.ω ∧
    8*(a.ω+a.ζ+a.τ) < ξ ∧ (g.η₀+g.η)+f.w/5 ≤ f.w ∧ g.η₀+g.η ≤ 1 := by
  have h1 := g.posε; have h2 := a.posτ; have h3 := a.pose; have h4 := f.posc
  have h5 := g.small; have h6 := a.slack; have h7 := a.tiny; have h8 := f.errors
  have h9 := g.window; have h10 := g.join; have h11 := g.seven; have h12 := f.quarter
  unfold ζ ω
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- The conditions of `find_lines`, with the triples (K₀,1,1) and (K₀,A₀,η₀). -/
theorem found (h1 : ξ ≤ 1) (h' : ξ' ≤ ξ) :
    1+2*(c.Dc+(g.η+a.τ))+4*(c.Dc+a.e)+2*E.bound c.K₀ 1 ≤ c.A₀ ∧
    2*a.e ≤ E.d c.K₀ c.A₀ g.η₀ ∧ (1+c.Dc)*a.e ≤ E.d c.K 1 g.η ∧
    c.Dc+(1+c.Dc)*a.e ≤ c.K ∧ c.Dc+(1+c.Dc)*a.e ≤ c.K₀ ∧
    2*((1+c.Dc)*a.e)+g.η₀ < f.δs := by
  have h2 := g.small; have h3 := a.slack; have h4 := a.tiny; have h5 := g.seven
  have h6 := a.apart; have h7 := f.δs_quarter; have h8 := f.δs_pos; have h9 := a.lines_error
  have h10 := c.cost₀; have h11 := c.eq₀; have h12 := c.ends; have h13 := g.lines
  have h14 := a.reach; have h15 := g.posε
  exact ⟨by linarith,a.short,by linarith,by linarith,by linarith,by linarith⟩

/-- The conditions of `rebuild_lines`, for two offsets p, q at most Dc in absolute value. -/
theorem rebuilt (h1 : ξ ≤ 1) (h' : ξ' ≤ ξ) {h p q : ℝ} (hh : h ≤ g.h₀)
    (hp : |p| ≤ c.Dc) (hq : |q| ≤ c.Dc) :
    let d := min (E.d c.K 1 g.η) (E.d c.K₀ c.A₀ g.η₀)
    1-p-q+4*a.e+4*g.ε ≤ c.A₀ ∧ a.e ≤ d ∧ 2*h ≤ d ∧ d ≤ E.d c.K₀ c.A₀ g.η₀ ∧
      d ≤ E.d c.K 1 g.η ∧ d ≤ 1 ∧ g.η+a.τ ≤ g.ε ∧ c.L₀ ≤ c.K ∧
      (1+c.Dc)*a.e+g.η₀ ≤ E.d c.K 1 g.η := by
  intro d
  have h2 := g.small; have h3 := a.slack; have h4 := a.tiny; have h5 := g.seven
  have h6 := neg_le_of_abs_le hp; have h7 := neg_le_of_abs_le hq; have h8 := c.cost₀
  have h9 := E.one_le c.K₀_one (le_refl (1:ℝ)); have h10 := a.reach; have h11 := g.join'
  have h12 := a.short; have h13 := g.h_η; have h14 := g.h_η₀; have h15 := c.two
  have h16 := a.pose; have h17 := g.posε; have h18 := E.d_quarter c.K 1 g.η
  have h19 : a.e ≤ (1+c.Dc)*a.e := le_mul_of_one_le_left h16.le (by linarith)
  exact ⟨by linarith,le_min (by linarith) (by linarith),le_min (by linarith) (by linarith),
    min_le_right _ _,min_le_left _ _,(min_le_left _ _).trans (by linarith),by linarith,
    c.middle,by linarith⟩

/-- The conditions of `caught` and of `allowed₁` to `allowed₄`. -/
theorem lines (h1 : ξ ≤ 1) (h' : ξ' ≤ ξ) (D : ℝ) :
    3*E.bound (D+2) 1+a.τ+a.τ ≤ 3*E.bound (D+2) 1+2 ∧
    1+6*(3*E.bound (D+2) 1+2)+4*(c.Dc+a.e) < c.Hc D ∧ 2*a.τ+2*f.η₁ ≤ ξ ∧ f.δs ≤ 2 ∧
    a.τ ≤ ξ ∧ a.e < f.δs/20 := by
  have h2 := g.small; have h3 := a.slack; have h4 := a.tiny; have h5 := f.apart
  have h6 := f.δs_quarter; have h7 := a.apart; have h8 := g.posε; have h9 := a.pose
  have h10 := f.δs_pos
  have h11 : a.e ≤ (1+c.Dc)*a.e := le_mul_of_one_le_left h9.le (by linarith [c.two])
  unfold Radii.Hc
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

end Radii.Wide.Fine.Last

/-- The widths that all steps need: W exceeds a fixed number. -/
structure Sizes {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} (g : f.Fine ξ')
    (S : Scales) (r : ℝ) : Prop where
  r_pos : 0 < r
  B_pos : 0 < S.B r
  one : 1 ≤ S.W r
  window : 1 ≤ f.w/10*S.W r
  lines : 8 ≤ f.δs*S.W r
  middle : 8 ≤ E.d c.K 1 g.η*S.W r
  through : 8 ≤ E.d c.K 1 f.ηc*S.W r

theorem sizes {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} (g : f.Fine ξ')
    {S : Scales} {V : ℝ → ℝ} (hS : S.Physical V) :
    ∃ r₁ : ℝ, ∀ r, r₁ ≤ r → S.t₀ ≤ r → Sizes g S r := by
  have p1 : 0 < f.w/10 := by linarith [f.pos]
  have p2 := f.δs_pos
  have p3 := E.d_pos c.K_one (le_refl (1:ℝ)) g.pos
  have p4 := E.d_pos c.K_one (le_refl (1:ℝ)) f.posc
  obtain ⟨T,-,hT⟩ := Tilted.large_scale hS (1+1/(f.w/10)+8/f.δs+8/E.d c.K 1 g.η+
    8/E.d c.K 1 f.ηc)
  refine ⟨T,fun r h1 h2 => ?_⟩
  have h3 := hT r h1
  have q1 : 0 < 1/(f.w/10) := by positivity
  have q2 : 0 < 8/f.δs := by positivity
  have q3 : 0 < 8/E.d c.K 1 g.η := by positivity
  have q4 : 0 < 8/E.d c.K 1 f.ηc := by positivity
  have h4 : 1 ≤ S.B r := by linarith
  have h5 : S.B r ≤ S.W r := by
    change _ ≤ S.B r^2
    nlinarith
  exact ⟨hS.t₀_pos.trans_le h2,by linarith,by linarith,(div_le_iff₀' p1).mp (by linarith),
    (div_le_iff₀' p2).mp (by linarith),(div_le_iff₀' p3).mp (by linarith),
    (div_le_iff₀' p4).mp (by linarith)⟩

/-- What `Joining` says at one choice of the constants and one radius r. -/
def Joined (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (S : Scales)
    (v Dc D₀ D ξ ξ' w h τ δ Hc e r : ℝ) (σ : Fin 4 → ℝ) : Prop :=
  ∀ (Z : Copies) (L R : ℝ) (s : Bool → System), (∀ k, RegularAxis (side k Z)) →
    0 < L → 5*L ≤ τ * S.B r →
    (∀ k, (s k).axis = side k Z ∧ Original S r D₀ ξ ξ' w τ R (s k)) →
    Admitted E Φ S v r D h R Z →
  ∃ l : ∀ i : Fin 4, Bool → Fin (stripLines i) → Datum,
    (∀ i m, Allowed Dc δ (stripSpan i) (l i m)) ∧
  ∀ (Z' f : Copies) (pts : Bool → Set (ℝ × Tag)), Added S r D pts Z Z' →
    Admitted E Φ S v r D h R (fillAt (hole S r D h) Z f) →
    Lined S v r D e Hc σ pts l (fillAt (hole S r D h) Z' f) →
    ∀ (k k' : Bool) (t : System), t.Admissible →
      t.hor = (s k).hor → t.list = (s k).list → t.cut = (s k).cut →
      t.axis = assigned S r D (fillAt (hole S r D h) Z' f) k k' →
      Agrees (windows S r D h w) L (s k') t ∧
        ∀ J, |t.best J - (s k).best J - (∑ i, σ i) * S.B r| ≤ S.B r

/-- `Joining` from its last part at the constants chosen here. -/
theorem joining_of {S : Scales} {V : ℝ → ℝ} (hS : S.Physical V)
    (H : ∀ (E : Bounds) (c : Radii E) (D : ℝ), c.D₁ ≤ D → ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 →
      ∀ (f : c.Wide ξ) (ξ' : ℝ), 0 < ξ' → ξ' ≤ ξ → ∀ (g : f.Fine ξ') (h : ℝ), 0 < h →
      h ≤ g.h₀ → ∀ (a : g.Last) (r : ℝ), Sizes g S r → ∀ σ : Fin 4 → ℝ,
      (∀ i, 10*c.Hc D ≤ σ i) →
      Joined E (g.tests D) S (V 0) c.Dc c.D₀ D ξ ξ' f.w h a.τ f.δs (c.Hc D) a.e r σ) :
    Joining S (V 0) := by
  intro E
  obtain ⟨c⟩ := radii E
  refine ⟨c.Dc,c.D₀,c.D₁,c.two,c.one₀,c.box.1.le,by linarith [c.box.2.1],
    fun D hD ξ h0 h1 => ?_⟩
  obtain ⟨f⟩ := c.wide h0
  refine ⟨f.w,f.pos,f.quarter,fun ξ' h0' h' => ?_⟩
  obtain ⟨g⟩ := f.fine h0'
  refine ⟨g.tests D,g.h₀,g.tests_pos hD,g.posh,g.sixteenth,fun h hh hh' => ?_⟩
  obtain ⟨a⟩ := g.last
  obtain ⟨r₁,hr⟩ := sizes g hS
  exact ⟨a.τ,a.posτ,f.δs,c.Hc D,a.e,f.δs_pos,by linarith [f.δs_quarter],c.Hc_large hD,a.pose,
    (a.lines h1 h' D).2.2.2.2.2,r₁,fun r h2 h3 σ hσ =>
      H E c D hD ξ h0 h1 f ξ' h0' h' g h hh hh' a r (hr r h2 h3) σ hσ⟩

end TetrominoDeposition.Exchange.Match
