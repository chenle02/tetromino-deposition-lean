/- Le Chen. Allowing for the shift before choosing the short interval. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Setup

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Exchange.Match (Bounds Radii Sizes)

/- Adapted from Exchange/MatchChoice. Reserve two sites for the cut, then
choose the join error before the hole size, using the stricter movement bounds. -/
theorem square_radii (E : Bounds) : ∃ c : Radii E, 2 ≤ c.K₁ := by
  have a1 := E.one_le le_rfl (le_refl (1:ℝ))
  set K₁ := E.bound 1 1 + 1 with hK₁
  have a2 := E.one_le (show 1 ≤ K₁ by linarith) (le_refl (1:ℝ))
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
  refine ⟨{
    K₁ := K₁, Dc := Dc, K₀ := Dc+1, A₀ := A₀, K := K, A₂ := A₂, D₀ := D₀
    D₁ := D₀+Dc+3+2*E.bound (Dc+1) A₀+2*E.bound (Dc+1) 1+2*E.bound K 1+2*E.bound K A₂
    one₁ := by linarith, wit₁ := by linarith, two := by linarith, sites := by linarith
    offsets := by linarith, eq₀ := rfl, cost₀ := rfl, ends := by linarith
    middle := by linarith, wit := by linarith, cost₂ := rfl, one₀ := by linarith
    tame₁ := ⟨by linarith,by linarith⟩, tame := ⟨by linarith,by linarith⟩
    visit := by linarith
    box := ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩ },?_⟩
  change 2 ≤ K₁
  linarith

theorem square_fine {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} (f : c.Wide ξ) (h : 0 < ξ') :
    ∃ g : f.Fine ξ', 8*g.η₀ ≤ g.ε ∧ 4*g.η₀ ≤ E.d c.K 1 g.η := by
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
  obtain ⟨η₀,p₀,q₀⟩ := exists_between (lt_min (show 0 < ε/8 by positivity) (lt_min
    (show 0 < E.d c.K 1 (ε/7)/4 by positivity) (show 0 < f.δs/4 by linarith [f.δs_pos])))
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
  refine ⟨⟨ε,ε/7,η',η₀,h₀,p,by linarith,by linarith,by positivity,by linarith,p',by linarith,
    by linarith,p₀,by linarith,by linarith,by linarith,ph,r1,by linarith,r5.le,r7.le,by linarith⟩,?_⟩
  change 8*η₀ ≤ ε ∧ 4*η₀ ≤ E.d c.K 1 (ε/7)
  constructor <;> linarith

end TetrominoDeposition.Sh.SquareMatch.Join
