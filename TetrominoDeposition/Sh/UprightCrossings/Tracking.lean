/-
Le Chen. T:sh-order, I13e–g. D2. Deterministic tracking, Chapter 20. Book, Chapter 20.
Adapts Sh.AnchorCrossings.Tracking.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Ordinary
public import TetrominoDeposition.Sh.UprightCrossings.Consistent
public import TetrominoDeposition.Sh.UprightCrossings.Balance

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells Shells.CuttingPlanarity
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree More Allowed)
namespace Panels

variable {p : Panels} {l : Datum} {c C δ : ℝ}

variable {X Y : Clock} {U : p.Idx → Points} {u : ℕ → ℝ} {j : ℕ}

lemma Fit.bounds (f : p.Fit c C δ) (hl : p.Admits l) (hs : p.Samples U)
    (hx : p.Single U X) (hi : p.input c X.1) (ha : Adds (p.changes l u U) X Y)
    (h₀ : u 0 = 0) (hm : ∀ i ≤ p.K, p.minimum δ l Y.1 i (u i)) : p.Bounds l C u := by
  have upper (n : ℕ) (hn : n < p.K) :
      u (n+1)-u n ≤ -((p.b.H (p.selected l u n)-2*p.b.L)*p.S.B p.s) := by
    obtain ⟨r,⟨hr,hr₁,hr₂,ht⟩,hc⟩ := f.forward hl hs hx hi ha hn (hm n hn.le)
    have h := (hm (n+1) hn).2 (show cost p.v r ∈ _ from ⟨r,hr,hr₁,hr₂,ht,rfl⟩)
    linarith only [h,hc]
  have chain (m n : ℕ) (hmn : m ≤ n) (hn : n ≤ p.K) :
      u n + 2*((n:ℝ)-m)*(p.b.L*p.S.B p.s) ≤ u m := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      have hp := mul_le_mul_of_nonneg_right (f.price (p.selected l u n)).2 f.hB.le
      push_cast
      linarith only [ih (Nat.le_of_succ_le hn),upper n hn,hp]
  intro n hn
  refine ⟨?_,upper n hn⟩
  obtain ⟨r,hr,hr₁,_,ht,hcost⟩ := (hm (n+1) hn).1
  have more : More X.1 Y.1 (p.changes l u U) := ⟨hs.fin l u,ha.2,Y.2⟩
  have hM (m : ℕ) : 0 ≤ p.charge n m :=
    mul_nonneg (by positivity) f.unit_nonneg
  have hR := mul_nonneg (f.price (p.selected l u n)).1 f.hB.le
  obtain ⟨m,hme,hlo⟩ := step_lower (n := n) (V := u) (y := p.port l) (v := p.v)
    (cutting Y.1) more f.hs f.unit_nonneg h₀.le hM hR
    (fun m _ h q hq hq' hs' he => (hm m (h.trans hn.le)).2 ⟨q,hq,hs',he,hq',rfl⟩)
    (fun j hj q hq h₁ h₂ i hd => by
      obtain ⟨w,hw,hs',he,hw',hc⟩ := f.leave hl hs hi ha (hj.trans hn) q hq h₁ h₂ i hd
      exact ⟨w,hw,hw',hs',he,hc⟩) (f.old hl hi hn) (f.box_lower hl hn hs hx ha) hr ht hr₁
  unfold charge at hlo
  rw [Nat.cast_sub hme] at hlo
  have hC := mul_le_mul_of_nonneg_right f.hC f.unit_nonneg
  linarith only [chain m n hme hn.le,hlo,hC,hcost]

/-- D2 under numerical scale separation. No distributional premise. -/
theorem Fit.track (f : p.Fit c C δ) : p.track c C δ := by
  intro ι _ hι _ X hi he U hs hx l hl
  let i := Classical.choice hι
  have h : p.Admits l := hl.1 0
  have hs' : p.Samples U := hs
  have hx' (k : ι) : p.Single U (X k) := fun b => hx b k
  obtain ⟨u,Y,ha,h₀,hm⟩ := f.consistent h hs' (hx' i) (hi i)
  have hb := f.bounds h hs' (hx' i) (hi i) ha h₀ hm
  exact ⟨u,h₀,fun k => f.shared h hs' (hx' k) (he i k) ha hm,
    f.balance h h₀ hb,fun j hj => ⟨f.grid h hj,hb j hj⟩⟩

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
