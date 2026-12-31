/-
Le Chen. T:sh-order, I13e–g. D1. Conditioning the old clocks in one box. Book, Chapter
20. Adapts Sh.AnchorCrossings.OneBox.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.CoreData
public import TetrominoDeposition.Sh.UprightCrossings.ReturnMass
public import TetrominoDeposition.Sh.UprightCrossings.ComposeOne

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree Allowed)

open Variables (Scales)
open Diameter (Region)
open Filter
open scoped ENNReal
open Lines (Change Coupled)
namespace Panels

variable {p : Panels} {ι V : Type} [MeasurableSpace V] {Θ : Measure (ι → Clock)}
  [IsProbabilityMeasure Θ] {ν : Measure V}
  {μ : Measure AxisZ} {g : ℝ → ℝ}
  {Φ : ℝ → ℝ → ℝ} {q C δ M u : ℝ} {k : ℕ}

def Conditioning (μ : Measure AxisZ) (ν : Measure V) : Prop :=
  ∀ R : Region, R.lo < R.hi → R.sites.Finite → ∀ E : Set AxisZ,
    MeasurableSet E → R.Local (fun X => X ∈ E) → R.Increasing E → 0 < μ E →
    ∃ (U : Clock → V → Points) (f : Clock → V → Clock),
      Change R U f ∧ (∀ X x u, u ∈ U X x → u.2.2 = true) ∧
      ∀ Q : Region, Q.lo ≤ R.lo → R.hi ≤ Q.hi → R.sites ⊆ Q.sites →
      ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 4 →
      ∀ (Θ : Measure (ι → Clock)) [IsProbabilityMeasure Θ], Coupled Θ μ Q →
        (∀ᵐ w ∂Θ.prod ν, ∀ i, Adds (U (w.1 i) w.2) (w.1 i) (f (w.1 i) w.2) ∧
          (f (w.1 i) w.2).1 ∈ E) ∧
        (Θ.prod ν).map (fun w i => f (w.1 i) w.2) ≤ (μ E)⁻¹ • Θ

def back (p : Panels) (b : p.Idx) (Y : AxisZ) : Prop :=
  let Q := p.region b
  let x := p.x b.2.1
  ∃ h : History, h.Across Y none (before Q.lo) (before Q.hi) ∧
    h.start = x ∧ h.finish = x ∧ h.Confined none Q.sites ∧
    cost p.v h ≤ -(p.b.H b.2.2 * p.S.B p.s)

def density (p : Panels) (M : ℝ) (b : p.Idx) := Real.exp (M*(p.b.H b.2.2)^2)

structure BoxTrial (p : Panels) (μ : Measure AxisZ) (M : ℝ) (ν : Measure V) (b : p.Idx) where
  U : Clock → V → Points
  f : Clock → V → Clock
  ch : Change (p.region b) U f
  mark : ∀ X x u, u ∈ U X x → u.2.2 = true
  E : Set AxisZ
  meas : MeasurableSet E
  loc : (p.region b).Local (fun X => X ∈ E)
  gain : ∀ Y, RegularAxis Y → Y ∈ E → p.back b Y
  law : ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 4 →
    ∀ (Θ : Measure (ι → Clock)) [IsProbabilityMeasure Θ], Coupled Θ μ p.core →
      (∀ᵐ w ∂Θ.prod ν, ∀ i, Adds (U (w.1 i) w.2) (w.1 i) (f (w.1 i) w.2) ∧
        (f (w.1 i) w.2).1 ∈ E) ∧
      (Θ.prod ν).map (fun w i => f (w.1 i) w.2) ≤ ENNReal.ofReal (p.density M b) • Θ

/-- No measurability of the raw proposals is required. Read the new launches
when applying the change to the clocks restricted to the sites of the box. -/
def BoxTrial.pts {b : p.Idx} (w : p.BoxTrial μ M ν b) := Compose.onePoints (p.region b) w.f

def Boxes (p : Panels) (μ : Measure AxisZ) (A : ℝ) : Prop :=
  ∀ i : Bool, ∀ (a : ℝ) (z : ℤ),
    let Q := Region.mk a (a+p.s/4) (siteWindow z (p.Dbox*p.S.W p.s))
    ∃ F : Set AxisZ, MeasurableSet F ∧ Q.Local (fun X => X ∈ F) ∧ Q.Increasing F ∧
      Real.exp (-A*(p.b.H i)^2) ≤ μ.real F ∧
      ∀ X, RegularAxis X → X ∈ F → Return p.v a (p.s/4) (p.Dbox*p.w) (p.b.H i*p.S.B p.s) z X

lemma one_box {A c : ℝ} (fit : p.Fit c M δ) (ha : A ≤ M) (hb : p.Boxes μ A)
    (hc : Conditioning μ ν) (b : p.Idx) : Nonempty (p.BoxTrial μ M ν b) := by
  have et : (p.region b).lo+p.s/4 = (p.region b).hi := by
    simp only [region,box]
    ring
  obtain ⟨E,hm,hl,hi,hp,hg⟩ := hb b.2.2 (p.region b).lo (p.x b.2.1)
  have eq : Region.mk (p.region b).lo ((p.region b).lo+p.s/4)
      (siteWindow (p.x b.2.1) (p.Dbox*p.S.W p.s)) = p.region b := by
    rw [et]
    simp [region,box,w]
  rw [eq] at hl hi
  have hpos : 0 < μ E := ENNReal.toReal_pos_iff.mp ((Real.exp_pos _).trans_le hp) |>.1
  obtain ⟨U,f,hf,hh,hw⟩ := hc (p.region b)
    (et ▸ (show (p.region b).lo < (p.region b).lo+p.s/4 from
      lt_add_of_pos_right _ (by have := fit.hs; positivity)))
    (Diameter.site_finite _ _) E hm hl hi hpos
  refine ⟨U,f,hf,hh,E,hm,hl,?_,?_⟩
  · intro Y hy he
    obtain ⟨l,h₁,h₂,h₃,h₄,h₅⟩ := hg Y hy he
    unfold Diameter.panel at h₁
    rw [et] at h₁
    exact ⟨l,h₁,h₂,h₃,by simpa [region,box] using h₄,h₅⟩
  · intro ι _ hι Θ _ hΘ
    obtain ⟨h₁,h₂,h₃⟩ := fit.region_sub b
    obtain ⟨hu,hd⟩ := hw p.core h₁ h₂ h₃ ι hι Θ hΘ
    have hx : (p.density M b)⁻¹ ≤ μ.real E := by
      rw [density,← Real.exp_neg]
      exact le_trans (Real.exp_le_exp.mpr (by rw [neg_mul]; gcongr)) hp
    have hy : (μ E)⁻¹ ≤ ENNReal.ofReal (p.density M b) := by
      rw [← inv_inv (ENNReal.ofReal _),ENNReal.inv_le_inv,← ENNReal.ofReal_inv_of_pos
        (show 0 < p.density M b from Real.exp_pos _)]
      exact (ENNReal.ofReal_le_ofReal hx).trans ENNReal.ofReal_toReal_le
    exact ⟨hu,hd.trans (fun Z => mul_le_mul_left hy _)⟩

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
