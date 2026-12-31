/-
Le Chen. T:sh-order, I13e–g. D3. The extra deterministic inequalities and separation in
the whole panel. Book, Chapter 20. Adapts Sh.AnchorCrossings.Placed.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.PanelOrder
public import TetrominoDeposition.Shells.Lines.Clusters
public import TetrominoDeposition.Shells.Lines.Used
public import TetrominoDeposition.Shells.Lines.Ends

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

variable {e H : ℝ} {k : ℕ} {z : Fin k → Datum}

def rate (p : Panels) := 4*p.b.R₁*p.S.B p.s
def cap (p : Panels) (H : ℝ) := (H+2*p.D+10)*p.S.B p.r
def toll (p : Panels) := p.b.L*p.S.B p.s
def loss (p : Panels) := (6*p.b.R₂+2*p.b.L)*p.S.B p.s

structure Fine (p : Panels) (c C δ e H θ : ℝ) : Prop extends p.Fit c C δ where
  he : 0 < e
  heδ : e < δ/20
  hH : p.D+1 < H
  hd' : p.d ≤ 1
  boxSize : (p.Dbox+p.D+2)*p.w ≤ e/4*p.S.W p.r
  small : p.loss + 2*p.toll ≤ e/2*p.S.B p.r
  hθ : 0 < θ
  short : θ < 1/2
  slope : p.D*θ ≤ e/8
  save : p.cap H + 2*p.rate ≤ 3*p.b.R₁*p.S.B p.s*(θ*p.K)
  disp : ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ θ*p.K →
    (p.cap H+2*p.rate)*p.S.B (n*p.s) ≤ c*(e/4)*p.S.W p.r

variable {θ : ℝ}

def Close (p : Panels) (l : Datum) (e t : ℝ) (x : ℤ) : Prop :=
  |((x:ℝ)-p.z)/p.S.W p.r-l.at p.d ((t-p.a)/p.r)| ≤ e

lemma Fine.separate (f : p.Fine c C δ e H θ) (hz : Allowed p.D δ p.d z)
    {i j : Fin k} {t : ℝ} {x : ℤ} (ha : p.a ≤ t) (hb : t ≤ p.a+p.d*p.r)
    (hi : p.Close (z i) (δ/10) t x) (hj : p.Close (z j) (δ/10) t x) : i = j := by
  have hu : (t-p.a)/p.r ∈ Icc 0 p.d :=
    ⟨div_nonneg (sub_nonneg.mpr ha) f.hr.le,(div_le_iff₀ f.hr).mpr (by linarith)⟩
  have hd : 0 < δ := by linarith [f.he,f.heδ]
  obtain ⟨hi₁,hi₂⟩ := abs_le.mp hi
  obtain ⟨hj₁,hj₂⟩ := abs_le.mp hj
  rcases lt_trichotomy i j with h|h|h
  · linarith [Lines.at_separated f.hd hz h hu]
  · exact h
  · linarith [Lines.at_separated f.hd hz h hu]

lemma Fine.enlarged (f : p.Fine c C δ e H θ) (hl : p.Admits l) {j : ℕ}
    {x : ℤ} {t : ℝ} (ha : p.face j ≤ t) (hb : t ≤ p.face j+p.s)
    (hx : |(x:ℝ)-p.x (p.nearest l j)| ≤ p.Dbox*p.w+1) :
    p.Close l (e/4) t x := by
  have ht : (t-p.a)/p.r ∈ Icc (p.scaled j) (p.scaled (j+1)) := by
    rw [← f.scale,← f.scale,face_succ]
    exact ⟨div_le_div_of_nonneg_right (sub_le_sub ha le_rfl) f.hr.le,
      div_le_div_of_nonneg_right (sub_le_sub hb le_rfl) f.hr.le⟩
  have hn := abs_le.mp (f.near hl ht)
  have hi := abs_le.mp hx
  unfold Close
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ f.hWr,sub_le_iff_le_add,div_le_iff₀ f.hWr]
  constructor <;> linarith [f.boxSize,f.hw]

lemma Fine.relax (f : p.Fine c C δ e H θ) : e ≤ δ/10 := by linarith [f.he,f.heδ]

lemma Fine.close_hit (f : p.Fine c C δ e H θ) (hl : p.Admits l)
    {u : ℕ → ℝ} {U : p.Idx → Points} (hs : p.Samples U)
    {q : ℝ × Tag} (hq : q ∈ p.changes l u U) {x : ℤ} (hx : |(x:ℝ)-q.2.1| ≤ 1) :
    p.a ≤ q.1 ∧ q.1 ≤ p.a+p.d*p.r ∧ p.Close l (e/4) q.1 x := by
  obtain ⟨b,hb,-,hu⟩ := hq
  obtain ⟨h₁,h₂⟩ := hs.inside f.hs hu
  have h₃ : p.a ≤ p.face b.1 := by
    simpa [face] using (face_mono f.hs).monotone (Nat.zero_le b.1.val)
  refine ⟨h₃.trans h₁.le,h₂.le.trans ((face_succ p b.1).symm.le.trans (f.le_end b.1.isLt)),
    f.enlarged hl h₁.le h₂.le ?_⟩
  rw [← hb]
  exact (hs.hit_point hu (k := before q.1) (.inl rfl) rfl hx).2.2

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
