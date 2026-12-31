/-
Le Chen. A fast inner segment costs at least half its own dual price in excess. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Variables.Bounded

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

def displacement (p : History) := (p.finish:ℝ) - p.start

def PriceAt (D : Setup) (p : History) := D.F.Φ p.duration (displacement p)

lemma jump_total (hp : p.Valid X o) :
    jump p p.first p.last = displacement p := by
  rw [jump, at_first hp]
  rfl

lemma speed_split (D : Setup) {r s t x y z v w : ℝ}
    (hr : 0 ≤ r) (hs : 0 < s) (ht : 0 ≤ t)
    (h1 : v*(r+s+t) = x+y+z) (h2 : w*s = y)
    (hv : |v| ≤ D.F.δ) (hw : D.B₀*|v| ≤ |w|) :
    D.F.Φ (r+s+t) (x+y+z) + D.F.Φ s y / 2 ≤
      D.F.Φ r x + D.F.Φ s y + D.F.Φ t z := by
  obtain ⟨m,hm⟩ := D.shape.support v hv
  have left := D.shape.support_all (fun w => (hm w).1) hr x
  have right := D.shape.support_all (fun w => (hm w).1) ht z
  have middle := mul_le_mul_of_nonneg_left ((hm w).2 hw) hs.le
  rw [← h1,D.shape.at_speed (by linarith) v,← h2,D.shape.at_speed hs.le w]
  linarith only [left,right,middle,congrArg (m*·) h1,congrArg (m*·) h2]

lemma compare_speed (D : Setup) {s t x y : ℝ} (hs : 0 < s)
    (eq : D.J*s = t) (h : D.B₀ * |x/t| ≤ |y/s|) :
    D.F.Φ t x ≤ D.J * D.F.Φ s y := by
  have ht := eq ▸ mul_pos D.J_pos hs
  have h1 := (le_mul_of_one_le_left (abs_nonneg _) D.big.le).trans h
  have h2 := D.shape.mono_speed D.even zero_le_one h1
  rw [D.shape.at_ratio ht x,D.shape.at_ratio hs y,← mul_assoc,eq]
  exact mul_le_mul_of_nonneg_left h2 ht.le

lemma curvature (D : Setup) (hp : p.Valid X o)
    (ha : p.On o a) (hb : p.On o b) (hs : 0 < elapsed a b)
    (hv : |displacement p / p.duration| ≤ D.F.δ)
    (hw : D.B₀ * |displacement p / p.duration| ≤ |jump p a b / elapsed a b|) :
    PriceAt D p + D.F.Φ (elapsed a b) (jump p a b) / 2 ≤
      D.F.Φ (elapsed p.first a) (jump p p.first a) +
      D.F.Φ (elapsed a b) (jump p a b) + D.F.Φ (elapsed b p.last) (jump p b p.last) := by
  have hd : elapsed p.first a + elapsed a b + elapsed b p.last = p.duration := by
    unfold elapsed History.duration; ring
  have hx : jump p p.first a + jump p a b + jump p b p.last = displacement p := by
    rw [← jump_total hp]
    unfold jump; ring
  have hr := sub_nonneg.mpr (time_mono ha.2.1)
  have ht := sub_nonneg.mpr (time_mono hb.2.2)
  have hT : 0 < p.duration := hd ▸ add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos hr hs) ht
  have h := speed_split D (x:=jump p p.first a) (y:=jump p a b) (z:=jump p b p.last)
    hr hs ht (by rw [hd,hx,div_mul_cancel₀ _ hT.ne']) (div_mul_cancel₀ _ hs.ne') hv hw
  rw [hd,hx] at h
  exact h

end TetrominoDeposition.Shells.Variables
