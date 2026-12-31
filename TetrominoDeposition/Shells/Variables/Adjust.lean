/-
Le Chen. Rounding displacements without losing a unit at each join. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.SumLower

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {X : AxisZ} {o : ZeroOption} {a b c : Layer} {M J v q s g D u w : ℝ}

/-- Every integer in a symmetric interval has an additive splitting
in the two child intervals. Neither summand changes sign. -/
lemma split_shift {l r j : ℤ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hj : |j| ≤ l+r) :
    ∃ i k : ℤ, |i| ≤ l ∧ |k| ≤ r ∧ i+k=j ∧ |(i:ℝ)| + |(k:ℝ)| = |(j:ℝ)| := by
  rw [abs_le] at hj
  refine ⟨max (-l) (min j l),j - max (-l) (min j l),?_,?_,?_,?_⟩
  · rw [abs_le]; omega
  · rw [abs_le]; omega
  · omega
  · exact_mod_cast (show |max (-l) (min j l)| + |j - max (-l) (min j l)| = |j| by
      simp only [abs_eq_max_neg]; omega)

def Bridge (X : AxisZ) (o : ZeroOption) (v : ℝ) (a b : Layer)
    (x : ℤ) (j : ℤ) (price : ℝ) :=
  ∃ p, Endpoints X o a b x (x+j) p ∧ p.cost v ≤ price

lemma Bridge.weaken {x j : ℤ} (h : Bridge X o v a b x j u) (hu : u ≤ w) :
    Bridge X o v a b x j w :=
  h.imp fun _ h => ⟨h.1,h.2.trans hu⟩

lemma Bridge.join {x i k : ℤ} (h : Bridge X o v a b x i u)
    (h' : Bridge X o v b c (x+i) k w) (hc : Cutting X) :
    Bridge X o v a c x (i+k) (u+w) := by
  obtain ⟨p,hp,cp⟩ := h
  obtain ⟨r,hr,cr⟩ := h'
  unfold Bridge
  rw [← add_assoc]
  refine ⟨_,join_endpoints hc hp hr,?_⟩
  rw [cost_join v (hp.1.2.2.trans hr.1.2.1.symm)]
  exact add_le_add cp cr

/-- Aim for displacement s times elapsed time at price g per unit
time. Keep integer capacity r to correct subsequent rounding. Every
shift j in the indicated range is allowed, with cost proportional to
its magnitude. The window is absolute. -/
def Adjust (X : AxisZ) (o : ZeroOption) (M J v q s g D : ℝ)
    (a b : Layer) (u : ℝ) : Prop :=
  let h := time b - time a
  ∃ i r : ℤ, 0 ≤ r ∧ |(i:ℝ) - s*h| ≤ u ∧ q*h ≤ (r:ℝ) + u ∧
    ∀ j : ℤ, |j| ≤ r → |(j:ℝ)| ≤ J →
      ∀ x : ℤ, |(x:ℝ)| + |s| * h + |(j:ℝ)| + u ≤ M →
        Bridge X o v a b x (i+j) (g*h + D*(|(j:ℝ)|+u))

lemma shift_window {x i j k t : ℤ} {h h' : ℝ} (hh0 : 0 ≤ h) (hh : 0 ≤ h') (hw : 0 ≤ w)
    (hi : |(i:ℝ)-s*h| ≤ u)
    (he : |(j:ℝ)|+|(k:ℝ)| = |(t:ℝ)|)
    (hx : |(x:ℝ)|+|s| * (h+h')+|(t:ℝ)|+(u+w) ≤ M) :
    |(x:ℝ)| + |s| * h + |(j:ℝ)| + u ≤ M ∧
    |((x+(i+j):ℤ):ℝ)|+|s| * h'+|(k:ℝ)|+w ≤ M := by
  push_cast
  have hb : |(i:ℝ)| ≤ |s| * h + u := by
    have h0 : |(i:ℝ)| ≤ |s*h| + |(i:ℝ)-s*h| := by
      simpa using abs_add_le (s*h) ((i:ℝ)-s*h)
    rw [abs_mul] at h0
    rw [abs_of_nonneg hh0] at h0; linarith
  constructor
  · linarith [abs_nonneg (k:ℝ),mul_nonneg (abs_nonneg s) hh]
  · linarith [abs_add_le (x:ℝ) ((i:ℝ)+j),abs_add_le (i:ℝ) (j:ℝ)]

end TetrominoDeposition.Shells.Variables
