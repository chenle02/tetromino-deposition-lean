/-
Le Chen. The moving prefix box over the grid and over all integer boxes. Book, Chapter 14.
Outer probabilities suffice.
-/
module

public import TetrominoDeposition.Speed.RaysPaths.Splice

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
namespace TetrominoDeposition.Speed.RaysPaths
open Graphical Cell Ages AffineTails

universe v
variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

structure Test (X : Diagram Ω) (u ν h D W A M C c : ℝ) (t : Time) (m : ℕ) : Prop where
  hd : 1 ≤ D
  hw : 0 ≤ W
  hw' : W ≤ 2*D
  ha : 1 ≤ A
  hh : 0 < h
  hc : 0 < c
  hC : 0 < C
  hm : (m:ℝ) ≤ M*D
  fresh : ∀ a ≤ t, ∀ b i : ℤ, X.law.real
    (bad X u ν h D W A a t m b i (width (reach h A) D)) ≤ 1/2
  fixed : ∀ j z : ℝ, 1 ≤ z → X.law.real
    (firstEvent X.N X.B u ν h (velocity X.law X.N (marks ∘ X.B) u) W j z (t+m)) ≤
      C * Real.exp (-(c*z))

def grid (t : Time) : Finset ℝ :=
  (Finset.range (⌈(t:ℝ)⌉₊ + 1)).image fun n : ℕ => min (n:ℝ) (t:ℝ)

lemma grid_mem {t : Time} (p : ↥(grid t)) : 0 ≤ p.val ∧ p.val ≤ (t:ℝ) := by
  obtain ⟨n,_,hn⟩ := Finset.mem_image.mp p.property
  rw [← hn]
  exact ⟨le_min (by positivity) t.coe_nonneg,min_le_right _ _⟩

lemma grid_covers {s t : Time} (hs : s ≤ t) :
    ∃ p : ↥(grid t), s ≤ p.val.toNNReal ∧ p.val ≤ (s:ℝ)+1 := by
  let n := ⌈(s:ℝ)⌉₊
  have hn : n ∈ Finset.range (⌈(t:ℝ)⌉₊+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_mono (show (s:ℝ) ≤ t from hs)))
  refine ⟨⟨_,Finset.mem_image_of_mem (fun n : ℕ => min (n:ℝ) (t:ℝ)) hn⟩,?_,?_⟩
  · exact (show (s:ℝ).toNNReal = s from Real.toNNReal_coe).symm.le.trans
      (Real.toNNReal_mono (le_min (Nat.le_ceil _) (show (s:ℝ) ≤ t from hs)))
  · exact (min_le_left _ _).trans (Nat.ceil_lt_add_one s.coe_nonneg).le

def highGrid (X : Diagram Ω) (u ν θ D j z : ℝ) (t : Time) : Set Ω :=
  ⋃ p : ↥(grid t), high X u ν θ D j z p.val.toNNReal t

variable {u ν θ h D W A M C c : ℝ} {t : Time} {m : ℕ}

lemma high_grid_le (w : Test X u ν h D W A M C c t m) (hθ : |θ| ≤ h/4)
    (j z : ℝ) (hz : 1 ≤ z) :
    let g := velocity X.law X.N (marks ∘ X.B) u
    X.law.real (highGrid X u ν θ D j (loss u ν h g A M + 2*z) t) ≤
      2 * (C * Real.exp (-(c*z))) := by
  intro g
  let F := fun p : ↥(grid t) => bad X u ν h D W A p.val.toNNReal t m
    ⌊j+ν*((t:ℝ)-(p.val.toNNReal:ℝ))⌋ ⌊j⌋ (width (reach h A) D)
  have ht : ∀ p : ↥(grid t), p.val.toNNReal ≤ t :=
    fun p => (Real.toNNReal_mono (grid_mem p).2).trans (show (t:ℝ).toNNReal = t from Real.toNNReal_coe).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (w.fixed ⌊j⌋ z hz) (by norm_num : (0:ℝ) ≤ 2))
  unfold highGrid
  refine first_high X _ F _ ?_ ?_ (fun p => w.fresh _ (ht p) _ _) ?_
  · intro p q hq
    exact innerBad_reads_past (hα := X.pos) X.clocks _ _ _ _ _ _ _ (show (0:Time) ≤ q.val.toNNReal from zero_le)
      (grid_mem p).1 (by rw [Real.coe_toNNReal _ (grid_mem q).1]; exact hq)
  · intro p
    have hf := bad_reads X u ν h D W A (ht p) m
      ⌊j+ν*((t:ℝ)-(p.val.toNNReal:ℝ))⌋ ⌊j⌋ (width (reach h A) D)
    rw [Real.coe_toNNReal _ (grid_mem p).1] at hf
    simpa only [F,Real.coe_toNNReal _ (grid_mem p).1] using hf
  · intro p
    filter_upwards [search_event X.clocks.1] with ω he
    exact splice X (j := j) (ht p) w.hh hθ (zero_lt_one.trans_le w.ha) w.hd w.hw w.hw'
      w.hm (zero_le_one.trans hz) he.1 he.2

def allHigh (X : Diagram Ω) (u ν θ h D A M : ℝ) (t : Time) :=
  ⋃ i : ℤ, highGrid X u ν θ D (i*D)
    (loss u ν h (velocity X.law X.N (marks ∘ X.B) u) A M + 2*(A+h/16*|(i:ℝ)|)) t

lemma all_high_le (w : Test X u ν h D W A M C c t m) (hθ : |θ| ≤ h/4) :
    X.law.real (allHigh X u ν θ h D A M t) ≤
    (2 * (2*C) / (1 - Real.exp (-(c*h/16)))) * Real.exp (-(c*A)) := by
  have hc := w.hc
  have hh := w.hh
  have hC := w.hC
  have h2 : 0 < c*h/16 := by positivity
  have h0 : 0 ≤ 2*C := by positivity
  refine le_trans ?_ (tsum_C_exp_neg_add_abs_le (c₁ := c) (A := A) h0 h2)
  refine prob_real_iUnion_int_le (fun _ => by positivity)
    (summable_C_exp_abs h0 h2) fun i => ?_
  have hv : 1 ≤ A + h/16*|(i:ℝ)| := w.ha.trans (le_add_of_nonneg_right (by positivity))
  apply (high_grid_le w hθ (i*D) _ hv).trans
  rw [← mul_assoc, show c * (A+h/16*|(i:ℝ)|) = c*A + c*h/16*|(i:ℝ)| by ring]

end TetrominoDeposition.Speed.RaysPaths
