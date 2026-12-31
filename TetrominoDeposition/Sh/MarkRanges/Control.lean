/-
Le Chen. P:sh-chord A3, Chapter 20. L:power-ranges (Chapter 14). Pass from the core split positions
to all marked jump positions. Adapted from Cell/GridControl.
-/
module

public import TetrominoDeposition.Sh.MarkRanges.Grid

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkRanges

open Graphical Cell Cell.Chord

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}
  {o κ J W η ρ z₀ : ℝ}

variable {m : Marks} {i j : ℕ} {f : Finset ℝ} {sites gains : ℕ → ℤ}

/-- After controlling the core positions we can afford four more sites at both
ends of each diameter. The bound on the sum increases from 33 B j to 41 B j. -/
lemma diameters_with_jumps {rad : ℕ → ℝ} (hW : 1 ≤ W) (hh : 0 < h) (hB : 1 ≤ B)
    (he : E ≤ 2*B*h) (ht : (∑ i ∈ Finset.range j, rad i) ≤ 8*j*(E/h)*W) :
    (∑ i ∈ Finset.range j, (1+(2*rad i+8)/W)) ≤ 41*B*j := by
  have hw := zero_lt_one.trans_le hW
  have h₁ := total_diameters hw hh hB he ht
  have h₂ : (8:ℝ)/W ≤ 8 := div_le_self (by norm_num) hW
  have hj := Nat.cast_nonneg (α:=ℝ) j
  simp only [add_div,← add_assoc,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at h₁ ⊢
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hj,mul_le_mul_of_nonneg_right hB hj]

/-- Reapply the radius estimate after absorbing the spatial allowance.
This gives the extra four sites inside the original R^4 D confinement. -/
lemma radius_room {rad : ℕ → ℝ} (hB : 1 ≤ B) (hr : 1000*B ≤ R) (hj : (j:ℝ) ≤ 2*R)
    (hD : 1 ≤ D) (hw : 1 ≤ W) (hw' : W ≤ 2*D) (hh : 0 < h) (he : E ≤ 2*B*h)
    (ht : (∑ i ∈ Finset.range j, rad i) ≤ 8*j*(E/h)*W) :
    (∑ i ∈ Finset.range j, rad i) + 4 ≤ R^4*D := by
  have hR : 1 ≤ R := by linarith
  have hb := zero_lt_one.trans_le hB
  have hd := zero_lt_one.trans_le hD
  have h₁ := (div_le_iff₀ hh).mpr he
  have h₂ : 64*R*B+4 ≤ R^4 := by
    have hu := pow_le_pow_right₀ hR (by decide : (2:ℕ) ≤ 4)
    have ho := one_le_mul_of_one_le_of_one_le hR hB
    linarith only [hu,ho,mul_le_mul_of_nonneg_right hr (zero_le_one.trans hR)]
  have h₃ : 8*j*(E/h)*W ≤ 8*(2*R)*(2*B)*(2*D) := by
    apply mul_le_mul _ hw' (zero_le_one.trans hw) (by positivity)
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 8*(j:ℝ))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by norm_num)) (by positivity))
  linarith only [ht,h₃,hD,mul_le_mul_of_nonneg_right h₂ hd.le]

lemma mark_control (hd : exactDepth n) (hI : Frame (centred v o) a b ν R D h B s j f)
    (hl : lowerGrid n m v (o+b) h B s j) (ht : prefixTestsAt n m v o ν R D h B s j f)
    (hD : 1 ≤ D) (hC : 41*B ≤ C*A) :
    markControl n m (centred v o) o a b ν C A R h (width (centred v o) a s b h) D (gridTime s j) s j := by
  intro sites gains ho
  have hr : 1 ≤ R := by linarith only [hI.large,hI.ratio]
  have hd' := hI.baseWidth
  have hpos := grid_position_centred hd hI ho hl ht
  let E := spatialAllowance B h R D (R^4*D)
  have he : B*h ≤ E := allowance_ge hI.large hI.height hr hd' (by positivity)
  have he' : E ≤ 2*B*h := allowance_le hI.large hI.height hr hd' le_rfl
  have he₁ := (le_mul_of_one_le_left hI.height.le hI.large).trans he
  have ht' (i) (hi : i < j) (w) (hw : w ∈ f) := ht i hi w hw (R^4*D) (by positivity)
  let err := errorList v (o+b) E s sites gains
  let rad := radiusList (width (centred v o) a s b h) h err
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := grid_expenses_centred hI ho hl ht' hpos he
  have hsum := grid_chain (gridPoint (gridTime s j) ν s sites)
    (fun i hi => grid_first ho hi ν) h₅
  simp only [grid_end ho,abs_zero,add_zero] at hsum
  have hroom := radius_room hI.large hI.ratio hI.count hD hI.widthLo hI.widthHi
    hI.height he' h₄
  refine ⟨fun i => 2*rad i+8,
    (diameters_with_jumps hI.widthLo hI.height hI.large he' h₄).trans
      (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)),?_⟩
  intro i hi Z I
  have hn : 0 ≤ rad i := h₃ i hi
  have core (p) (hp : p ∈ Z) :
      ∃ u ∈ gridSet n m (gridTime s j) ν s sites gains i, |p-u| ≤ 4 := by
    obtain ⟨r,hr,z,k,hk,l,hl,heq,hp⟩ := hp
    exact ⟨relativeSite (gridTime s j) ν r z,⟨r,hr,z,k,hk,l,hl,heq,by simp⟩,hp⟩
  have near (p) (hp : p ∈ Z) :
      |p-gridPoint (gridTime s j) ν s sites (i+1)| ≤ rad i + 4 := by
    obtain ⟨u,hu,hu'⟩ := core p hp
    exact (abs_sub_le _ u _).trans (by linarith only [hu',h₅ i hi u hu])
  refine ⟨by change 0 ≤ 2*rad i+8; positivity,?_,?_,?_⟩
  · intro p hp
    obtain ⟨u,hu,hu'⟩ := core p hp
    linarith only [grid_triangle p u,hu',hsum i hi u hu,hroom]
  · intro p hp q hq
    linarith only [grid_diameter _ _ _ _ (near p hp) (near q hq)]
  have ht₁ : err i ≤ 3*j*E :=
    (Finset.single_le_sum (f:=err) (fun l hl => h₁ _ (Finset.mem_range.mp hl))
      (Finset.mem_range.mpr hi)).trans h₂
  have hR := piece_allowance hI.large hI.ratio hI.count hI.height he₁ he' ht₁
  have h₆ := piece_loss_centred hI.convex ((abs_nonneg b).trans_lt hI.slope) hI.height
    hI.tests (ht' i hi) (grid_weight ho hi) (grid_inside hi hpos) hR
  refine ⟨h₆.1,h₆.2.trans (add_le_add_right ?_ _)⟩
  linarith only [he',hI.height,mul_le_mul_of_nonneg_right hI.large hI.height.le,
    mul_le_mul_of_nonneg_right hC hI.height.le]

end TetrominoDeposition.Sh.Link.MarkRanges
