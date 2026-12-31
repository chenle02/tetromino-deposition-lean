/-
Le Chen. `UniformMotionCover` as local tests of the marked clocks. If
none fails, a best path of the whole age is steady on its first piece. The tests of large
radius pay one by one. Book, Chapter 19, L:mix-a12 and L:mix-a19.
-/
module

public import TetrominoDeposition.Mix.SlabCase
public import TetrominoDeposition.Mix.MotionNumbers

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Graphical (Time good)
open Ages (Diagram)
open Cell (ClockField clocksOf)
open Cell.SpatialTest Cell.BoxRedraw Cell.Competition

/-- The tests of motion for one piece: the age t, the duration s and the site y. -/
structure MotionSets {S : Type*} [MeasurableSpace S] (X : Diagram S) (D om C c V δ : ℝ)
    (t s : Time) (y : ℤ) (T : ℕ → Set ClockField) : Prop where
  loc : ∀ e, IsLocal (strip (closeSites y (V * (2 ^ e * s)))
    (X.physical (t - (V * (2 ^ e * (s:ℝ))).toNNReal : Time)) (X.physical t)) (T e)
  chance : ∀ e, X.law.real {ω | clocksOf X.N X.B ω ∈ T e} ≤
    C * Real.exp (-(c * (δ ^ D * (2 ^ e * s) ^ (1 - om/2))))
  steady : ∀ᵐ ω ∂X.law, (∀ e, clocksOf X.N X.B ω ∉ T e) →
    SlabSteady X.d (eClocks X ω) (sNoise X ω) (X.speed 0) δ (t - s) t y

/-- The tests exist, with constants chosen before the fraction. -/
theorem motion_sets.{v} (hM : UniformMotionCover.{v}) : ∃ D : ℝ, 0 < D ∧
    ∀ om : ℝ, 0 < om → om < 1 → ∃ C c V : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ V ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (δ : ℝ), 0 < δ → δ ≤ 1 →
        ∀ (t s : Time) (y : ℤ), 1 ≤ (s:ℝ) → s ≤ t →
          ∃ T : ℕ → Set ClockField, MotionSets X D om C c V δ t s y T := by
  obtain ⟨D,hD,hM⟩ := hM
  refine ⟨D,hD,fun om h0 h1 => ?_⟩
  obtain ⟨C,c,V,hC,hc,hV,hM⟩ := hM (om/2) (by linarith) (by linarith)
  refine ⟨C,c,V,hC,hc,hV,fun S _ X δ hδ hδ1 t s y hs hst => ?_⟩
  obtain ⟨F,f1,f2⟩ := hM X.α X.pos δ hδ hδ1 t s y hs hst
  obtain ⟨f3,f4⟩ := f2 S X rfl
  have loc := ae_all_iff.2 fun e : ℕ => box_local X (closeSites y (V * (2 ^ e * s)))
    (tsub_le_self : t - (V * (2 ^ e * (s:ℝ))).toNNReal ≤ t)
  refine ⟨fun e => boxTest X (closeSites y (V * (2 ^ e * s)))
    (t - (V * (2 ^ e * (s:ℝ))).toNNReal) t (F e),fun e => boxTest_local X (f1 e),fun e => ?_,?_⟩
  · refine le_trans (le_of_eq (measureReal_congr ?_)) ((f4 e).trans_eq (by rw [mul_assoc]))
    filter_upwards [loc] with ω g
    exact g e (F e)
  · filter_upwards [f3, loc, layer_score X] with ω g1 g2 g3 g4 c' z q p eq
    have ts : ((t:ℝ) - (t - s : Time)) = s := by rw [NNReal.coe_sub hst]; ring
    rw [ts]
    by_contra g5
    obtain ⟨e,he⟩ := g1 ⟨(c',z,q),p,by rw [← g3, ← g3]; exact eq,by
      rw [not_and_or, not_le, not_le] at g5; exact g5⟩
    exact g4 e ((g2 e (F e)).2 he)

variable {γ : ℝ} {P : ℕ} {B A a om : ℝ}

namespace SlabCase

variable (Z : SlabCase γ P B A a)

/-- The tolerance. -/
def δ : ℝ := Z.b / 10^12

lemma δ_pos : 0 < Z.δ := div_pos Z.b_pos (by norm_num)

lemma δ_le : Z.δ ≤ 1 := (div_le_one (by norm_num)).2 (Z.gain1.trans (by norm_num))

/-- The age of a piece of the slab i: the top of the slab for u = 0, a mesh age otherwise. -/
def pieceTop (i : ℕ) (p : ℕ × ℕ) : Time :=
  if p.2 = 0 then slabTop Z.r₀ Z.l i else meshAge Z.r₀ Z.σ p.1

/-- The duration of a piece. -/
def pieceLen (p : ℕ × ℕ) : Time := if p.2 = 0 then Z.l else p.2 * Z.σ

/-- The pieces of the slab i. -/
def Piece (i : ℕ) (p : ℕ × ℕ) : Prop :=
  p.2 = 0 ∨ slabTop Z.r₀ Z.l (i+1) ≤ meshAge Z.r₀ Z.σ (p.1 + p.2) ∧
    meshAge Z.r₀ Z.σ p.1 ≤ slabTop Z.r₀ Z.l i ∧ 100 * Z.h ≤ p.2 * Z.σ

variable {Z} in
lemma slab_room {i : ℕ} (hi : i ≤ Z.N) : (i:ℝ) * Z.l ≤ Z.len := by
  have : (i:ℝ) ≤ Z.N := by exact_mod_cast hi
  exact mul_le_mul_of_nonneg_right this Z.l.coe_nonneg

variable {Z} in
lemma slab_cast {i : ℕ} (hi : i ≤ Z.N) : (slabTop Z.r₀ Z.l i : ℝ) = Z.r₀ - i * Z.l := by
  have h1 := slab_room hi
  have h2 := Z.r₀_room
  have h3 := Z.one
  rw [slabTop, NNReal.coe_sub]
  · push_cast; rfl
  · rw [← NNReal.coe_le_coe]; push_cast; linarith

variable {Z} in
/-- The sizes of a piece. -/
lemma piece_facts (i : ℕ) (hi : i < Z.N) (p : ℕ × ℕ) (hp : Z.Piece i p) :
    Z.h ≤ Z.pieceLen p ∧ Z.pieceLen p ≤ Z.pieceTop i p ∧ Z.pieceTop i p ≤ slabTop Z.r₀ Z.l i ∧
      slabTop Z.r₀ Z.l (i+1) ≤ Z.pieceTop i p - Z.pieceLen p := by
  have h1 := slab_room (Z := Z) (Nat.succ_le_of_lt hi)
  have h2 := Z.r₀_room
  have h3 := Z.one
  have h4 := Z.l_low
  have h5 := slab_cast (Z := Z) hi.le
  push_cast at h1
  rcases Nat.eq_zero_or_pos p.2 with h0 | h0
  · have e1 : Z.pieceTop i p = slabTop Z.r₀ Z.l i := by simp [pieceTop, h0]
    have e2 : Z.pieceLen p = Z.l := by simp [pieceLen, h0]
    rw [e1, e2]
    refine ⟨by linarith,?_,le_rfl,?_⟩
    · rw [← NNReal.coe_le_coe, h5]; linarith
    · rw [slabTop, slabTop, tsub_tsub]
      refine tsub_le_tsub_left (le_of_eq ?_) _
      push_cast; ring
  · have ne : p.2 ≠ 0 := by omega
    have e1 : Z.pieceTop i p = meshAge Z.r₀ Z.σ p.1 := by simp [pieceTop, ne]
    have e2 : Z.pieceLen p = p.2 * Z.σ := by simp [pieceLen, ne]
    obtain ⟨g1,g2,g3⟩ := hp.resolve_left ne
    have e3 : meshAge Z.r₀ Z.σ (p.1 + p.2) = meshAge Z.r₀ Z.σ p.1 - p.2 * Z.σ := by
      rw [meshAge, meshAge, tsub_tsub]; push_cast; rw [add_mul]
    have g4 : 0 < meshAge Z.r₀ Z.σ (p.1 + p.2) := by
      refine lt_of_lt_of_le ?_ g1
      rw [← NNReal.coe_pos, slab_cast (Nat.succ_le_of_lt hi)]
      push_cast; linarith
    rw [e1, e2]
    refine ⟨by push_cast; linarith,?_,g2,e3 ▸ g1⟩
    rw [e3] at g4
    exact (tsub_pos_iff_lt.1 g4).le

variable {Z} in
/-- The pieces have mesh numbers in use. -/
lemma piece_mesh (i : ℕ) (hi : i < Z.N) (p : ℕ × ℕ) (hp : Z.Piece i p) (h0 : p.2 ≠ 0) :
    p.1 + p.2 < Z.Mc := by
  obtain ⟨g1,-,-⟩ := hp.resolve_left h0
  have h1 := slab_room (Z := Z) (Nat.succ_le_of_lt hi)
  have h2 := Z.r₀_room
  have h3 := Z.one
  have hσ := Z.σ_cast
  have g5 : (slabTop Z.r₀ Z.l (i+1) : ℝ) ≤ meshAge Z.r₀ Z.σ (p.1 + p.2) := g1
  rw [slab_cast (Nat.succ_le_of_lt hi)] at g5
  refine Z.mem_mesh ?_
  by_contra hlt
  have : (meshAge Z.r₀ Z.σ (p.1 + p.2) : ℝ) < Z.r₀ - Z.len := by
    by_cases hr : ((p.1 + p.2 : ℕ):ℝ) * Z.σ ≤ Z.r₀
    · rw [meshAge_cast hr]; linarith
    · have : meshAge Z.r₀ Z.σ (p.1 + p.2) = 0 := by
        rw [meshAge, tsub_eq_zero_iff_le, ← NNReal.coe_le_coe]
        push_cast at hr ⊢
        linarith
      rw [this, NNReal.coe_zero]; linarith
  linarith

/-- The pieces to test. For the whole slab the first number is zero. -/
def pieces : Finset (ℕ × ℕ) := Finset.range Z.Mc ×ˢ Finset.range Z.Mc

lemma pieces_high (hγ : γ ≤ 1) : (Z.pieces.card : ℝ) ≤ 10^28 * Z.h ^ (2 * (P+2)) := by
  unfold pieces
  rw [Finset.card_product, Finset.card_range]
  push_cast
  have hh := Z.h_pos
  calc (Z.Mc:ℝ) * Z.Mc ≤ (10^14 * Z.h ^ (P+2)) * (10^14 * Z.h ^ (P+2)) :=
        mul_le_mul (Z.Mc_high hγ) (Z.Mc_high hγ) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [pow_mul']; ring

end SlabCase

end TetrominoDeposition.Mix
