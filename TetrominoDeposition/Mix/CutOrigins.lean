/-
Le Chen. Proof of D9 of plan (c), for L:mix-cut-radii: the preparations for the assembly. The
constants of the path estimates in their order, the rounded origins and their number, the mesh
centre near an origin, and the change of time from the film to a field on [0, N]. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutAgree
public import TetrominoDeposition.Mix.CutSeen
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set MeasureTheory

universe v

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Cell (AxisZ)
open Exchange
open Shells
open Shells.Variables (BoundedPaths Connections)

/-- **The constants in order.** B is the bound for offered paths, K' covers the cylinder that B
gives, L₂ bounds the connections in it, and L₁ the paths with cost up to L₂. None depends on the
tolerance η. -/
theorem path_constants (h : UniformGoodRadius.{v}) :
    ∃ ε₀ t₁ : ℝ, 0 < ε₀ ∧ ε₀ < 1/4 ∧ 1 ≤ t₁ ∧ ∀ (t₀ rs C G : ℝ) (k : ℕ), 1 ≤ t₀ →
      t₀ ≤ rs → t₁ ≤ rs → 1 ≤ C → 1 ≤ G → 1 ≤ k → ∀ ξ P : ℝ, 0 < ξ → ξ < P → ∃ κ : ℝ, 0 < κ ∧
        ∀ Z D₀ : ℝ, 1 ≤ Z → 1 ≤ D₀ → ∃ B B' K' L₁ L₂ : ℝ, 1 ≤ B ∧ 1 ≤ B' ∧
          cylinderRadius D₀ B + 2 ≤ K' ∧ B ≤ K' ∧ L₁ + 1 ≤ B' ∧ L₂ + 1 ≤ B' ∧
          ∀ η : ℝ, 0 < η → ∃ δ δ₁ δ₂ n₀ : ℝ, 0 < δ ∧
            AtGoodRadii.{v} t₀ ε₀ rs C G k ξ P κ Z n₀ fun v r w b N R Y o =>
              OfferedPaths Y o v r w b 56 D₀ B δ η N R ∧
              BoundedPaths Y o v r w b 56 K' L₂ L₁ δ₁ 1 ∧
              Connections Y o v r w b 56 K' 3 L₂ δ₂ 1 := by
  obtain ⟨ε₀,t₁,h1,h2,h3,h⟩ := h
  refine ⟨ε₀,t₁,h1,h2,h3,fun t₀ rs C G k a1 a2 a3 a4 a5 a6 ξ P a7 a8 => ?_⟩
  obtain ⟨κ,hκ,h⟩ := h t₀ ε₀ rs C G k a1 h1 le_rfl a2 a3 a4 a5 a6 ξ P a7 a8
  refine ⟨κ,hκ,fun Z D₀ hZ hD => ?_⟩
  obtain ⟨M,g,hM,h⟩ := h κ Z 56 3 hκ le_rfl hZ (by norm_num) (by norm_num)
  have big (K B : ℝ) (hK : 1 ≤ K) (hB : 1 ≤ B) : 1 ≤ M * (1 + K + B) ^ g :=
    one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ (by linarith))
  set B := M * (1 + D₀ + 1) ^ g with hB
  have hB1 : 1 ≤ B := big D₀ 1 hD le_rfl
  have hcyl : B + 4 ≤ cylinderRadius D₀ B := (le_max_left _ _).trans (le_max_right _ _)
  set K' := cylinderRadius D₀ B + 2
  have hK' : 1 ≤ K' := by linarith
  set L₂ := M * (1 + K' + 1) ^ g with hL₂
  have hL1 : 1 ≤ L₂ := big K' 1 hK' le_rfl
  set L₁ := M * (1 + K' + L₂) ^ g with hL₁
  have hL2 : 1 ≤ L₁ := big K' L₂ hK' hL1
  refine ⟨B,L₁+L₂+1,K',L₁,L₂,hB1,by linarith,le_rfl,by linarith,by linarith,by linarith,
    fun η hη => ?_⟩
  obtain ⟨δ,hδ,⟨m₀,-,p0⟩,-⟩ := h D₀ 1 hD le_rfl η hη
  obtain ⟨δ₁,-,⟨m₁,-,p1⟩,-⟩ := h K' L₂ hK' hL1 1 one_pos
  obtain ⟨δ₂,-,⟨m₂,-,p2⟩,-⟩ := h K' 1 hK' le_rfl 1 one_pos
  refine ⟨δ,δ₁,δ₂,max m₀ (max m₁ m₂),hδ,fun S _ X A hA => ?_⟩
  intro qs lam hlam Y n r hn hr hr' hY o
  have n1 := (le_max_left _ _).trans hn
  have n2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have n3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  exact ⟨(p0 S X A hA lam hlam Y n r n1 hr hr' hY o).2.2,
    (p1 S X A hA lam hlam Y n r n2 hr hr' hY o).1,(p2 S X A hA lam hlam Y n r n3 hr hr' hY o).2.1⟩

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The rounded cuts: whole sticky times up to n² and sites up to n⁴. -/
def cutOrigins (n : ℕ) : Finset (ℝ × ℤ) :=
  ((Finset.range (n^2+1)) ×ˢ Finset.Icc (-(n:ℤ)^4) ((n:ℤ)^4)).image fun q => ((q.1:ℝ)/X.α,q.2)

lemma cutOrigins_card {n : ℕ} (hn : 1 ≤ n) : ((cutOrigins X n).card : ℝ) ≤ 6 * (n:ℝ)^6 := by
  have h : (cutOrigins X n).card ≤ (n^2+1) * (2*n^4+1) := by
    refine Finset.card_image_le.trans_eq ?_
    rw [Finset.card_product,Finset.card_range,Int.card_Icc]
    congr 1
    have : (n:ℤ)^4 + 1 - -(n:ℤ)^4 = ((2*n^4+1 : ℕ) : ℤ) := by push_cast; ring
    rw [this,Int.toNat_natCast]
  have h1 : 1 ≤ n^2 := Nat.one_le_pow _ _ hn
  have h2 : 1 ≤ n^4 := Nat.one_le_pow _ _ hn
  have h3 : (n^2+1) * (2*n^4+1) ≤ 6*n^6 :=
    (Nat.mul_le_mul (show n^2+1 ≤ 2*n^2 by omega) (show 2*n^4+1 ≤ 3*n^4 by omega)).trans_eq
      (by ring)
  exact_mod_cast h.trans h3

/-- The origin of a cut: its sticky time rounded down, and its site. -/
def cutOrigin (o : Cut) : ℝ × ℤ := ((⌊X.α * o.1⌋ : ℝ) / X.α,o.2)

lemma cutOrigin_mem {n : ℕ} {o : Cut} (h0 : 0 ≤ X.α * o.1) (h1 : X.α * o.1 ≤ (n:ℝ)^2)
    (h2 : |(o.2:ℝ)| ≤ (n:ℝ)^4) : cutOrigin X o ∈ cutOrigins X n := by
  have hf : 0 ≤ ⌊X.α * o.1⌋ := Int.floor_nonneg.mpr h0
  obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le hf
  refine Finset.mem_image.mpr ⟨(m,o.2),Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
    Finset.mem_Icc.mpr ?_⟩,?_⟩
  · have : (m:ℝ) ≤ (n:ℝ)^2 := by
      have := (Int.floor_le (X.α * o.1)).trans h1
      rw [hm] at this
      exact_mod_cast this
    exact Nat.lt_succ_of_le (by exact_mod_cast this)
  · obtain ⟨a,b⟩ := abs_le.mp h2
    exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩
  · unfold cutOrigin
    rw [hm]
    simp

lemma cutOrigin_near (o : Cut) : (cutOrigin X o).1 ≤ o.1 ∧ o.1 - (cutOrigin X o).1 ≤ 1 / X.α := by
  have ha := X.pos
  constructor
  · exact (div_le_iff₀ ha).mpr ((Int.floor_le _).trans_eq (mul_comm _ _))
  · rw [sub_le_iff_le_add]
    change o.1 ≤ 1 / (X.α:ℝ) + (⌊(X.α:ℝ) * o.1⌋:ℝ) / X.α
    rw [← add_div,le_div_iff₀ ha]
    linarith [Int.lt_floor_add_one ((X.α:ℝ) * o.1)]

lemma meshTime_origin (r : ℝ) (o : Cut) : meshTime X r (cutOrigin X o) = meshTime X r o := by
  have e : (X.α:ℝ) * (cutOrigin X o).1 = (⌊(X.α:ℝ) * o.1⌋:ℝ) := mul_div_cancel₀ _ X.pos.ne'
  unfold meshTime
  rw [e,Int.floor_intCast]

lemma meshTime_near {r : ℝ} (hr : 0 < r) (o : Cut) :
    |meshTime X r o - (cutOrigin X o).1| ≤ r / X.α := by
  have ha := X.pos
  change |(round ((⌊X.α * o.1⌋ : ℝ) / (r / 8)) * (r / 8)) / (X.α:ℝ) - (⌊X.α * o.1⌋ : ℝ) / X.α| ≤ _
  rw [← sub_div,abs_div,abs_of_pos ha]
  refine div_le_div_of_nonneg_right ?_ ha.le
  set x : ℝ := (⌊X.α * o.1⌋ : ℝ)
  have h8 : 0 < r/8 := by linarith
  have e : (round (x / (r/8)) : ℝ) * (r/8) - x = -((x/(r/8) - round (x/(r/8))) * (r/8)) := by
    rw [sub_mul,div_mul_cancel₀ _ h8.ne']
    ring
  rw [e,abs_neg,abs_mul,abs_of_pos h8]
  have := mul_le_mul_of_nonneg_right (abs_sub_round (x/(r/8))) h8.le
  linarith

lemma meshSite_near {w : ℝ} (hw : 1 ≤ w) (o : Cut) : |(meshSite w o:ℝ) - o.2| ≤ w := by
  have hc : (⌈w⌉:ℝ) < w + 1 := Int.ceil_lt_add_one w
  have h0 : (0:ℝ) < ⌈w⌉ := (zero_lt_one.trans_le hw).trans_le (Int.le_ceil w)
  unfold meshSite
  push_cast
  have e : (round ((o.2:ℝ)/⌈w⌉) : ℝ) * ⌈w⌉ - o.2 =
      -(((o.2:ℝ)/⌈w⌉ - round ((o.2:ℝ)/⌈w⌉)) * ⌈w⌉) := by
    rw [sub_mul,div_mul_cancel₀ _ h0.ne']
    ring
  rw [e,abs_neg,abs_mul,abs_of_pos h0]
  have := mul_le_mul_of_nonneg_right (abs_sub_round ((o.2:ℝ)/⌈w⌉)) h0.le
  linarith

/-- A field that reads the second sample on [0, N] agrees up to N with the film moved by N. -/
lemma same_of_shifted {N : ℝ} (hN : 0 ≤ N) {w : S × S} {Y₀ Y : AxisZ}
    (h : SeenFrom (-N) 0 Y₀ (film X w)) (hY : Shifted (X.N w.2) (X.B w.2) N.toNNReal Y) :
    SameUpTo N Y₀ Y := by
  intro t ht k
  have h1 := h t k.1 k.2
  have h2 := hY (t-N) (by linarith) k.1 k.2
  rw [Real.coe_toNNReal _ hN,sub_add_cancel] at h2
  rw [add_zero,← sub_eq_add_neg] at h1
  refine h1.symm.trans (Iff.trans ?_ h2.symm)
  have hneg : ¬ 0 < t - N := by linarith
  unfold Launch
  simp only [hneg,ite_false]
  rfl

end TetrominoDeposition.Mix
