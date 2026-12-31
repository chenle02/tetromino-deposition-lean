/-
Le Chen. One case of `UniformSlabTests`, its sizes as powers of h, and the
facts on the mesh from the tests. All constants come before the case, hence before the fraction.
-/
module

public import TetrominoDeposition.Mix.MeshTests
public import TetrominoDeposition.Mix.SlabGood

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Graphical (Time good)
open Ages (Diagram)
open Cell (ClockField clocksOf)
open Cell.SpatialTest Cell.BoxRedraw Cell.Competition

/-- The data of `UniformSlabTests` after the constants. -/
structure SlabCase.{v} (γ : ℝ) (P : ℕ) (B A a : ℝ) : Type (v+1) where
  S : Type v
  ms : MeasurableSpace S
  X : Diagram S
  h : ℝ
  b : ℝ
  l : Time
  r : Time
  one : 1 ≤ h
  gain : h ^ (-γ) ≤ b
  gain1 : b ≤ 1
  low : 10^10 * h ≤ b * l
  high : b * l ≤ 2 * 10^10 * h
  room : slabReach h ⌈h ^ P⌉₊ l < r
  G : ℕ → (x₀ : ℤ) → Set (closeSites x₀ (B * l) → Time → ℕ × ℝ)
  meas : ∀ i x₀, MeasurableSet (G i x₀)
  rare : ∀ i < ⌈h ^ P⌉₊, ∀ x₀, X.law.real (slabFails X (r - h.toNNReal) l B G i x₀) ≤
    A * Real.exp (-a * √h)

namespace SlabCase

attribute [instance] SlabCase.ms

variable {γ : ℝ} {P : ℕ} {B A a : ℝ} (Z : SlabCase γ P B A a)

/-- The number of slabs. -/
def N : ℕ := ⌈Z.h ^ P⌉₊

/-- The top of the slabs. -/
def r₀ : Time := Z.r - Z.h.toNNReal

/-- The mesh. -/
def σ : Time := (Z.h / 1000).toNNReal

/-- The length of all slabs. -/
def len : ℝ := Z.N * Z.l

/-- The radius of the sites in use. -/
def Λ : ℝ := 102 * slabReach Z.h Z.N Z.l

lemma h_pos : 0 < Z.h := by linarith [Z.one]

lemma σ_cast : (Z.σ : ℝ) = Z.h / 1000 := Real.coe_toNNReal _ (by linarith [Z.one])

lemma b_pos : 0 < Z.b := (Real.rpow_pos_of_pos Z.h_pos _).trans_le Z.gain

lemma l_low : 10^10 * Z.h ≤ Z.l := by
  have := mul_le_mul_of_nonneg_right Z.gain1 Z.l.coe_nonneg
  linarith [Z.low]

lemma l_high (hγ : γ ≤ 1) : (Z.l : ℝ) ≤ 2 * 10^10 * Z.h ^ 2 := by
  have h1 : Z.h⁻¹ ≤ Z.b := by
    refine le_trans ?_ Z.gain
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le Z.one (by linarith)
  have h2 := mul_le_mul_of_nonneg_right h1 Z.l.coe_nonneg
  have h3 : (Z.l:ℝ) = Z.h * (Z.h⁻¹ * Z.l) := by
    rw [← mul_assoc, mul_inv_cancel₀ Z.h_pos.ne', one_mul]
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_left (h2.trans Z.high) Z.h_pos.le
  linarith [h4]

lemma N_low : Z.h ^ P ≤ Z.N := Nat.le_ceil _

lemma N_high : (Z.N : ℝ) ≤ 2 * Z.h ^ P := by
  have h1 : (1:ℝ) ≤ Z.h ^ P := one_le_pow₀ Z.one
  have := (Nat.ceil_lt_add_one (show 0 ≤ Z.h ^ P by positivity)).le
  exact (show (Z.N:ℝ) ≤ _ from this).trans (by linarith)

lemma len_low : 10^10 * Z.h ≤ Z.len := by
  have h1 : (1:ℝ) ≤ Z.N := (one_le_pow₀ Z.one).trans Z.N_low
  have := mul_le_mul_of_nonneg_right h1 Z.l.coe_nonneg
  unfold len
  linarith [Z.l_low]

lemma len_high (hγ : γ ≤ 1) : Z.len ≤ 4 * 10^10 * Z.h ^ (P+2) := by
  calc Z.len ≤ (2 * Z.h ^ P) * (2 * 10^10 * Z.h ^ 2) :=
        mul_le_mul Z.N_high (Z.l_high hγ) Z.l.coe_nonneg (by have := Z.h_pos; positivity)
    _ = _ := by ring

lemma h_power : Z.h ≤ Z.h ^ (P+2) := le_self_pow₀ Z.one (by omega)

lemma reach_eq : slabReach Z.h Z.N Z.l = 2 * Z.h + 5 + Z.len := rfl

lemma Λ_high (hγ : γ ≤ 1) : Z.Λ ≤ 10^13 * Z.h ^ (P+2) := by
  have h1 := Z.len_high hγ
  have h2 := Z.h_power
  have h3 : 1 ≤ Z.h ^ (P+2) := Z.one.trans h2
  rw [Λ, reach_eq]
  linarith

lemma Λ_low : 0 ≤ Z.Λ := by
  rw [Λ, reach_eq]
  linarith [Z.len_low, Z.one]

lemma top_le : Z.h.toNNReal ≤ Z.r := by
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ Z.h_pos.le]
  have : 2 * Z.h + 5 + Z.len < Z.r := Z.room
  linarith [Z.len_low, Z.one]

lemma r₀_cast : (Z.r₀ : ℝ) = Z.r - Z.h := by
  rw [r₀, NNReal.coe_sub Z.top_le, Real.coe_toNNReal _ Z.h_pos.le]

lemma r₀_le : Z.r₀ ≤ Z.r := tsub_le_self

lemma r₀_room : Z.len + Z.h + 5 ≤ Z.r₀ := by
  have : 2 * Z.h + 5 + Z.len < Z.r := Z.room
  rw [r₀_cast]; linarith

/-- The mesh ages in use. -/
def Mc : ℕ := ⌊1000 * Z.len / Z.h⌋₊ + 3

lemma mem_mesh {m : ℕ} (hm : (m:ℝ) * Z.σ ≤ Z.len + 2 * Z.σ) : m < Z.Mc := by
  have hh := Z.h_pos
  rw [Z.σ_cast] at hm
  have h1 : (m:ℝ) ≤ 1000 * Z.len / Z.h + 2 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hh]
    linarith
  have h2 : (m:ℝ) < Z.Mc := by
    unfold Mc
    push_cast
    linarith [Nat.lt_floor_add_one (1000 * Z.len / Z.h)]
  exact_mod_cast h2

lemma mesh_mem {m : ℕ} (hm : m < Z.Mc) : (m:ℝ) * Z.σ ≤ Z.len + 2 * Z.σ := by
  have hh := Z.h_pos
  have h0 : 0 ≤ 1000 * Z.len / Z.h := by
    have := Z.len_low
    exact div_nonneg (by linarith) hh.le
  have h1 : (m:ℝ) ≤ 1000 * Z.len / Z.h + 2 := by
    have : m ≤ ⌊1000 * Z.len / Z.h⌋₊ + 2 := by unfold Mc at hm; omega
    have : (m:ℝ) ≤ ⌊1000 * Z.len / Z.h⌋₊ + 2 := by exact_mod_cast this
    linarith [Nat.floor_le h0]
  rw [Z.σ_cast]
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Z.h / 1000 by positivity)
  have h3 : (1000 * Z.len / Z.h + 2) * (Z.h / 1000) = Z.len + 2 * (Z.h / 1000) := by field_simp
  linarith

lemma Mc_high (hγ : γ ≤ 1) : (Z.Mc : ℝ) ≤ 10^14 * Z.h ^ (P+2) := by
  have hh := Z.h_pos
  have h1 := Z.len_high hγ
  have h3 : 1 ≤ Z.h ^ (P+2) := Z.one.trans Z.h_power
  have h0 : 0 ≤ Z.len := by linarith [Z.len_low]
  have h2 : 1000 * Z.len / Z.h ≤ 1000 * Z.len := div_le_self (by linarith) Z.one
  have := Nat.floor_le (show 0 ≤ 1000 * Z.len / Z.h by positivity)
  unfold Mc
  push_cast
  linarith

/-- The offsets of the sites in use. -/
def offs : Finset ℤ := sitesIn 0 Z.Λ

lemma mem_offs {x k : ℤ} (h : |(x:ℝ) - k| ≤ Z.Λ) : x - k ∈ Z.offs := by
  rw [offs, mem_sitesIn]
  push_cast
  simpa using h

lemma offs_high (hγ : γ ≤ 1) : (Z.offs.card : ℝ) ≤ 10^14 * Z.h ^ (P+2) := by
  have h1 := Z.Λ_high hγ
  have h3 : 1 ≤ Z.h ^ (P+2) := Z.one.trans Z.h_power
  have := card_sitesIn (0:ℤ) Z.Λ_low
  unfold offs
  linarith

lemma mesh_cast {m : ℕ} (hm : (m:ℝ) * Z.σ ≤ Z.len + 3 * Z.σ) :
    (meshAge Z.r₀ Z.σ m : ℝ) = Z.r₀ - m * Z.σ :=
  meshAge_cast (by
    have := Z.r₀_room
    have := Z.σ_cast
    have := Z.one
    linarith)

end SlabCase

/-- Q holds at every site where no test of a family fails, with constants chosen before the case. -/
def Paid.{v} {γ : ℝ} {P : ℕ} {B A a : ℝ} (om : ℝ)
    (Q : (Z : SlabCase.{v} γ P B A a) → ℤ → Z.S → Prop) : Prop :=
  ∃ (ρ K c₀ H : ℝ) (n : ℕ), 0 < ρ ∧ 0 ≤ K ∧ 0 < c₀ ∧ 1 ≤ H ∧
    ∀ Z : SlabCase.{v} γ P B A a, H ≤ Z.h → Tests Z.X om Z.h Z.r ρ K c₀ n (Q Z)

variable {γ : ℝ} {P : ℕ} {B A a om : ℝ}

lemma Paid.and.{v} {Q Q' : (Z : SlabCase.{v} γ P B A a) → ℤ → Z.S → Prop} (h1 : Paid om Q)
    (h2 : Paid om Q') : Paid om fun Z k ω => Q Z k ω ∧ Q' Z k ω := by
  obtain ⟨ρ,K,c,H,n,a1,a2,a3,a4,a5⟩ := h1
  obtain ⟨ρ',K',c',H',n',b1,b2,b3,b4,b5⟩ := h2
  exact ⟨_,_,_,max H H',_,lt_min a1 b1,add_nonneg a2 b2,lt_min a3 b3,a4.trans (le_max_left _ _),
    fun Z hZ => (a5 Z ((le_max_left _ _).trans hZ)).and Z.h_pos.le a2 b2
      (b5 Z ((le_max_right _ _).trans hZ))⟩

lemma Paid.imp.{v} {Q Q' : (Z : SlabCase.{v} γ P B A a) → ℤ → Z.S → Prop} (h1 : Paid om Q)
    (H₀ : ℝ) (h2 : ∀ Z : SlabCase.{v} γ P B A a, H₀ ≤ Z.h → ∀ᵐ ω ∂Z.X.law, ∀ k,
      Q Z k ω → Q' Z k ω) : Paid om Q' := by
  obtain ⟨ρ,K,c,H,n,a1,a2,a3,a4,a5⟩ := h1
  exact ⟨ρ,K,c,max H H₀,n,a1,a2,a3,a4.trans (le_max_left _ _),fun Z hZ =>
    (a5 Z ((le_max_left _ _).trans hZ)).imp (h2 Z ((le_max_right _ _).trans hZ))⟩

/-- A family with explicit constants. -/
lemma paid_of.{v} {Q : (Z : SlabCase.{v} γ P B A a) → ℤ → Z.S → Prop} {ρ K c₀ H : ℝ} {n : ℕ}
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hc : 0 < c₀) (hH : 1 ≤ H)
    (hT : ∀ Z : SlabCase.{v} γ P B A a, H ≤ Z.h →
      Tests Z.X om Z.h Z.r ρ (K + K * ρ⁻¹ ^ n) c₀ n (Q Z)) : Paid.{v} om Q :=
  ⟨ρ,_,c₀,H,n,hρ,by positivity,hc,hH,hT⟩

end TetrominoDeposition.Mix
