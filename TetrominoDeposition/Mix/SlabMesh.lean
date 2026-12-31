/-
Le Chen. The facts on the mesh near a site are paid by local tests. Book,
Chapter 19, L:mix-a19, "A mesh for the whole region".
-/
module

public import TetrominoDeposition.Mix.SlabCase

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Graphical (Time good)
open Ages (Diagram)
open Cell (ClockField clocksOf)
open Cell.SpatialTest Cell.BoxRedraw Cell.Competition

variable {γ : ℝ} {P : ℕ} {B A a om : ℝ}

namespace SlabCase

variable (Z : SlabCase γ P B A a)

lemma mesh_anti {m m' : ℕ} (h : m ≤ m') : meshAge Z.r₀ Z.σ m' ≤ meshAge Z.r₀ Z.σ m :=
  tsub_le_tsub_left (mul_le_mul' (by exact_mod_cast h) le_rfl) _

lemma mesh_le (m : ℕ) : meshAge Z.r₀ Z.σ m ≤ Z.r := tsub_le_self.trans Z.r₀_le

lemma pair_high (hγ : γ ≤ 1) (hP : 1 ≤ Z.h) :
    ((Finset.range Z.Mc ×ˢ Z.offs).card : ℝ) ≤ 10^45 * Z.h ^ (3 * (P+2)) := by
  rw [Finset.card_product, Finset.card_range]
  push_cast
  have p : 1 ≤ Z.h ^ (P+2) := one_le_pow₀ hP
  calc (Z.Mc:ℝ) * Z.offs.card ≤ (10^14 * Z.h ^ (P+2)) * (10^14 * Z.h ^ (P+2)) :=
        mul_le_mul (Z.Mc_high hγ) (Z.offs_high hγ) (Nat.cast_nonneg _) (by positivity)
    _ ≤ (10^14 * Z.h ^ (P+2)) * (10^14 * Z.h ^ (P+2)) * (10^17 * Z.h ^ (P+2)) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
    _ = _ := by rw [pow_mul']; ring

lemma few {c : ℝ} (hc : c ≤ 10^45) : c ≤ 10^45 * Z.h ^ (3 * (P+2)) := by
  have p : 1 ≤ Z.h ^ (3 * (P+2)) := one_le_pow₀ Z.one
  linarith

/-- The offsets and distances of the spatial tests. -/
def spans : Finset ℕ := Finset.Icc 1 ⌊2 * Z.Λ⌋₊

lemma triple_high (hγ : γ ≤ 1) :
    ((Finset.range Z.Mc ×ˢ Z.offs ×ˢ Z.spans).card : ℝ) ≤ 10^45 * Z.h ^ (3 * (P+2)) := by
  rw [Finset.card_product, Finset.card_product, Finset.card_range]
  push_cast
  have p : 1 ≤ Z.h ^ (P+2) := one_le_pow₀ Z.one
  have hh := Z.h_pos
  have h1 : (Z.spans.card : ℝ) ≤ 10^14 * Z.h ^ (P+2) := by
    unfold spans
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    have := Nat.floor_le (show 0 ≤ 2 * Z.Λ by linarith [Z.Λ_low])
    linarith [Z.Λ_high hγ]
  calc (Z.Mc:ℝ) * (Z.offs.card * Z.spans.card) ≤
        (10^14 * Z.h ^ (P+2)) * ((10^14 * Z.h ^ (P+2)) * (10^14 * Z.h ^ (P+2))) :=
        mul_le_mul (Z.Mc_high hγ) (mul_le_mul (Z.offs_high hγ) h1 (Nat.cast_nonneg _)
          (by positivity)) (by positivity) (by positivity)
    _ = 10^42 * Z.h ^ (3 * (P+2)) := by rw [pow_mul']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end SlabCase

/-- Short routes in the mesh intervals. -/
lemma paid_calm.{v} (hγ : γ ≤ 1) (h0 : 0 < om) (h1 : om < 1) :
    Paid.{v} (γ := γ) (P := P) (B := B) (A := A) (a := a) om fun Z k ω =>
      ∀ j ∈ Finset.range Z.Mc ×ˢ Z.offs, RedrawTest Z.σ (meshAge Z.r₀ Z.σ (j.1+1))
        (meshAge Z.r₀ Z.σ j.1) {k + j.2} (eClocks Z.X ω) (sNoise Z.X ω) := by
  refine paid_of (ρ := 1/1000) (K := 10^45) (c₀ := 3/31/2) (H := 1000) (n := 3 * (P+2))
    (by norm_num) (by positivity) (by positivity) (by norm_num) fun Z hZ => ?_
  refine calm_tests (K := 10^45) Z.one (by norm_num) (by norm_num) h0 h1
    (Finset.range Z.Mc ×ˢ Z.offs) Prod.snd (fun j => meshAge Z.r₀ Z.σ (j.1+1))
    (fun j => meshAge Z.r₀ Z.σ j.1) (fun _ => Z.σ) (Z.pair_high hγ Z.one) fun j hj => ?_
  have hm := Z.mesh_mem (Finset.mem_range.1 (Finset.mem_product.1 hj).1)
  have hσ := Z.σ_cast
  refine ⟨by linarith,by linarith,Z.mesh_anti (Nat.le_succ _),Z.mesh_le _,?_⟩
  rw [Z.mesh_cast (by linarith [Z.one]), Z.mesh_cast (by push_cast; linarith)]
  push_cast
  linarith [Z.one]

/-- Short routes in the boxes of duration h/2. -/
lemma paid_wide.{v} (hγ : γ ≤ 1) (h0 : 0 < om) (h1 : om < 1) :
    Paid.{v} (γ := γ) (P := P) (B := B) (A := A) (a := a) om fun Z k ω =>
      ∀ j ∈ {j ∈ Finset.range Z.Mc ×ˢ Z.offs | j.1 + 500 < Z.Mc},
        RedrawTest (Z.h/4) (meshAge Z.r₀ Z.σ (j.1+500)) (meshAge Z.r₀ Z.σ j.1) {k + j.2}
          (eClocks Z.X ω) (sNoise Z.X ω) := by
  refine paid_of (ρ := 1/1000) (K := 10^45) (c₀ := 3/31/2) (H := 1000) (n := 3 * (P+2))
    (by norm_num) (by positivity) (by positivity) (by norm_num) fun Z hZ => ?_
  refine calm_tests (K := 10^45) Z.one (by norm_num) (by norm_num) h0 h1
    {j ∈ Finset.range Z.Mc ×ˢ Z.offs | j.1 + 500 < Z.Mc} Prod.snd
    (fun j => meshAge Z.r₀ Z.σ (j.1+500)) (fun j => meshAge Z.r₀ Z.σ j.1) (fun _ => Z.h/4)
    (le_trans (by exact_mod_cast Finset.card_filter_le _ _) (Z.pair_high hγ Z.one)) fun j hj => ?_
  obtain ⟨hj,hm'⟩ := Finset.mem_filter.1 hj
  have hm := Z.mesh_mem hm'
  have hσ := Z.σ_cast
  push_cast at hm
  refine ⟨by linarith,by linarith,Z.mesh_anti (Nat.le_add_right _ _),Z.mesh_le _,?_⟩
  rw [Z.mesh_cast (by linarith), Z.mesh_cast (by push_cast; linarith)]
  push_cast
  linarith

/-- The sites within h/5 are reached in the duration h/2. -/
lemma paid_reach.{v} (hT : ReachTest.{v}) (hγ : γ ≤ 1) (h0 : 0 < om) (h1 : om < 1) :
    Paid.{v} (γ := γ) (P := P) (B := B) (A := A) (a := a) om fun Z k ω =>
      ∀ j ∈ {j ∈ Finset.range Z.Mc ×ˢ Z.offs | j.1 + 500 < Z.Mc}, ∀ z : ℤ,
        |(z:ℝ) - (k + j.2 : ℤ)| ≤ (⌈Z.h/5⌉₊ : ℕ) → ∃ (c : List ℤ) (q : ℝ),
          NoiseRoute Z.X.d (eClocks Z.X ω) (sNoise Z.X ω) (meshAge Z.r₀ Z.σ (j.1+500)) true
            (meshAge Z.r₀ Z.σ j.1) (k + j.2) c z q := by
  refine paid_of (ρ := 1/1000) (K := 10^45) (c₀ := 1/8/2) (H := 1000) (n := 3 * (P+2))
    (by norm_num) (by positivity) (by positivity) (by norm_num) fun Z hZ => ?_
  refine reach_tests (K := 10^45) hT Z.one (by norm_num) (by norm_num) h0 h1
    {j ∈ Finset.range Z.Mc ×ˢ Z.offs | j.1 + 500 < Z.Mc} Prod.snd
    (fun j => meshAge Z.r₀ Z.σ (j.1+500)) (fun j => meshAge Z.r₀ Z.σ j.1)
    (fun _ => ⌈Z.h/5⌉₊)
    (le_trans (by exact_mod_cast Finset.card_filter_le _ _) (Z.pair_high hγ Z.one)) fun j hj => ?_
  obtain ⟨hj,hm'⟩ := Finset.mem_filter.1 hj
  have hm := Z.mesh_mem hm'
  have hσ := Z.σ_cast
  push_cast at hm
  have e : (meshAge Z.r₀ Z.σ j.1 : ℝ) - meshAge Z.r₀ Z.σ (j.1+500) = Z.h/2 := by
    rw [Z.mesh_cast (by linarith), Z.mesh_cast (by push_cast; linarith)]
    push_cast
    linarith
  have hc := (Nat.ceil_lt_add_one (show 0 ≤ Z.h/5 by linarith)).le
  rw [e]
  exact ⟨by linarith,by linarith,Z.mesh_le _,by linarith⟩

/-- The best rewards at the mesh ages have slope one up to σ. -/
lemma paid_space.{v} (hS : UniformSpatialSlope.{v}) (hγ : γ ≤ 1) (h0 : 0 < om) (h1 : om < 1) :
    Paid.{v} (γ := γ) (P := P) (B := B) (A := A) (a := a) om fun Z k ω =>
      ∀ j ∈ Finset.range Z.Mc ×ˢ Z.offs ×ˢ Z.spans, ∀ z : ℤ,
        |(z:ℝ) - (k + j.2.1 : ℤ)| ≤ j.2.2 →
          |layerBest Z.X.d (eClocks Z.X ω) (sNoise Z.X ω) true (meshAge Z.r₀ Z.σ j.1) z -
            layerBest Z.X.d (eClocks Z.X ω) (sNoise Z.X ω) true (meshAge Z.r₀ Z.σ j.1)
              (k + j.2.1)| ≤ j.2.2 + Z.σ := by
  obtain ⟨p,-,hS⟩ := hS
  obtain ⟨C,c,hC,hc,hS⟩ := hS om h0 h1
  refine paid_of (ρ := 1/1000) (K := max C (10^45)) (c₀ := c/2) (H := 1) (n := 3 * (P+2))
    (by norm_num) (by positivity) (by positivity) (by norm_num) fun Z _ => ?_
  refine space_tests (K := max C (10^45)) hS Z.one (by norm_num) (by positivity) (le_max_left _ _)
    hc h0 h1 (Finset.range Z.Mc ×ˢ Z.offs ×ˢ Z.spans) (fun j => j.2.1)
    (fun j => meshAge Z.r₀ Z.σ j.1) (fun j => j.2.2) Z.σ ?_
    ((Z.triple_high hγ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by have := Z.h_pos; positivity))) fun j hj => ⟨?_,Z.mesh_le _⟩
  · rw [Z.σ_cast]; linarith
  · exact (Finset.mem_Icc.1 (Finset.mem_product.1 (Finset.mem_product.1 hj).2).2).1

/-- The route from k through all slabs. -/
lemma paid_long.{v} (h0 : 0 < om) (h1 : om < 1) :
    Paid.{v} (γ := γ) (P := P) (B := B) (A := A) (a := a) om fun Z k ω =>
      ∀ j ∈ ({0} : Finset ℤ), RedrawTest (Z.len/2) (Z.r₀ - Z.len.toNNReal) Z.r₀ {k + j}
        (eClocks Z.X ω) (sNoise Z.X ω) := by
  refine paid_of (ρ := 1) (K := 10^45) (c₀ := 3/31/2) (H := 1) (n := 3 * (P+2))
    (by norm_num) (by positivity) (by positivity) (by norm_num) fun Z _ => ?_
  refine calm_tests (K := 10^45) Z.one (by norm_num) (by norm_num) h0 h1 {0} id
    (fun _ => Z.r₀ - Z.len.toNNReal) (fun _ => Z.r₀) (fun _ => Z.len/2)
    (Z.few (by norm_num)) fun j _ => ?_
  have h2 := Z.len_low
  have h3 := Z.one
  have h4 := Z.r₀_room
  refine ⟨by linarith,by linarith,tsub_le_self,Z.r₀_le,?_⟩
  rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]; linarith),
    Real.coe_toNNReal _ (by linarith)]
  linarith

/-- Short routes between the cut and the slabs. -/
lemma paid_top.{v} (h0 : 0 < om) (h1 : om < 1) :
    Paid.{v} (γ := γ) (P := P) (B := B) (A := A) (a := a) om fun Z k ω =>
      ∀ j ∈ ({0,1} : Finset ℤ), RedrawTest (Z.h/2) Z.r₀ Z.r {k + j}
        (eClocks Z.X ω) (sNoise Z.X ω) := by
  refine paid_of (ρ := 1/1000) (K := 10^45) (c₀ := 3/31/2) (H := 2) (n := 3 * (P+2))
    (by norm_num) (by positivity) (by positivity) (by norm_num) fun Z hZ => ?_
  refine calm_tests (K := 10^45) Z.one (by norm_num) (by norm_num) h0 h1 {0,1} id
    (fun _ => Z.r₀) (fun _ => Z.r) (fun _ => Z.h/2) (Z.few (by norm_num)) fun j _ => ?_
  refine ⟨by linarith,by linarith,Z.r₀_le,le_rfl,?_⟩
  rw [Z.r₀_cast]; linarith

/-- The site k is reached from both sites at the cut. -/
lemma paid_next.{v} (hT : ReachTest.{v}) (h0 : 0 < om) (h1 : om < 1) :
    Paid.{v} (γ := γ) (P := P) (B := B) (A := A) (a := a) om fun Z k ω =>
      ∀ j ∈ ({0,1} : Finset ℤ), ∀ z : ℤ, |(z:ℝ) - (k + j : ℤ)| ≤ (1:ℕ) →
        ∃ (c : List ℤ) (q : ℝ), NoiseRoute Z.X.d (eClocks Z.X ω) (sNoise Z.X ω) Z.r₀ true Z.r
          (k + j) c z q := by
  refine paid_of (ρ := 1/1000) (K := 10^45) (c₀ := 1/8/2) (H := 2) (n := 3 * (P+2))
    (by norm_num) (by positivity) (by positivity) (by norm_num) fun Z hZ => ?_
  refine reach_tests (K := 10^45) hT Z.one (by norm_num) (by norm_num) h0 h1 {0,1} id
    (fun _ => Z.r₀) (fun _ => Z.r) (fun _ => 1) (Z.few (by norm_num)) fun j _ => ?_
  have e : (Z.r:ℝ) - Z.r₀ = Z.h := by rw [Z.r₀_cast]; ring
  rw [e]
  exact ⟨by linarith,by linarith,le_rfl,by push_cast; linarith⟩

/-- **The facts on the mesh.** -/
theorem paid_mesh.{v} (hT : ReachTest.{v}) (hS : UniformSpatialSlope.{v}) (hγ : γ ≤ 1)
    (h0 : 0 < om) (h1 : om < 1) :
    Paid.{v} (γ := γ) (P := P) (B := B) (A := A) (a := a) om fun Z k ω =>
      MeshFacts Z.X.d (eClocks Z.X ω) (sNoise Z.X ω) k Z.r₀ Z.r Z.σ Z.h Z.len Z.Λ := by
  refine ((paid_calm hγ h0 h1).and ((paid_wide hγ h0 h1).and ((paid_reach hT hγ h0 h1).and
    ((paid_space hS hγ h0 h1).and ((paid_long h0 h1).and ((paid_top h0 h1).and
      (paid_next hT h0 h1))))))).imp 1 fun Z hZ => ae_of_all _ fun ω k => ?_
  rintro ⟨f1,f2,f3,f4,f5,f6,f7⟩
  have hd := (unit_pos Z.X).le
  have hd1 : Z.X.d ≤ 1 := Real.sqrt_le_one.mpr Z.X.α.2.2
  have hh := Z.h_pos
  have hσ := Z.σ_cast
  have hσ0 : (0:ℝ) ≤ Z.σ := Z.σ.coe_nonneg
  have site {x : ℤ} : k + (x - k) = x := by ring
  have self (x : ℤ) : x ∈ ({x} : Finset ℤ) := Finset.mem_singleton_self x
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro m hm x hx t ht s hs e c y q p
    have g := f1 (m,x-k) (Finset.mem_product.2 ⟨Finset.mem_range.2 (Z.mem_mesh (by linarith)),
      Z.mem_offs hx⟩)
    simp only [site] at g
    exact g.calmer hd hd1 (self x) ht hs p
  · intro m hm y z hy hz
    by_cases e : y = z
    · subst e; simp
    have ne : 1 ≤ (y - z).natAbs := Int.natAbs_pos.2 (sub_ne_zero.2 e)
    have ab : (((y - z).natAbs : ℕ) : ℝ) = |(y:ℝ) - z| := by
      rw [Nat.cast_natAbs]; push_cast; rfl
    have g := f4 (m,z-k,(y-z).natAbs) (Finset.mem_product.2
      ⟨Finset.mem_range.2 (Z.mem_mesh hm),Finset.mem_product.2 ⟨Z.mem_offs hz,Finset.mem_Icc.2
        ⟨ne,Nat.le_floor ?_⟩⟩⟩) y
    · simp only [site, ab, le_rfl, forall_const] at g
      linarith [(abs_le.1 g).2]
    · rw [ab]
      have := abs_sub_le (y:ℝ) k z
      rw [abs_sub_comm (k:ℝ) z] at this
      linarith
  · intro m hm x hx c y q p
    have hm' : m + 500 < Z.Mc := Z.mem_mesh (by linarith)
    have g := f2 (m,x-k) (Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_range.2 (by omega),Z.mem_offs hx⟩,hm'⟩)
    simp only [site] at g
    have o := Z.mesh_anti (Nat.le_add_right m 500)
    have := (g.calmer hd hd1 (self x) ⟨o,le_rfl⟩ ⟨le_rfl,o⟩ p).2
    linarith
  · intro m hm x hx z hz
    have hm' : m + 500 < Z.Mc := Z.mem_mesh (by linarith)
    have g := f3 (m,x-k) (Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_range.2 (by omega),Z.mem_offs hx⟩,hm'⟩) z
    simp only [site] at g
    exact g (hz.trans (Nat.le_ceil _))
  · intro s hs hs' c y q p
    have g := f5 0 (Finset.mem_singleton_self _)
    rw [add_zero] at g
    have h2 := Z.len_low
    have o : Z.r₀ - Z.len.toNNReal ≤ s := by
      rw [tsub_le_iff_right, ← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ (by linarith)]
      linarith
    have := (g.calmer hd hd1 (self k) ⟨o.trans hs',le_rfl⟩ ⟨o,hs'⟩ p).1
    linarith
  · intro i hi c y q p
    have g : RedrawTest (Z.h/2) Z.r₀ Z.r {i} (eClocks Z.X ω) (sNoise Z.X ω) := by
      rcases hi with rfl | rfl
      · simpa using f6 0 (by simp)
      · exact f6 1 (by simp)
    obtain ⟨a1,a2⟩ := g.calmer hd hd1 (self i) ⟨Z.r₀_le,le_rfl⟩ ⟨le_rfl,Z.r₀_le⟩ p
    exact ⟨by linarith,by linarith⟩
  · intro i hi
    rcases hi with rfl | rfl
    · simpa using f7 0 (by simp) i (by simp)
    · exact f7 1 (by simp) k (by push_cast; simp)

end TetrominoDeposition.Mix
