/- Le Chen. B2–B4. Packing and the multiplicity of a rounded centre at one radius, D. -/
module

public import TetrominoDeposition.Sh.CutMass.CoverFromShells
@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

namespace Tests

open Supply

variable {S : Scales} {g : ℝ → ℝ} {j : ℕ} {r n d₂ : ℝ}

lemma lattice (hr : 0 < r) {i k : ℤ} (h : i ≠ k) : r ≤ |r*i - r*k| := by
  rw [← mul_sub,abs_mul,abs_of_pos hr]
  apply le_mul_of_one_le_right hr.le
  rw [← Int.cast_sub,← Int.cast_abs]
  exact_mod_cast (show (1:ℤ) ≤ |i-k| from Int.add_one_le_of_lt (abs_pos.mpr (sub_ne_zero.mpr h)))

lemma spaced (S : Scales) (hr : 0 < r) (hw : 0 < S.W r) (A : Finset Index) :
    Spaced S r (A.image (centre S r)) := by
  intro z hz w hw' hne
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hw'
  let m := ⌈S.W r⌉
  by_cases h : ⌊(i.1 : ℝ)/r⌋ = ⌊(k.1 : ℝ)/r⌋
  · right
    have ht : ⌊(i.2 : ℝ)/m⌋ ≠ ⌊(k.2 : ℝ)/m⌋ := by
      intro he
      apply hne
      simp only [centre,h,show ⌊(i.2 : ℝ)/⌈S.W r⌉⌋ = ⌊(k.2 : ℝ)/⌈S.W r⌉⌋ from he]
    have hm : S.W r ≤ (m : ℝ) := Int.le_ceil _
    simp only [centre,Int.cast_mul]
    exact hm.trans (lattice (hw.trans_le hm) ht)
  · left
    simp only [centre,sub_sub_sub_cancel_right]
    exact lattice hr h

lemma fibre (S : Scales) (j : ℕ) (hw : 0 < S.W (radius j)) (A : Finset Index) (z : Point) :
    (A.filter fun ix => centre S (radius j) ix = z).card ≤
      2^j * ⌈S.W (radius j)⌉.toNat := by
  apply le_trans _ (Exchange.Moments.centre_fibre (r := 2^j) (by positivity) hw A (z.1,z.2))
  apply Finset.card_le_card
  intro ix hi
  obtain ⟨hi₀,he⟩ := Finset.mem_filter.mp hi
  subst z
  refine Finset.mem_filter.mpr ⟨hi₀,?_⟩
  simp only [Exchange.Moments.centre,centre,radius,Nat.cast_pow,Nat.cast_ofNat,Int.cast_mul]

lemma multiplicity (hs : S.Physical g) (ht : S.t₀ ≤ radius j)
    (hn : 1 ≤ n) (hu : radius j ≤ n^d₂) :
    ((2^j * ⌈S.W (radius j)⌉.toNat : ℕ) : ℝ) ≤ (S.W S.t₀ + 1) * n^(2*d₂) := by
  have h₀ := zero_lt_one.trans_le hs.t₀_ge
  have hr := h₀.trans_le ht
  have hw : 0 ≤ S.W (radius j) := sq_nonneg _
  have hw₀ : 0 ≤ S.W S.t₀ := sq_nonneg _
  have hrat := (div_le_iff₀ (hs.pos _ h₀)).mp (hs.ratios _ _ le_rfl ht).2.2
  have hwid : S.W (radius j) ≤ radius j * S.W S.t₀ := by
    have h := pow_le_pow_left₀ (hs.pos _ hr).le hrat 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (div_le_self hr.le hs.t₀_ge) hw₀)
  have hceil : (⌈S.W (radius j)⌉.toNat : ℝ) ≤ (S.W S.t₀ + 1) * radius j := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (Int.ceil_nonneg hw)]
    linarith [Int.ceil_lt_add_one (S.W (radius j)),hs.t₀_ge]
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show 2*d₂ = d₂*2 by ring,Real.rpow_mul (by positivity),Real.rpow_two]
  calc _ ≤ radius j * ((S.W S.t₀ + 1)*radius j) := mul_le_mul_of_nonneg_left hceil hr.le
       _ = (S.W S.t₀ + 1)*(radius j)^2 := by ring
       _ ≤ _ := by gcongr

lemma weighted (A : Finset Index) (S : Scales) (j : ℕ) (hw : 0 < S.W (radius j))
    (H : Point → Prop) :
    (A.filter fun ix => H (centre S (radius j) ix)).card ≤
      2^j * ⌈S.W (radius j)⌉.toNat * ((A.image (centre S (radius j))).filter H).card := by
  let F := (A.image (centre S (radius j))).filter H
  let L := fun z => A.filter fun ix => centre S (radius j) ix = z
  have hsub : (A.filter fun ix => H (centre S (radius j) ix)) ⊆ F.biUnion L := by
    intro ix h
    obtain ⟨hi,hh⟩ := Finset.mem_filter.mp h
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ hi,hh⟩,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (fun z _ => fibre S j hw A z)).trans_eq ?_))
  rw [Finset.sum_const,smul_eq_mul,mul_comm]

end Tests

end TetrominoDeposition.Sh.Cuts.Parts
