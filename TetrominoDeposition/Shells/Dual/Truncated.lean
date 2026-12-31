/-
Le Chen. The deterministic dual: the truncated supremum Φ, with the formula outside the cone.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Dual.Values

@[expose] public section
noncomputable section

open Set Filter Topology

namespace TetrominoDeposition.Shells.Dual

open Variables (Scales kappa)

variable {S : Scales} {v : ℝ → ℝ}

/-- Φ(h,x) = sup of p x − h κ(p) over |p| ≤ l. -/
def Phi (v : ℝ → ℝ) (l h x : ℝ) : ℝ :=
  sSup ((fun p => p * x - h * kappa v p) '' Icc (-l) l)

/-- A supremum over a subset dominating every element is the supremum. -/
lemma isLUB_of_dominated {T U : Set ℝ} {a : ℝ} (hTU : T ⊆ U)
    (hdom : ∀ y ∈ U, ∃ z ∈ T, y ≤ z) (hT : IsLUB T a) : IsLUB U a := by
  refine ⟨fun y hy => ?_, fun b hb => hT.2 fun z hz => hb (hTU hz)⟩
  obtain ⟨z, hz, hyz⟩ := hdom y hy
  exact hyz.trans (hT.1 hz)

namespace Standing

variable (h : Standing S v) {l : ℝ} (hl : 0 ≤ l)
include h hl

omit hl in
lemma image_compact (t x : ℝ) :
    IsCompact ((fun p => p * x - t * kappa v p) '' Icc (-l) l) :=
  isCompact_Icc.image
    ((continuous_id.mul continuous_const).sub (continuous_const.mul h.kappa_continuous))

omit h in
lemma image_nonempty (t x : ℝ) :
    ((fun p => p * x - t * kappa v p) '' Icc (-l) l).Nonempty :=
  (nonempty_Icc.mpr (by linarith)).image _

lemma Phi_isLUB (t x : ℝ) :
    IsLUB ((fun p => p * x - t * kappa v p) '' Icc (-l) l) (Phi v l t x) :=
  (h.image_compact t x).isLUB_sSup (image_nonempty (v := v) hl t x)

lemma le_Phi {t x p : ℝ} (hp : p ∈ Icc (-l) l) : p * x - t * kappa v p ≤ Phi v l t x :=
  (h.Phi_isLUB hl t x).1 ⟨p, hp, rfl⟩

lemma Phi_le {t x M : ℝ} (hM : ∀ p ∈ Icc (-l) l, p * x - t * kappa v p ≤ M) :
    Phi v l t x ≤ M :=
  (h.Phi_isLUB hl t x).2 (by rintro _ ⟨p, hp, rfl⟩; exact hM p hp)

lemma Phi_attained (t x : ℝ) : ∃ p ∈ Icc (-l) l, Phi v l t x = p * x - t * kappa v p := by
  obtain ⟨p, hp, he⟩ := (h.image_compact t x).sSup_mem (image_nonempty (v := v) hl t x)
  exact ⟨p, hp, he.symm⟩

omit h in
lemma zero_mem : (0:ℝ) ∈ Icc (-l) l := ⟨by linarith, hl⟩

lemma Phi_nonneg (t x : ℝ) : 0 ≤ Phi v l t x := by
  have := h.le_Phi hl (t := t) (x := x) (zero_mem hl)
  simpa [kappa_zero] using this

lemma Phi_at_zero (x : ℝ) : Phi v l 0 x = l * |x| := by
  apply le_antisymm
  · apply h.Phi_le hl
    intro p hp
    simp only [zero_mul, sub_zero]
    calc p * x ≤ |p * x| := le_abs_self _
      _ = |p| * |x| := abs_mul p x
      _ ≤ l * |x| := mul_le_mul_of_nonneg_right (abs_le.mpr hp) (abs_nonneg x)
  · rcases le_total 0 x with hx | hx
    · have := h.le_Phi hl (t := 0) (x := x) (p := l) ⟨by linarith, le_rfl⟩
      rw [abs_of_nonneg hx]; simpa using this
    · have := h.le_Phi hl (t := 0) (x := x) (p := -l) ⟨le_rfl, by linarith⟩
      rw [abs_of_nonpos hx]; simpa using this

lemma Phi_anti {s t : ℝ} (hst : s ≤ t) (x : ℝ) : Phi v l t x ≤ Phi v l s x := by
  apply h.Phi_le hl
  intro p hp
  have := h.le_Phi hl (t := s) (x := x) hp
  nlinarith [mul_le_mul_of_nonneg_right hst (h.kappa_nonneg p)]

lemma kappa_le_l {p : ℝ} (hp : p ∈ Icc (-l) l) : kappa v p ≤ kappa v l :=
  h.kappa_abs_le (by rw [abs_of_nonneg hl]; exact abs_le.mpr hp)

lemma Phi_le_add (s t x y : ℝ) :
    Phi v l s x ≤ Phi v l t y + max l (kappa v l) * (|s - t| + |x - y|) := by
  apply h.Phi_le hl
  intro p hp
  have h1 := h.le_Phi hl (t := t) (x := y) hp
  have hk := h.kappa_le_l hl hp
  have hk0 := h.kappa_nonneg p
  have hpa : |p| ≤ l := abs_le.mpr hp
  have e1 : p * (x - y) ≤ l * |x - y| := by
    calc p * (x - y) ≤ |p * (x - y)| := le_abs_self _
      _ = |p| * |x - y| := abs_mul _ _
      _ ≤ l * |x - y| := mul_le_mul_of_nonneg_right hpa (abs_nonneg _)
  have e2 : (t - s) * kappa v p ≤ kappa v l * |s - t| := by
    calc (t - s) * kappa v p ≤ |s - t| * kappa v p := by
          apply mul_le_mul_of_nonneg_right _ hk0
          rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ |s - t| * kappa v l := mul_le_mul_of_nonneg_left hk (abs_nonneg _)
      _ = kappa v l * |s - t| := mul_comm _ _
  have e3 : l * |x - y| + kappa v l * |s - t| ≤ max l (kappa v l) * (|s - t| + |x - y|) := by
    have := abs_nonneg (x - y); have := abs_nonneg (s - t)
    nlinarith [le_max_left l (kappa v l), le_max_right l (kappa v l)]
  have : p * x - s * kappa v p = (p * y - t * kappa v p) + p * (x - y) + (t - s) * kappa v p := by
    ring
  linarith

lemma Phi_lipschitz (s t x y : ℝ) :
    |Phi v l s x - Phi v l t y| ≤ max l (kappa v l) * (|s - t| + |x - y|) := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [h.Phi_le_add hl s t x y]
  · have := h.Phi_le_add hl t s y x
    rw [abs_sub_comm t s, abs_sub_comm y x] at this
    linarith

lemma Phi_scale {t : ℝ} (ht : 0 < t) (x : ℝ) : Phi v l t x = t * Phi v l 1 (x / t) := by
  apply le_antisymm
  · apply h.Phi_le hl
    intro p hp
    have := h.le_Phi hl (t := 1) (x := x / t) hp
    have e : p * x - t * kappa v p = t * (p * (x / t) - 1 * kappa v p) := by
      field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left this ht.le
  · rw [← le_div_iff₀' ht]
    apply h.Phi_le hl
    intro p hp
    have := h.le_Phi hl (t := t) (x := x) hp
    rw [le_div_iff₀' ht]
    have e : t * (p * (x / t) - 1 * kappa v p) = p * x - t * kappa v p := by
      field_simp
    rw [e]; exact this

lemma Phi_abs_mono {x y : ℝ} (hxy : |x| ≤ |y|) (t : ℝ) :
    Phi v l t x ≤ Phi v l t y := by
  apply h.Phi_le hl
  intro p hp
  have hp' : (if 0 ≤ y then |p| else -|p|) ∈ Icc (-l) l := by
    have := abs_le.mpr hp
    split_ifs <;> constructor <;> linarith [abs_nonneg p]
  have := h.le_Phi hl (t := t) (x := y) hp'
  have hk : kappa v (if 0 ≤ y then |p| else -|p|) = kappa v p := by
    split_ifs
    · exact h.kappa_abs p
    · rw [h.kappa_neg, h.kappa_abs]
  rw [hk] at this
  have e : (if 0 ≤ y then |p| else -|p|) * y = |p| * |y| := by
    split_ifs with hy
    · rw [abs_of_nonneg hy]
    · rw [abs_of_neg (not_le.mp hy)]; ring
  rw [e] at this
  have : p * x ≤ |p| * |y| :=
    (le_abs_self _).trans ((abs_mul p x).trans_le
      (mul_le_mul_of_nonneg_left hxy (abs_nonneg p)))
  linarith

lemma Phi_abs (t x : ℝ) : Phi v l t |x| = Phi v l t x :=
  le_antisymm (h.Phi_abs_mono hl (by simp) t) (h.Phi_abs_mono hl (by simp) t)

/-- The quotient Φ(1,y)/y is nondecreasing for y > 0. -/
lemma Phi_quot {y y' : ℝ} (hy : 0 < y) (hyy : y ≤ y') :
    y' * Phi v l 1 y ≤ y * Phi v l 1 y' := by
  have hy' : 0 < y' := hy.trans_le hyy
  rw [← le_div_iff₀' hy']
  apply h.Phi_le hl
  intro p hp
  have := h.le_Phi hl (t := 1) (x := y') hp
  rw [le_div_iff₀' hy']
  have hk := h.kappa_nonneg p
  have : y * (p * y' - 1 * kappa v p) ≤ y * Phi v l 1 y' :=
    mul_le_mul_of_nonneg_left this hy.le
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ y' - y) hk]

lemma Phi_le_phi {x : ℝ} (hb : BddAbove (values v x)) : Phi v l 1 x ≤ phi v x := by
  apply h.Phi_le hl
  intro p _
  simpa using value_le_phi hb p

lemma Phi_one_zero : Phi v l 1 0 = 0 :=
  le_antisymm (h.Phi_le hl fun p _ => by simp [h.kappa_nonneg p]) (h.Phi_nonneg hl 1 0)

/-- Inside the cone the truncated supremum is the full one. -/
lemma Phi_cone {q : ℝ} (hmax : ∀ p, p * q - kappa v p ≤ l * q - kappa v l)
    {t x : ℝ} (ht : 0 < t) (hx : |x| ≤ q * t) :
    IsLUB (range fun p => p * x - t * kappa v p) (Phi v l t x) := by
  apply isLUB_of_dominated (image_subset_range _ _) _ (h.Phi_isLUB hl t x)
  rintro _ ⟨p, rfl⟩
  have hxq : x ≤ q * t := (le_abs_self x).trans hx
  have hxq' : -x ≤ q * t := (neg_le_abs x).trans hx
  rcases le_or_gt p l with hpl | hpl
  · rcases le_or_gt (-l) p with hpl' | hpl'
    · exact ⟨_, ⟨p, ⟨hpl', hpl⟩, rfl⟩, le_rfl⟩
    · -- p < -l: compare with -l
      refine ⟨_, ⟨-l, ⟨le_rfl, by linarith⟩, rfl⟩, ?_⟩
      have hm := hmax (-p)
      rw [h.kappa_neg] at hm
      show p * x - t * kappa v p ≤ (-l) * x - t * kappa v (-l)
      rw [h.kappa_neg l]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ -(p + l)) (by linarith : 0 ≤ x + q * t),
        mul_le_mul_of_nonneg_left hm ht.le]
  · refine ⟨_, ⟨l, ⟨by linarith, le_rfl⟩, rfl⟩, ?_⟩
    have hm := hmax p
    show p * x - t * kappa v p ≤ l * x - t * kappa v l
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ p - l) (by linarith : 0 ≤ q * t - x),
      mul_le_mul_of_nonneg_left hm ht.le]

/-- Outside the cone Φ(1,x) = l |x| − κ(l). -/
lemma Phi_outside {q : ℝ} (hmax : ∀ p, p * q - kappa v p ≤ l * q - kappa v l)
    {x : ℝ} (hx : q ≤ |x|) : Phi v l 1 x = l * |x| - kappa v l := by
  apply le_antisymm
  · apply h.Phi_le hl
    intro p hp
    have hpa : |p| ≤ l := abs_le.mpr hp
    have hm := hmax |p|
    rw [h.kappa_abs] at hm
    have : p * x ≤ |p| * |x| := (le_abs_self _).trans (abs_mul p x).le
    have : |p| * (|x| - q) ≤ l * (|x| - q) :=
      mul_le_mul_of_nonneg_right hpa (by linarith)
    simp only [one_mul]
    nlinarith
  · rcases le_total 0 x with hx0 | hx0
    · have := h.le_Phi hl (t := 1) (x := x) (p := l) ⟨by linarith, le_rfl⟩
      rw [abs_of_nonneg hx0]; linarith
    · have := h.le_Phi hl (t := 1) (x := x) (p := -l) ⟨le_rfl, by linarith⟩
      rw [h.kappa_neg] at this
      rw [abs_of_nonpos hx0]; linarith

end Standing

end TetrominoDeposition.Shells.Dual
