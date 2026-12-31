/-
Le Chen. The finite family of boxes. A box has a panel, one of finitely many centres and
a level. Each line picks one box on each panel, and the picked boxes do not meet. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.OnGrid
public import TetrominoDeposition.Shells.Lines.RightTarget
public import TetrominoDeposition.Shells.Lines.LineMeas

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Lines

open Variables (Scales)
open Insertion

/-- The panel, the centre and the level of a box. -/
abbrev Boxes (K m : ℕ) := Fin K × Fin (2*m+1) × Bool

variable {S : Scales} {a r s d t g D δ R₀ w : ℝ} {K m k₀ : ℕ}

/-- The box of the line l on the panel n with the level e. -/
def pick (S : Scales) (r s d t : ℝ) (K m : ℕ) [NeZero K] (l : Datum) (n : ℕ) (e : Bool) :
    Boxes K m :=
  (Fin.ofNat K n,Fin.ofNat (2*m+1) (slot S r s d t l n+m).toNat,e)

/-- The centre of a box. -/
def place (S : Scales) (s : ℝ) (i : Boxes K m) : ℝ := S.W s*(((i.2.1:ℕ):ℝ)-m)

theorem pick_place [NeZero K] {l : Datum} {n : ℕ} (hn : n < K)
    (h : |(slot S r s d t l n:ℝ)| ≤ m) (e : Bool) :
    ((pick S r s d t K m l n e).1:ℕ) = n ∧
      place S s (pick S r s d t K m l n e) = cen S r s d t l n := by
  have h₁ : |slot S r s d t l n| ≤ m := by exact_mod_cast h
  have h₂ := abs_le.mp h₁
  refine ⟨Nat.mod_eq_of_lt hn,?_⟩
  have h₃ : (((slot S r s d t l n+m).toNat % (2*m+1) : ℕ):ℤ) = slot S r s d t l n+m := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have h₄ : (((slot S r s d t l n+m).toNat % (2*m+1) : ℕ):ℝ) = slot S r s d t l n+m := by
    have := congrArg (Int.cast : ℤ → ℝ) h₃
    push_cast at this ⊢
    exact this
  change S.W s*((((slot S r s d t l n+m).toNat % (2*m+1) : ℕ):ℝ)-m) = _
  rw [h₄,add_sub_cancel_right]
  rfl

theorem pick_meas [NeZero K] (n : ℕ) (e : Bool) (i : Boxes K m) :
    MeasurableSet {l | pick S r s d t K m l n e = i} := by
  have h : Measurable fun l : Datum => slot S r s d t l n := by
    unfold slot
    exact round_meas (((at_meas d (n*t)).const_mul _).div_const _)
  exact h (MeasurableSet.of_discrete
    (s := {z : ℤ | ((Fin.ofNat K n,Fin.ofNat (2*m+1) (z+m).toNat,e) : Boxes K m) = i}))

variable {q : Boxes K m → Request} {o : Boxes K m → Origin}

/-- The boxes are in their panels, over the middle quarter, near their centres. -/
def Fitted (S : Scales) (a s w : ℝ) (q : Boxes K m → Request) (o : Boxes K m → Origin) : Prop :=
  ∀ i x y, Insertion.Inside (q i).band (o i) x y →
    x ∈ Ioo (a+((i.1:ℕ):ℝ)*s+3*s/8) (a+((i.1:ℕ):ℝ)*s+3*s/8+s/4) ∧ |(y:ℝ)-place S s i| ≤ w*S.W s

/-- The conditions on the grid for the lines l. -/
structure Grid (S : Scales) (r s d t g D δ w : ℝ) (K m : ℕ) {k₀ : ℕ} (l : Fin k₀ → Datum) :
    Prop where
  poss : 0 < s
  one : 1 ≤ S.W s
  posW : 0 < S.W r
  posd : 0 < d
  post : 0 < t
  full : K*t = d
  apart : 2*g < δ
  room : (w+1+1)*S.W s ≤ g*S.W r
  allowed : Allowed D δ d l
  count : ∀ i, ∀ n < K, |(slot S r s d t (l i) n:ℝ)| ≤ m

variable {l : Fin k₀ → Datum}

theorem Grid.time (h : Grid S r s d t g D δ w K m l) {n : ℕ} (hn : n < K) :
    (n:ℝ)*t ∈ Icc 0 d := by
  refine ⟨mul_nonneg n.cast_nonneg h.post.le,?_⟩
  rw [← h.full]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) h.post.le

theorem Grid.inside [NeZero K] (h : Grid S r s d t g D δ w K m l) (hq : Fitted S a s w q o)
    {i : Fin k₀} {n : ℕ} (hn : n < K) {e : Bool} {x : ℝ} {y : ℤ}
    (hx : Insertion.Inside (q (pick S r s d t K m (l i) n e)).band
      (o (pick S r s d t K m (l i) n e)) x y) :
    x ∈ Ioo (a+n*s+3*s/8) (a+n*s+3*s/8+s/4) ∧ |(y:ℝ)-cen S r s d t (l i) n| ≤ w*S.W s := by
  obtain ⟨h₁,h₂⟩ := pick_place hn (h.count i n hn) e
  have := hq _ x y hx
  rwa [h₁,h₂] at this

theorem Grid.placed [NeZero K] (h : Grid S r s d t g D δ w K m l) (hq : Fitted S a s w q o) :
    Placed K (pick S r s d t K m) a s (S.W r) g d t q o l := by
  intro i n hn e x z hx
  obtain ⟨h₁,h₂⟩ := h.inside hq hn hx
  have hs := h.poss
  refine ⟨⟨by linarith [h₁.1],by linarith [h₁.2]⟩,fun j hj hz => hj ?_⟩
  exact slot_apart h.one h.posW h.apart h.posd h.allowed (h.time hn) h.room hz (by simp) h₂

/-- The picked boxes do not meet. -/
theorem Grid.compatible [NeZero K] (h : Grid S r s d t g D δ w K m l)
    (hq : Fitted S a s w q o) (e : Fin k₀ → Fin K → Bool) :
    Compatible q o (picked (pick S r s d t K m) l e) := by
  intro b hb c hc hbc x y hx hy
  obtain ⟨⟨i,n⟩,-,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨⟨j,n'⟩,-,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨h₁,h₂⟩ := h.inside hq n.isLt hx
  obtain ⟨h₃,h₄⟩ := h.inside hq n'.isLt hy
  have hs := h.poss
  have hnn : n = n' := by
    have h₆ : ((n:ℕ):ℝ) < (n':ℕ)+1 := by
      refine lt_of_mul_lt_mul_right (a := s) ?_ hs.le
      linarith [h₁.1,h₃.2]
    have h₇ : ((n':ℕ):ℝ) < (n:ℕ)+1 := by
      refine lt_of_mul_lt_mul_right (a := s) ?_ hs.le
      linarith [h₃.1,h₁.2]
    have h₈ : (n:ℕ) < n'+1 := by exact_mod_cast h₆
    have h₉ : (n':ℕ) < n+1 := by exact_mod_cast h₇
    exact Fin.ext (by omega)
  subst hnn
  refine hbc ?_
  have hW : 0 < S.W s := zero_lt_one.trans_le h.one
  have hin : y ∈ tube (S.W r) g d t (l i) n :=
    slot_inner (ρ := 1) hW h.room h₂ (by simpa [siteWindow] using hW.le)
  obtain rfl := slot_apart h.one h.posW h.apart h.posd h.allowed (h.time n.isLt) h.room hin
    (by simp) h₄
  rfl

/-- All boxes are inside a strip with a margin in the sites. -/
theorem Fitted.strip (hq : Fitted S a s w q o) (hs : 0 < s) {W : ℝ}
    (hW : ∀ i : Boxes K m, |place S s i|+w*S.W s ≤ W) (i : Boxes K m) (x : ℝ) (y : ℤ)
    (h : Insertion.Inside (q i).band (o i) x y) :
    x ∈ Ioo a (a+K*s) ∧ y ∈ siteWindow 0 W := by
  obtain ⟨h₁,h₂⟩ := hq i x y h
  have h₃ : (((i.1:ℕ):ℝ)+1)*s ≤ K*s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast i.1.isLt) hs.le
  have h₄ : 0 ≤ ((i.1:ℕ):ℝ)*s := by positivity
  refine ⟨⟨by linarith [h₁.1],by linarith [h₁.2]⟩,?_⟩
  have h₅ := abs_add_le ((y:ℝ)-place S s i) (place S s i)
  rw [sub_add_cancel] at h₅
  change |(y:ℝ)-0| ≤ W
  rw [sub_zero]
  linarith [hW i]

end TetrominoDeposition.Shells.Lines
