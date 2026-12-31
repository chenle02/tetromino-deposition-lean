/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorInteriorTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

/-- The full twelve-radius time strip, in the age coordinate. -/
def left (Q : Box) := Q.b.1 - 6*Q.r
def step (Q : Box) (k : ℕ) := (12*Q.r)/(k:ℝ)
def edge (Q : Box) (k : ℕ) (i : ℕ) := left Q + i*step Q k
def piece (Q : Box) (k : ℕ) (i : Fin k) := Icc (edge Q k i) (edge Q k i + step Q k)

variable {Q : Box} {k : ℕ} {a : ℝ}

lemma partition (hr : 0 < Q.r) (hk : 2400 < k) :
    0 < step Q k ∧ 2*step Q k < Q.r/100 ∧ edge Q k k = Q.b.1+6*Q.r := by
  have hk' : (2400:ℝ) < k := by exact_mod_cast hk
  have h : (0:ℝ) < k := by linarith
  refine ⟨by unfold step; positivity,?_,?_⟩
  · rw [step,← mul_div_assoc,div_lt_iff₀ h]
    nlinarith
  · rw [edge,step,mul_div_cancel₀ _ h.ne',left]
    ring

lemma edge_add (Q : Box) (k i : ℕ) : edge Q k (i+1) = edge Q k i + step Q k := by
  simp only [edge,Nat.cast_add,Nat.cast_one]
  ring

lemma piece_cover (hr : 0 < Q.r) (hk : 2400 < k)
    (ha : |a-Q.b.1| ≤ 4.5*Q.r) : ∃ i : Fin k, a ∈ piece Q k i := by
  obtain ⟨hl,_,he⟩ := partition hr hk
  have h₀ : left Q ≤ a := by unfold left; linarith [(abs_le.mp ha).1]
  have h₁ : a < edge Q k k := by rw [he];linarith [(abs_le.mp ha).2]
  let i := ⌊(a-left Q)/step Q k⌋₊
  have hi : edge Q k i ≤ a := by
    have hh := (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr h₀) hl.le))
    exact (le_sub_iff_add_le'.mp hh)
  have hi' : i < k := by
    by_contra! h
    exact not_le_of_gt h₁ ((show edge Q k k ≤ edge Q k i from
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hl.le)).trans hi)
  refine ⟨⟨i,hi'⟩,hi,?_⟩
  have hh := (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one ((a-left Q)/step Q k))
  change a ≤ left Q + (i:ℝ)*step Q k + step Q k
  unfold i
  linarith

/-- The strict inner piece argument of Shells/Interior/CylGrid.lean, for closed pieces and an open
observation window. -/
lemma piece_inside (hr : 0 < Q.r) (hk : 2400 < k)
    (ha : Q.b.1-4.5*Q.r ≤ a) (hb : a+Q.r/100 ≤ Q.b.1+4.5*Q.r) :
    ∃ i : Fin k, piece Q k i ⊆ Ioo a (a+Q.r/100) := by
  obtain ⟨hl,hs,he⟩ := partition hr hk
  have h₀ : left Q ≤ a := by unfold left; linarith
  let i := ⌊(a-left Q)/step Q k⌋₊ + 1
  have hi : a < edge Q k i := by
    have hh := (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one ((a-left Q)/step Q k))
    unfold edge i
    push_cast
    linarith
  have hi' : edge Q k i + step Q k < a+Q.r/100 := by
    have hh := (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr h₀) hl.le))
    unfold edge i
    push_cast
    linarith
  have h : i < k := by
    by_contra! hu
    have hh : edge Q k k ≤ edge Q k i :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hl.le)
    linarith
  exact ⟨⟨i,h⟩,fun _ hx => ⟨hi.trans_le hx.1,hx.2.trans_lt hi'⟩⟩

/-- Only pieces touching the central strip matter. -/
def Central (Q : Box) (k : ℕ) (i : Fin k) : Prop :=
  ∃ a ∈ piece Q k i, |a-Q.b.1| ≤ 4.5*Q.r

def PiecePass (Q : Box) (w : ℝ) (p q : History) (k : ℕ) (i : Fin k) : Prop :=
  (∀ c, IsLayer none c → age Q.d c ∈ piece Q k i → |(p.site c:ℝ)-q.site c| ≤ w*Q.W) ∧
  ∃ c, p.MeetsAt q none c ∧ age Q.d c ∈ piece Q k i

def PieceFail (Q : Box) (n : Counts) (σ w : ℝ) (k : ℕ) (x : Bool × Fin k) : Prop :=
  Central Q k x.2 ∧ ∃ p q, Retained Q n x.1 (σ*Q.B) p ∧
    Retained Q n x.1 (σ*Q.B) q ∧ ¬ PiecePass Q w p q k x.2

lemma pass_of_pieces {w : ℝ} {p q : History} (hr : 0 < Q.r) (hk : 2400 < k)
    (h : ∀ i, Central Q k i → PiecePass Q w p q k i) : Pass Q w p q := by
  constructor
  · intro c hc
    obtain ⟨i,hi⟩ := piece_cover hr hk hc.2
    exact (h i ⟨_,hi,hc.2⟩).1 c hc.1 hi
  · intro a ha hb
    obtain ⟨i,hi⟩ := piece_inside hr hk ha hb
    have hl : edge Q k i ∈ piece Q k i :=
      ⟨le_rfl,le_add_of_nonneg_right (partition hr hk).1.le⟩
    have he := hi hl
    have hc : Central Q k i :=
      ⟨_,hl,abs_le.mpr ⟨by linarith [he.1], by linarith [he.2]⟩⟩
    obtain ⟨c,hm,ht⟩ := (h i hc).2
    exact ⟨c,hm,hi ht⟩

lemma fail_cover {n : Counts} {σ w : ℝ} (hr : 0 < Q.r) (hk : 2400 < k)
    (h : Fail Q n σ w) : ∃ x, PieceFail Q n σ w k x := by
  obtain ⟨J,p,q,hp,hq,hbad⟩ := h
  by_contra hn
  exact hbad (pass_of_pieces hr hk fun i hi => by
    by_contra ht
    exact hn ⟨(J,i),hi,p,q,hp,hq,ht⟩)

end TetrominoDeposition.Sh.AnchorCylinder
