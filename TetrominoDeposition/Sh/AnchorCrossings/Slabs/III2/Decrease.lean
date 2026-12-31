/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightTiltedProofDecrease.lean for
square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Cut
public import TetrominoDeposition.Shells.Tilted.Decrease

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

open Diameter TetrominoDeposition.Shells.Dual

variable {S : Scales} {v : ℝ → ℝ}

/-- The lower bound of E:tt-both-costs for paths over [a,a+t) from |x| ≤ L. -/
def CostBelow (v : ℝ → ℝ) (c q₀ L : ℝ) (X : AxisZ) (a t E : ℝ) : Prop :=
  ∀ s : History, Diameter.panel a t X s → |(s.start:ℝ)| ≤ L → |(s.displacement:ℝ)| ≤ q₀*t →
    c*part v t s.displacement - E ≤ III2.cost (v 0) s

/-- The upper bound of E:tt-both-costs for sites |x| ≤ L. -/
def CostAbove (v : ℝ → ℝ) (C q₀ L : ℝ) (X : AxisZ) (a t E : ℝ) : Prop :=
  ∀ x y : ℤ, |(x:ℝ)| ≤ L → |(y:ℝ)-x| ≤ q₀*t →
    ∃ p : History, Diameter.panel a t X p ∧ p.start = x ∧ p.finish = y ∧
      III2.cost (v 0) p ≤ C*part v t ((y:ℝ)-x) + E

lemma block_abs {d : ℕ → ℝ} {m : ℕ} {L : ℝ} (hd : ∑ k ∈ Finset.range m, |d k| ≤ L)
    {i n : ℕ} (hin : i+n ≤ m) : |block d i n| ≤ L := by
  have e : ∑ j ∈ Finset.range n, |d (i+j)| ≤ ∑ k ∈ Finset.range m, |d k| := by
    have h₁ : ∑ k ∈ Finset.range (i+n), |d k| ≤ ∑ k ∈ Finset.range m, |d k| :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr hin) (fun _ _ _ => abs_nonneg _)
    rw [Finset.sum_range_add] at h₁
    have h₂ : 0 ≤ ∑ k ∈ Finset.range i, |d k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  exact (Finset.abs_sum_le_sum_abs _ _).trans (e.trans hd)

lemma decreases (h : Standing S v) {c C q₁ : ℝ} (hc : 0 < c) (hC : 0 < C) (hq₁ : 0 < q₁) :
    ∃ q₀ G θ A : ℝ, 0 < q₀ ∧ q₀ ≤ q₁ ∧ 0 < G ∧ 0 < θ ∧ 0 < A ∧
      ∀ (X : AxisZ) (Y : ℕ → AxisZ) (m : ℕ) (a r E e T L g : ℝ) (q : History) (x : ℕ → ℝ),
        Cutting X → (∀ i < m, Cutting (Y i)) → 0 < r → 0 ≤ e → e ≤ E → 0 ≤ T →
        L ≤ q₀*r → Diameter.panel a (m*r) X q → q.start = 0 →
        (∀ q', Diameter.panel a (m*r) X q' → q'.start = 0 → g*q'.displacement-III2.cost (v 0) q' ≤
          g*q.displacement-III2.cost (v 0) q) →
        ∑ k ∈ Finset.range m, |pieceMove q a r k| ≤ L → III2.cost (v 0) q ≤ T →
        (∀ i n : ℕ, 0 < n → i+n ≤ m → CostBelow v c q₁ L X (a+i*r) (n*r) E ∧
          CostAbove v C q₁ L X (a+i*r) (n*r) E) →
        (∀ i < m, CostBelow v c q₁ L X (a+i*r) r e ∧ CostAbove v C q₁ L (Y i) (a+i*r) r e) →
        (∀ i < m, ∀ t, a ≤ t → t < a+m*r → ¬(a+i*r ≤ t ∧ t < a+i*r+r) →
          ∀ z, Launch X t z ↔ Launch (Y i) t z) →
        (∀ i < m, ∀ q', Diameter.panel a (m*r) (Y i) q' → q'.start = 0 →
          x i ≤ g*q.displacement-III2.cost (v 0) q-(g*q'.displacement-III2.cost (v 0) q')) →
        ∑ i ∈ Finset.range m, max 0 (x i)^2 ≤
          A*(((m:ℝ)^(-θ)*T+E)*(T+m*e)+m*e^2) := by
  obtain ⟨q₂,G,θ,hq₂,hG,hθ,hlarge⟩ := largest_piece h hc hC
  obtain ⟨q₃,-,hq₃,-,hn,-⟩ := three_parts h
  let A := C/c+2
  have hA : 0 < A := by positivity
  refine ⟨min q₁ (min q₂ q₃),G,θ,2*A^2*max G 1,lt_min hq₁ (lt_min hq₂ hq₃),min_le_left _ _,
    hG,hθ,by positivity,?_⟩
  intro X Y m a r E e T L g q x hX hY hr he heE hT hL hq hq₀ hopt hmove htot hblock hone hXY hx
  have hE := he.trans heE
  let k := pieceCost q a r (v 0)
  let d := pieceMove q a r
  have hLq : ∀ {q' : ℝ}, min q₁ (min q₂ q₃) ≤ q' → 0 < q' → ∀ n : ℕ, 0 < n → L ≤ q'*(n*r) := by
    intro q' h₁ h₂ n hn₀
    have h₃ : (1:ℝ) ≤ n := by exact_mod_cast hn₀
    calc L ≤ q'*r := hL.trans (mul_le_mul_of_nonneg_right h₁ hr.le)
      _ ≤ q'*(n*r) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr.le h₃) h₂.le
  have hL₀ : 0 ≤ L := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hmove
  have hsite : ∀ i n : ℕ, i+n ≤ m → |((cutOut q a r i n).start:ℝ)| ≤ L := by
    intro i n hin
    obtain ⟨-,s₁,-,-,-⟩ := block_pieces hX hr hq hin (v 0)
    obtain ⟨-,s₂,s₃,-,s₄⟩ := block_pieces hX hr hq (i := 0) (n := i) (by omega) (v 0)
    have z₀ : q.site (before (a+((0:ℕ):ℝ)*r)) = 0 := by
      rw [Nat.cast_zero,zero_mul,add_zero,← hq.2.1,← splice_start hX hq.1,hq₀]
    have z₁ : ((cutOut q a r i n).start:ℝ) = block d 0 i := by
      rw [← s₄,History.displacement,s₃,s₂,z₀,sub_zero,s₁]
      congr 3
      push_cast
      ring
    rw [z₁]
    exact block_abs hmove (by omega)
  have low : ∀ (i n : ℕ) (E' : ℝ), 0 < n → i+n ≤ m →
      CostBelow v c q₁ L X (a+i*r) (n*r) E' → c*part v (n*r) (block d i n)-E' ≤ block k i n := by
    intro i n E' hn₀ hin hb
    obtain ⟨s₁,-,-,s₂,s₃⟩ := block_pieces hX hr hq hin (v 0)
    rw [← s₂,← s₃]
    refine hb _ s₁ (hsite i n hin) ?_
    rw [s₃]
    exact (block_abs hmove hin).trans (hLq (min_le_left _ _) hq₁ n hn₀)
  have hpart₀ : part v (((0:ℕ):ℝ)*r) 0 = 0 := by simp [part]
  have hbig := hlarge m r E T k d hr hE hT
    (fun i n hin => by
      rcases Nat.eq_zero_or_pos n with rfl|hn₀
      · simp [block]
      · exact (block_abs hmove hin).trans
          (hLq ((min_le_right _ _).trans (min_le_left _ _)) hq₂ n hn₀))
    (fun i n hin => by
      rcases Nat.eq_zero_or_pos n with rfl|hn₀
      · rw [block_nil,block_nil,hpart₀]; linarith
      · exact low i n E hn₀ hin (hblock i n hn₀ hin).1)
    (fun i n hin => by
      rcases Nat.eq_zero_or_pos n with rfl|hn₀
      · rw [block_nil,block_nil,hpart₀]; linarith
      obtain ⟨s₁,-,-,s₂,s₃⟩ := block_pieces hX hr hq hin (v 0)
      have hd : (((cutOut q a r i n).finish:ℝ)-(cutOut q a r i n).start) = block d i n := by
        rw [← s₃,History.displacement,Int.cast_sub]
      obtain ⟨p,p₁,p₂,p₃,p₄⟩ := (hblock i n hn₀ hin).2 _ _ (hsite i n hin) (by
        rw [hd]
        exact (block_abs hmove hin).trans (hLq (min_le_left _ _) hq₁ n hn₀))
      rw [hd] at p₄
      rw [← s₂]
      refine (block_least hX hr hq (fun q' h₁ h₂ h₃ => ?_) hin p₁ p₂ p₃).trans p₄
      have h₄ := hopt q' h₁ (h₂.trans hq₀)
      have h₅ : q'.displacement = q.displacement := by
        rw [History.displacement,History.displacement,h₂,h₃]
      rw [h₅] at h₄
      linarith)
    (by
      have h₁ := pay_sum hX hq.1 (spliceFace_mono a hr.le)
        (fun _ => .inl rfl) (hq.2.1.trans (spliceFace_zero a r).symm) hq.2.2 (v 0)
      have : block k 0 m = III2.cost (v 0) q := by
        simp only [block,zero_add]
        exact h₁
      rw [this]
      exact htot)
  have htot' : block k 0 m ≤ T := by
    have h₁ := pay_sum hX hq.1 (spliceFace_mono a hr.le)
        (fun _ => .inl rfl) (hq.2.1.trans (spliceFace_zero a r).symm) hq.2.2 (v 0)
    have : block k 0 m = III2.cost (v 0) q := by
      simp only [block,zero_add]
      exact h₁
    rw [this]
    exact htot
  have one : ∀ i < m, 0 ≤ part v r (d i) ∧ c*part v r (d i)-e ≤ k i := by
    intro i hi
    have hb := (hone i hi).1
    have h₁ := low i 1 e one_pos hi (by rwa [Nat.cast_one,one_mul])
    rw [block_one,block_one,Nat.cast_one,one_mul] at h₁
    refine ⟨hn r _ hr.le ?_,h₁⟩
    have h₂ := (block_abs hmove (show i+1 ≤ m from hi)).trans
      (hLq ((min_le_right _ _).trans (min_le_right _ _)) hq₃ 1 one_pos)
    rwa [block_one,Nat.cast_one,one_mul] at h₂
  have hdec : ∀ i < m, x i ≤ A*(max 0 (k i)+e) := by
    intro i hi
    have hi' : i+1 ≤ m := hi
    obtain ⟨s₁,-,-,s₂,s₃⟩ := block_pieces hX hr hq hi' (v 0)
    rw [block_one] at s₂ s₃
    have hd : (((cutOut q a r i 1).finish:ℝ)-(cutOut q a r i 1).start) = d i := by
      change _ = pieceMove q a r i
      rw [← s₃,History.displacement,Int.cast_sub]
    have hdi := (block_abs hmove hi').trans (hLq (min_le_left _ _) hq₁ 1 one_pos)
    rw [block_one,Nat.cast_one,one_mul] at hdi
    obtain ⟨p,p₁,p₂,p₃,p₄⟩ := (hone i hi).2 _ _ (hsite i 1 hi') (by rw [hd]; exact hdi)
    rw [hd] at p₄
    obtain ⟨q',h₁,h₂,h₃,h₄⟩ := replace_block hX (hY i hi) hr hq hi'
      (by simpa only [Nat.cast_one,one_mul] using hXY i hi)
      (by rwa [Nat.cast_one,one_mul]) p₂ p₃ (v 0)
    have h₅ := hx i hi q' h₁ (h₂.trans hq₀)
    have h₆ : q'.displacement = q.displacement := by
      rw [History.displacement,History.displacement,h₂,h₃]
    rw [h₆,h₄,s₂] at h₅
    change x i ≤ g*q.displacement-III2.cost (v 0) q-(g*q.displacement-(III2.cost (v 0) q-k i+III2.cost (v 0) p))
      at h₅
    obtain ⟨h₇,h₈⟩ := one i hi
    have h₉ : part v r (d i) ≤ (max 0 (k i)+e)/c := by
      rw [le_div_iff₀ hc]
      linarith [le_max_right 0 (k i)]
    have h₁₀ : C*part v r (d i) ≤ C/c*(max 0 (k i)+e) := by
      calc _ ≤ C*((max 0 (k i)+e)/c) := mul_le_mul_of_nonneg_left h₉ hC.le
        _ = _ := by ring
    have h₁₁ : -e ≤ k i := by linarith [mul_nonneg hc.le h₇]
    have h₁₂ : 0 ≤ max 0 (k i) := le_max_left _ _
    change _ ≤ (C/c+2)*(max 0 (k i)+e)
    linarith
  have hmθ : 0 ≤ (m:ℝ)^(-θ) := by positivity
  have hS := decrease_squares (L := G*((m:ℝ)^(-θ)*T+E)) hA.le he (by positivity)
    (fun i hi => by linarith [one i hi,mul_nonneg hc.le (one i hi).1]) htot' hbig hdec
  refine hS.trans ?_
  have h₁ : G*((m:ℝ)^(-θ)*T+E)*(T+m*e)+m*e^2 ≤
      max G 1*(((m:ℝ)^(-θ)*T+E)*(T+m*e)+m*e^2) := by
    calc _ ≤ max G 1*(((m:ℝ)^(-θ)*T+E)*(T+m*e))+max G 1*(m*e^2) := by
          refine add_le_add ?_ (le_mul_of_one_le_left (by positivity) (le_max_right _ _))
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = _ := by ring
  calc _ ≤ 2*A^2*(max G 1*(((m:ℝ)^(-θ)*T+E)*(T+m*e)+m*e^2)) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by ring

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
