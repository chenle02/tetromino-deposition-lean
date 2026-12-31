/-
Le Chen. A weighted sum over the sites that the chosen path can reach, one unit of time after
another. It bounds the waits of all paths from one output at once, for every slope and both
orders of ties. Deterministic part of L:power-waits. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Mix.CellWalk

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Mix

open Graphical Cell Retention

/-- All launches of a site, from its two streams. -/
def total (x : ClockField) : Counts := fun i t => x (i,true) t + x (i,false) t

/-- The ends of the window number j, of length at most 2/M, in the unit cell. -/
def lowEnd (M j : ℕ) : Time := (j : Time) / M
def highEnd (M j : ℕ) : Time := min (((j+2 : ℕ) : Time) / M) 1

/-- Two launches of y, or one of y and one of a neighbour, in one window. -/
def pairIn (n : Counts) (M j : ℕ) (y : ℤ) : Prop :=
  n y (lowEnd M j) + 2 ≤ n y (highEnd M j) ∨
    n y (lowEnd M j) < n y (highEnd M j) ∧
      (n (y+1) (lowEnd M j) < n (y+1) (highEnd M j) ∨
        n (y-1) (lowEnd M j) < n (y-1) (highEnd M j))

def crowdIn (n : Counts) (M : ℕ) (y : ℤ) : Prop :=
  n y 0 < n y (1/M) ∨ ∃ j < M, pairIn n M j y

def quietIn (x : ClockField) (y z : ℤ) : Prop := z = y ∧ x (y,true) 0 = x (y,true) 1

/-- The weight of a step from y to z in the unit cell of the field x. -/
def cellWeight (M : ℕ) (θ : ℝ≥0∞) (x : ClockField) (y z : ℤ) : ℝ≥0∞ :=
  (if quietIn x y z then 1 else 0) +
    if reach (total x) 0 1 y z then (if crowdIn (total x) M y then 1 else 0) + θ else 0

/-- The weights multiplied over k unit cells above r. -/
def walkSum (M : ℕ) (θ : ℝ≥0∞) (x : ClockField) (r : Time) : ℕ → ℤ → ℝ≥0∞
  | 0, _ => 1
  | k+1, y => ∑' z, cellWeight M θ (restart (fun _ => r+k) x) y z * walkSum M θ x r k z

variable {O : ParentHistory} {n : Counts} {u : ℝ} {r s t v T κ : Time} {i y z c : ℤ}
  {l : List Slot} {M j k : ℕ} {θ : ℝ≥0∞} {x x' : ClockField}

lemma total_field (ho : good O.1.1) : total (fieldOf O.1.1 O.1.2) = O.1.1 := by
  funext i t
  exact (decomposition _ ho.1 O.1.2).1 i t

/-- The restarted counts of a site. -/
def lifted (s : Time) (n : Counts) : Counts := fun i t => n i (s+t) - n i s

lemma total_restart (hm : ∀ p, Monotone (x p)) (s : Time) :
    total (restart (fun _ => s) x) = lifted s (total x) := by
  funext i t
  have h₁ := hm (i,true) (le_self_add : s ≤ s+t)
  have h₂ := hm (i,false) (le_self_add : s ≤ s+t)
  simp only [total,restart,lifted]
  omega

lemma field_mono (ho : good O.1.1) (p : Tag) : Monotone (fieldOf O.1.1 O.1.2 p) :=
  (((decomposition _ ho.1 O.1.2).2 p.2).1 p.1).2.1

lemma lifted_lt (hn : regular n) (s : Time) {a b : Time}
    (h : n i (s+a) < n i (s+b)) : lifted s n i a < lifted s n i b := by
  have h₁ := (hn i).2.1 (le_self_add : s ≤ s+a)
  simp only [lifted]
  omega

lemma lifted_two (hn : regular n) (s : Time) {a b : Time}
    (h : n i (s+a) + 2 ≤ n i (s+b)) : lifted s n i a + 2 ≤ lifted s n i b := by
  have h₁ := (hn i).2.1 (le_self_add : s ≤ s+a)
  simp only [lifted]
  omega

lemma reach_lift (hn : regular n) (h : reach n s (s+1) y z) : reach (lifted s n) 0 1 y z :=
  fun i hi => lifted_lt hn s (by simpa using h i hi)

/-- Two rings of one site count twice. -/
lemma two_rings (hn : regular n) {a b : Time} (hs : s < a) (hab : a < b) (hb : b ≤ t)
    (ha : ring n i a) (hr : ring n i b) : n i s + 2 ≤ n i t := by
  have h₁ : n i s < n i a := count_ring hn ⟨hs,le_rfl⟩ ha
  have h₂ : n i a < n i t := count_ring hn ⟨hab,hb⟩ hr
  omega

/-- The window that holds two launches at distance at most 1/M. -/
lemma window_pair (hM : 0 < M) {a b : Time} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (hd : b ≤ a + 1/M) : ∃ j < M, lowEnd M j < a ∧ b ≤ highEnd M j := by
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have ha' : (0:ℝ) < a := ha
  have hb' : (b:ℝ) ≤ 1 := hb
  have hab' : (a:ℝ) < b := hab
  have hd' : (b:ℝ) ≤ a + 1/M := by exact_mod_cast hd
  let q := ⌈(a:ℝ)*M⌉₊
  have hq : 0 < q := Nat.ceil_pos.mpr (mul_pos ha' hM')
  have h₁ : (a:ℝ)*M ≤ q := Nat.le_ceil _
  have h₂ : (q:ℝ) < a*M+1 := Nat.ceil_lt_add_one (mul_pos ha' hM').le
  have hj : ((q-1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub hq]; simp
  refine ⟨q-1,?_,?_,le_min ?_ hb⟩
  · have : (q:ℝ) < M+1 := by nlinarith
    have : q < M+1 := by exact_mod_cast this
    omega
  · apply NNReal.coe_lt_coe.mp
    rw [lowEnd,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_natCast,hj,div_lt_iff₀ hM']
    linarith
  · apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_natCast,le_div_iff₀ hM',
      show ((q-1+2 : ℕ) : ℝ) = q + 1 by rw [Nat.cast_add,hj]; norm_num; ring]
    have := mul_le_mul_of_nonneg_right hd' hM'.le
    rw [add_mul,one_div,inv_mul_cancel₀ hM'.ne'] at this
    linarith

lemma crowd_lift (hn : regular n) (hM : 0 < M) (h : crowded n s (s+1) (1/M) y) :
    crowdIn (lifted s n) M y := by
  obtain ⟨v,hv,hr,h|⟨c,hc,a,ha,hra,hd⟩⟩ := h
  · exact Or.inl (lifted_lt hn s (by simpa using count_ring hn ⟨hv.1,h⟩ hr))
  right
  obtain ⟨a,rfl⟩ := exists_add_of_le ha.1.le
  obtain ⟨v,rfl⟩ := exists_add_of_le hv.1.le
  have ha₀ : 0 < a := by simpa using ha.1
  have hav : a < v := by simpa using ha.2
  have hv₁ : v ≤ 1 := by simpa using hv.2
  obtain ⟨j,hj,hl,hu⟩ := window_pair hM ha₀ hav hv₁ (by simpa [add_assoc] using hd)
  have hl' : s + lowEnd M j < s + a := by simpa using hl
  have hu' : s + v ≤ s + highEnd M j := by simpa using hu
  refine ⟨j,hj,?_⟩
  have hy : lifted s n y (lowEnd M j) < lifted s n y (highEnd M j) :=
    lifted_lt hn s (count_ring hn ⟨hl'.trans ha.2,hu'⟩ hr)
  have hz : lifted s n (y+c) (lowEnd M j) < lifted s n (y+c) (highEnd M j) :=
    lifted_lt hn s (count_ring hn ⟨hl',ha.2.le.trans hu'⟩ hra)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with rfl|rfl|rfl
  · exact Or.inr ⟨hy,Or.inr hz⟩
  · rw [add_zero] at hra
    exact Or.inl (lifted_two hn s (two_rings hn hl' ha.2 hu' hra hr))
  · exact Or.inr ⟨hy,Or.inl hz⟩

/-- One cell: the chosen path takes a step whose weight pays for its wait. -/
lemma step_weight (ho : good O.1.1) (hM : 0 < M) {L : ℝ} (hL : 0 ≤ L) (hrs : r ≤ s)
    (hsT : s+1 ≤ T) (h : visits u O (Ioc r (s+1)) y l) :
    ∃ z m, visits u O (Ioc r s) z m ∧
      ENNReal.ofReal (Real.exp (-(L*M*waitLength O r T l))) ≤
        cellWeight M (ENNReal.ofReal (Real.exp (-L)))
          (restart (fun _ => s) (fieldOf O.1.1 O.1.2)) y z *
        ENNReal.ofReal (Real.exp (-(L*M*waitLength O r T m))) := by
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hs : s ∈ Icc r (s+1) := ⟨hrs,le_self_add⟩
  have hf : total (restart (fun _ => s) (fieldOf O.1.1 O.1.2)) = lifted s O.1.1 := by
    rw [total_restart (field_mono ho),total_field ho]
  have hsame {w w' : Time} (hw : w ≤ w') :
      ENNReal.ofReal (Real.exp (-(L*M*w'))) ≤ ENNReal.ofReal (Real.exp (-(L*M*w))) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hw) (mul_nonneg hL hM'.le))))
  by_cases hq : fieldOf O.1.1 O.1.2 (y,true) s = fieldOf O.1.1 O.1.2 (y,true) (s+1)
  · have hy : ∀ v ∈ Ioc s (s+1), ring O.1.1 y v → O.1.2 (slotAt O.1.1 y v) = false := by
      intro v hv hr
      by_contra hb
      have hr' : ring (stream true O.1.1 O.1.2) y v :=
        (stream_ring ho.1 _ _).mpr ⟨hr,Bool.not_eq_false _ ▸ hb⟩
      exact (count_ring ((decomposition _ ho.1 O.1.2).2 true).1 hv hr').ne hq
    obtain ⟨m,hm,hw⟩ := walk_stay ho hs hsT h hy
    refine ⟨y,m,hm,(hsame hw).trans (le_mul_of_one_le_left' ?_)⟩
    unfold cellWeight
    rw [ite_eq_left (show quietIn _ y y from ⟨rfl,by simp [restart,hq]⟩)]
    exact le_self_add
  have hlt : fieldOf O.1.1 O.1.2 (y,true) s < fieldOf O.1.1 O.1.2 (y,true) (s+1) :=
    lt_of_le_of_ne (field_mono ho _ le_self_add) hq
  obtain ⟨v,hv,hr⟩ := ring_count ((decomposition _ ho.1 O.1.2).2 true).1 hlt
  obtain ⟨hr,hb⟩ := (stream_ring ho.1 _ _).mp hr
  by_cases hc : crowded O.1.1 s (s+1) (1/M) y
  · obtain ⟨z,m,hm,hre,hw⟩ := walk_down ho hs hsT h
    refine ⟨z,m,hm,(hsame hw).trans (le_mul_of_one_le_left' ?_)⟩
    unfold cellWeight
    rw [hf,ite_eq_left (reach_lift ho.1 hre),ite_eq_left (crowd_lift ho.1 hM hc)]
    exact le_add_self.trans' le_self_add
  · obtain ⟨z,m,hm,hre,hw⟩ := walk_wait ho hs hsT h hv hr hb le_rfl hc
    refine ⟨z,m,hm,?_⟩
    refine le_trans ?_ (mul_le_mul_left (show ENNReal.ofReal (Real.exp (-L)) ≤ _ from ?_) _)
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hw' : (waitLength O r T m : ℝ) + 1/M ≤ waitLength O r T l := by exact_mod_cast hw
      have := mul_le_mul_of_nonneg_left hw' (mul_nonneg hL hM'.le)
      rw [mul_add,mul_assoc L (M:ℝ) (1/M),mul_one_div_cancel hM'.ne'] at this
      linarith
    · unfold cellWeight
      rw [hf,ite_eq_left (reach_lift ho.1 hre)]
      exact le_add_self.trans le_add_self

/-- The sum bounds the waits of the chosen path from y, for every slope. -/
theorem wait_sum (ho : good O.1.1) (hM : 0 < M) {L : ℝ} (hL : 0 ≤ L) (hrs : r ≤ s) (k : ℕ)
    (hk : s + k ≤ T) (h : visits u O (Ioc r (s+k)) y l) :
    ENNReal.ofReal (Real.exp (-(L*M*waitLength O r T l))) ≤
      walkSum M (ENNReal.ofReal (Real.exp (-L))) (fieldOf O.1.1 O.1.2) s k y := by
  induction k generalizing y l with
  | zero =>
    rw [walkSum]
    refine ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
    positivity
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc] at hk h
    obtain ⟨z,m,hm,hw⟩ := step_weight ho hM hL (hrs.trans le_self_add) hk h
    refine hw.trans (le_trans ?_ (ENNReal.le_tsum z))
    exact mul_le_mul_right (ih (le_self_add.trans hk) hm) _

end TetrominoDeposition.Mix
