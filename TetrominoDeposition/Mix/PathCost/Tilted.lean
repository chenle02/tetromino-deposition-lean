/-
Le Chen. L:mix-a33: the lower bound at a tilt and the whole unit. The
flat winners of ⌈M⌉ pieces are joined from one output on. The path they form has a small cost
and a small displacement, so it serves all tilts |lam| ≤ P at once.
-/
module

public import TetrominoDeposition.Mix.PathCost.Winner
public import TetrominoDeposition.Mix.PathCost.Upper
import TetrominoDeposition.Cell.JoinRoute
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

universe v

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix.PathCost

open Ages Graphical Cell PathMotion
open Ages (Diagram)
open Cell.PhysicalModulus

variable {S : Type*} [MeasurableSpace S] {X : Diagram S}

/-- Paths of consecutive pieces, the last one first, form one path. -/
lemma runs_join {ω : S} {c : ℕ → ℝ} (hc : Antitone c) {s k : ℕ → ℤ} (n : ℕ)
    (h : ∀ i < n, ∃ cs, runs X ω (c (i+1)) (c i) cs (s (i+1)) (s i) (k i)) :
    ∃ cs, runs X ω (c n) (c 0) cs (s n) (s 0) (∑ i ∈ Finset.range n, k i) := by
  induction n with
  | zero =>
    refine ⟨[], ?_⟩
    unfold runs
    rw [Ioc_self, Finset.sum_range_zero]
    exact Route.stop fun _ hu => absurd hu (notMem_empty _)
  | succ n ih =>
    obtain ⟨l, hl⟩ := ih fun i hi => h i (hi.trans n.lt_succ_self)
    obtain ⟨l', hl'⟩ := h n n.lt_succ_self
    refine ⟨l ++ l', ?_⟩
    rw [Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range n, k i)]
    exact join_route (physical_mono X (hc n.le_succ)) (physical_mono X (hc n.zero_le)) hl hl'

/-- The sites of the joined winners, from the output y on. -/
def pickSites (X : Diagram S) (e h : ℝ) (n : ℕ) (y : ℤ) (ω : S) : ℕ → ℤ
  | 0 => y
  | j+1 => pickSites X e h n y ω j +
      (flatPick X h (pickSites X e h n y ω j)
        (pieceRecord X (e + ((n-1-j : ℕ):ℝ) * h) h ω)).2

/-- The size of the winner of the piece j. -/
def siteSize (X : Diagram S) (e h A : ℝ) (n : ℕ) (y : ℤ) (ω : S) (j : ℕ) : ℝ :=
  pickSize X h A (flatPick X h (pickSites X e h n y ω j)
    (pieceRecord X (e + ((n-1-j : ℕ):ℝ) * h) h ω))

/-- The joined winners reach all tilts, with an error of P + 1 times the sum of the sizes. -/
lemma picks_reach {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) {e h A P Z : ℝ}
    (he : 0 ≤ e) (hh : 0 ≤ h) (hP : 0 ≤ P) (n : ℕ) (y : ℤ)
    (hZ : ∑ j ∈ Finset.range n, siteSize X e h A n y ω j ≤ Z) (hA : 0 < A) (lam : ℝ)
    (hlam : |lam| ≤ P) : ∃ (cs : List ℤ) (x q : ℤ), pathOn X e (n * h) ω cs x y q ∧
      -((P + 1) * Z) ≤ lam * ((x:ℝ) - y) / A ^ 2 - pathCost X (n * h) q / A := by
  set s := pickSites X e h n y ω with hs
  have hpiece : ∀ j : ℕ, ∃ (cs : List ℤ) (q : ℤ),
      runs X ω (e + ((n-1-j : ℕ):ℝ) * h) (e + ((n-1-j : ℕ):ℝ) * h + h) cs (s (j+1)) (s j) q ∧
      |gain X h q| / A + |(s (j+1) : ℝ) - s j| / A ^ 2 = siteSize X e h A n y ω j := by
    intro j
    obtain ⟨cs, q, hq, hq'⟩ := pick_runs hn hd
      (add_nonneg he (mul_nonneg (n-1-j).cast_nonneg hh)) hh (s j)
    refine ⟨cs, q, hq, ?_⟩
    have h1 : (s (j+1) : ℝ) - s j = (flatPick X h (s j)
        (pieceRecord X (e + ((n-1-j : ℕ):ℝ) * h) h ω)).2 := by
      rw [hs, pickSites]
      push_cast
      ring
    rw [h1, siteSize, pickSize, gain, hq']
  choose l k hl hk using hpiece
  let c : ℕ → ℝ := fun i => e + ((n:ℝ) - i) * h
  have hc : Antitone c := antitone_nat_of_succ_le fun i => by
    simp only [c]
    push_cast
    nlinarith
  obtain ⟨cs, hcs⟩ := runs_join (X := X) (ω := ω) hc (s := s) (k := k) n fun i hi => ⟨l i, by
    have h1 : ((n-1-i : ℕ):ℝ) = n - (i+1) := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]
      push_cast
      ring
    have h2 := hl i
    rw [h1] at h2
    have h3 : c i = e + ((n:ℝ) - (i+1)) * h + h := by simp only [c]; ring
    have h4 : c (i+1) = e + ((n:ℝ) - (i+1)) * h := by simp only [c]; push_cast; ring
    rwa [h3, h4]⟩
  have hc0 : c 0 = e + n * h := by simp only [c, Nat.cast_zero, sub_zero]
  have hcn : c n = e := by simp only [c, sub_self, zero_mul, add_zero]
  have hg := gain_chain (X := X) c k n
  rw [hc0, hcn] at hcs hg
  rw [add_sub_cancel_left] at hg
  have hstep (i : ℕ) : c i - c (i+1) = h := by simp only [c]; push_cast; ring
  simp only [hstep] at hg
  refine ⟨cs, s n, _, hcs, ?_⟩
  set G := ∑ i ∈ Finset.range n, |gain X h (k i)| / A with hG
  set E := ∑ i ∈ Finset.range n, |(s (i+1) : ℝ) - s i| / A ^ 2 with hE
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun i _ => by positivity
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun i _ => by positivity
  have hsum : G + E ≤ Z := by
    rw [hG, hE, ← Finset.sum_add_distrib]
    simpa only [hk] using hZ
  have h1 : -G ≤ gain X (n * h) (∑ i ∈ Finset.range n, k i) / A := by
    rw [hg, Finset.sum_div, hG, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (neg_abs_le _) hA.le
  have h2 : |(s n : ℝ) - s 0| / A ^ 2 ≤ E := by
    rw [hE, ← Finset.sum_div, ← Finset.sum_range_sub (fun i => (s i : ℝ)) n]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have h3 : -(P * E) ≤ lam * ((s n : ℝ) - y) / A ^ 2 := by
    have h4 : |lam * ((s n : ℝ) - y) / A ^ 2| ≤ P * E := by
      rw [abs_div, abs_mul, abs_of_pos (show 0 < A ^ 2 by positivity), mul_div_assoc]
      exact mul_le_mul hlam h2 (by positivity) hP
    exact (neg_le_neg h4).trans (neg_abs_le _)
  have h5 : pathCost X (n * h) (∑ i ∈ Finset.range n, k i) =
      -gain X (n * h) (∑ i ∈ Finset.range n, k i) := by
    unfold pathCost gain
    ring
  rw [h5, neg_div, sub_neg_eq_add]
  have h6 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ P + 1 by linarith)
  have h7 := mul_nonneg hP hG0
  linarith

/-- The joined winners are one term of the sum over all sequences of sites. -/
lemma sizes_le_chain (e h A θ : ℝ) (n : ℕ) (y : ℤ) (ω : S) :
    ENNReal.ofReal (Real.exp (θ * ∑ j ∈ Finset.range n, siteSize X e h A n y ω j)) ≤
      ∑' v, chainWeight X (pickWeight X h A θ) e h n y v ω := by
  refine le_trans (le_of_eq ?_)
    (le_chain (pickWeight X h A θ) e h n (pickSites X e h n y ω) ω)
  rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pickWeight, ite_eq_left (by rw [pickSites])]
  rfl

/-- The lower bound of L:mix-a33 at the tilts |lam| ≤ P. -/
theorem uniformTiltLower (HD : UniformDisplacement.{v}) (P : ℝ) (hP : 0 ≤ P) :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A e u M : ℝ),
      1 ≤ r → IsScale X r A → 0 ≤ e → 1 ≤ u → 1 ≤ M → ∀ y : ℤ,
        X.law.real (reachesTilted X e r A P V u M y)ᶜ ≤ Real.exp (-u) := by
  obtain ⟨_, c, C, -, hc, hC, H⟩ := HD
  set J := max 1 (expMomentBound (2*C) (c/2) (c/4)) with hJ
  have hJ1 : 1 ≤ J := le_max_left _ _
  have hl := Real.log_nonneg hJ1
  have hθ : 0 < c/4 := by linarith
  set V₀ := (2 * Real.log J + 1) / (c/4) with hV₀
  have hV0 : 0 ≤ V₀ := by positivity
  refine ⟨(P + 1) * V₀ + 1, by nlinarith, ?_⟩
  intro S _ X r A e u M hr hA he hu hM y
  have hA0 : 0 < A := one_pos.trans_le hA.1
  have hM0 : 0 < M := by linarith
  set n := ⌈M⌉₊ with hn
  have hn1 : M ≤ n := Nat.le_ceil M
  have hn2 : (n:ℝ) ≤ 2 * M := by linarith [Nat.ceil_lt_add_one hM0.le]
  have hn0 : 0 < (n:ℝ) := hM0.trans_le hn1
  set h := M * r / n with hh
  have hh0 : 0 ≤ h := by positivity
  have hhr : h ≤ r := by
    rw [hh, div_le_iff₀ hn0, mul_comm r]
    exact mul_le_mul_of_nonneg_right hn1 (by linarith)
  have hnh : (n:ℝ) * h = M * r := by rw [hh]; field_simp
  have hrow := fun a => (pickWeight_row (X := X) hA0 hc hC
    (((H S X r A hr hA).2 h hh0 hhr).1) a).trans (ENNReal.ofReal_le_ofReal (le_max_right 1 _))
  have ht := chain_tail (X := X) (pickWeight_meas h A (c/4)) he hh0 (by linarith)
    (fun e' _ a b => (pickWeight_law e' h A (c/4) a b).le) hrow n {y} (n * Real.log J + u)
  have hval : (({y} : Finset ℤ).card : ℝ) * (J ^ n * Real.exp (-(n * Real.log J + u))) =
      Real.exp (-u) := by
    rw [Finset.card_singleton, Nat.cast_one, one_mul, neg_add, Real.exp_add, ← mul_assoc,
      Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by linarith),
      mul_inv_cancel₀ (by positivity), one_mul]
  rw [hval] at ht
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) ht
  filter_upwards [search_event X.clocks.1] with ω hω hbad
  by_contra hgood
  refine hbad fun lam hlam => ?_
  have hsum : ∑ j ∈ Finset.range n, siteSize X e h A n y ω j ≤ V₀ * (M + u) := by
    by_contra hlt
    refine hgood ⟨y, Finset.mem_singleton_self y,
      le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (sizes_le_chain e h A (c/4) n y ω)⟩
    have h1 := mul_le_mul_of_nonneg_left (not_le.1 hlt).le hθ.le
    have h2 : c/4 * (V₀ * (M + u)) = (2 * Real.log J + 1) * (M + u) := by
      rw [hV₀]
      field_simp
    have h3 := mul_le_mul_of_nonneg_right hn2 hl
    have h4 := mul_nonneg hl (show 0 ≤ u by linarith)
    linarith
  obtain ⟨cs, x, q, hp, hq⟩ := picks_reach hω.1 hω.2 he hh0 hP n y hsum hA0 lam hlam
  rw [hnh] at hp hq
  refine ⟨cs, x, q, hp, le_trans (neg_le_neg ?_) hq⟩
  linarith

/-- L:mix-a33 at the tilts: both bounds. -/
theorem uniformCostTilted (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v})
    (HD : UniformDisplacement.{v}) : UniformCostTilted.{v} := by
  intro P hP
  obtain ⟨U, t₁, hU, ht₁, h1⟩ := uniformTiltUpper HS HP HD P hP
  obtain ⟨V, hV, h2⟩ := uniformTiltLower HD P hP
  exact ⟨U, V, t₁, hU, hV, ht₁, fun S _ X r A e u M hr hA he hu hM =>
    ⟨h1 S X r A e u M hr hA he hu hM, h2 S X r A e u M (ht₁.trans hr) hA he hu hM⟩⟩

/-- **L:mix-a33.** L:mix-dual is not needed as an input: E:mix-45 takes the bound of φ from the
scales and the ratios. -/
theorem pathCostSupply : PathCostSupply.{v} := fun HS HP HD _ =>
  ⟨uniformCostPieces HD, uniformCostTilted HS HP HD, uniformCostLower HS HP HD⟩

end TetrominoDeposition.Mix.PathCost
