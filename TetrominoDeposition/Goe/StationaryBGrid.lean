/- Physical routes, scaled heights and lattice evaluations of compact limits. -/
module

public import TetrominoDeposition.Goe.StationaryBSlice
public import TetrominoDeposition.Goe.StationaryTarget
public import TetrominoDeposition.Goe.StationaryBTransfer
public import TetrominoDeposition.Goe.LatticeTarget
public import TetrominoDeposition.Shells.PassageAgreement.Triples
public import TetrominoDeposition.Cell.RealMaximum
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe

namespace StationaryB
open Graphical

def site (n : ℝ) (i : ℤ) : ℝ := i / n ^ (2/3 : ℝ)
def index (n y : ℝ) : ℤ := ⌊n ^ (2/3 : ℝ) * y⌋

lemma sites {n : ℕ → ℝ} (hp : ∀ k, 0 < n k) (hn : Tendsto n atTop atTop) (y : ℝ) :
    Tendsto (fun k => site (n k) (index (n k) y)) atTop (𝓝 y) := by
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)).comp hn
  have hl : Tendsto (fun k => y - 1 / (n k) ^ (2/3 : ℝ)) atTop (𝓝 y) := by
    simpa [one_div, Function.comp_def] using tendsto_const_nhds (x := y) |>.sub ht.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro k
    have h : 0 < (n k) ^ (2/3 : ℝ) := by have := hp k; positivity
    change y - 1 / n k ^ (2/3:ℝ) ≤ site (n k) (index (n k) y)
    rw [site, le_div_iff₀ h, sub_mul, div_mul_cancel₀ _ h.ne']
    unfold index
    linarith [Int.lt_floor_add_one ((n k) ^ (2/3 : ℝ) * y)]
  · intro k
    have h : 0 < (n k) ^ (2/3 : ℝ) := by have := hp k; positivity
    change site (n k) (index (n k) y) ≤ y
    rw [site, div_le_iff₀ h, mul_comm]
    exact Int.floor_le _

lemma on_site {n : ℝ} (hp : 0 < n) (Y : Profile ℝ) (i : ℤ) :
    scaledPath n Y (site n i) = Y i / n ^ (1/3 : ℝ) := by
  have ha : n ^ (2/3 : ℝ) ≠ 0 := by positivity
  simp [scaledPath, site, mul_div_cancel₀ _ ha, interpolated]

variable {T : Type} {N : T → Counts} {A : T → Cell.Bits}

abbrev Sample (T : Type) := (T × T) × Profile ℝ

def raw (N : T → Counts) (A : T → Cell.Bits) (n h : ℝ) (p : Sample T) (j : ℤ) : ℝ :=
  Endgame.height (N p.1.2) (A p.1.2) (n*h).toNNReal j p.2

def level (N : T → Counts) (A : T → Cell.Bits) (c n h : ℝ) (p : Sample T) (j : ℤ) : ℝ :=
  (raw N A n h p j - c*n*(h-0)) / n ^ (1/3 : ℝ)

def out (N : T → Counts) (A : T → Cell.Bits) (n h : ℝ) (p : Sample T) (y : ℝ) : ℝ :=
  scaledPath n (Ages.repin (raw N A n h p)) (site n (index n y))

lemma out_eq (N : T → Counts) (A : T → Cell.Bits) (c : ℝ) {n : ℝ} (hp : 0 < n)
    (h : ℝ) (p : Sample T) (y : ℝ) :
    out N A n h p y = level N A c n h p (index n y) - level N A c n h p (index n 0) := by
  rw [out, on_site hp]
  simp [index, Ages.repin, level, sub_div]

/-- On the positive half of the time axis it is the second clock sample that acts. -/
lemma raw_max {n h : ℝ} (hp : 0 < n) (hh : 0 < h) {p : Sample T}
    (hg : good (N p.1.2)) (j : ℤ) :
    IsGreatest {z | ∃ i r, r ∈ cutRewards (wholeAxis N A p.1) (n*0) (n*h) i j ∧
      z = p.2 i + r} (raw N A n h p j) := by
  let t := (n*h).toNNReal
  have e (i : ℤ) : cutRewards (wholeAxis N A p.1) (n*0) (n*h) i j =
      (fun q : ℤ => (q : ℝ)) '' Cell.weightsAt (N p.1.2) (Cell.marks (A p.1.2)) 0 t i j := by
    rw [← Shells.PassageAgreement.endpoint_values hg.1 _ (Cell.stored N A p.1.1) (show (0 : Time) ≤ t from bot_le)]
    unfold cutRewards Shells.PassageAgreement.pre
    rw [image_image]
    simp only [t, Real.coe_toNNReal _ (mul_pos hp hh).le, NNReal.coe_zero, mul_zero]
    rfl
  have hbest := Cell.profile_max (b := Cell.marks (A p.1.2)) (s := 0) (t := t) (y := j) hg p.2
  constructor
  · obtain ⟨⟨cs, i, q⟩, hr, hv⟩ := hbest.1
    exact ⟨i, q, (e i).symm ▸ mem_image_of_mem _ (show q ∈ Cell.weightsAt _ _ _ _ _ _
      from ⟨cs, hr⟩), hv.symm⟩
  · rintro z ⟨i, r, hr, rfl⟩
    rw [e] at hr
    obtain ⟨q, ⟨cs, hr⟩, rfl⟩ := hr
    exact hbest.2 ⟨(cs, i, q), hr, rfl⟩

/-- A winning route has a start in the given compact interval. -/
def Inside (N : T → Counts) (A : T → Cell.Bits) (n h R : ℝ) (p : Sample T) (j : ℤ) : Prop :=
  ∃ i : ℤ, |site n i| ≤ R ∧ ∃ r ∈ cutRewards (wholeAxis N A p.1) (n*0) (n*h) i j,
    raw N A n h p j = p.2 i + r

/-- The two estimates needed for convergence of the maximum. -/
def Test (R ε n : ℝ) (j : ℤ) (I : C(Square R, ℝ)) (X : C(ℝ, ℝ)) (z : ℝ) : Prop :=
  ∃ hj : site n j ∈ Icc (-R) R,
    (∀ i : ℤ, ∀ hi : site n i ∈ Icc (-R) R,
      X (site n i) + I (⟨_, hi⟩, ⟨_, hj⟩) - ε ≤ z) ∧
    ∃ i : ℤ, ∃ hi : site n i ∈ Icc (-R) R, z ≤ X (site n i) + I (⟨_, hi⟩, ⟨_, hj⟩) + ε

lemma test_level {c n h R ε : ℝ} {p : Sample T} {j : ℤ} {I : C(Square R, ℝ)}
    {X : C(ℝ, ℝ)} (hp : 0 < n) (hh : 0 < h) (hg : good (N p.1.2))
    (hx : ∀ x, X x = scaledPath n p.2 x) (hj : |site n j| ≤ R)
    (ha : SliceApproximation (wholeAxis N A p.1) c n h R ε I)
    (hi : Inside N A n h R p j) :
    Test R ε n j I X (level N A c n h p j) := by
  have hpos : 0 < n ^ (1/3 : ℝ) := by positivity
  refine ⟨abs_le.mp hj, ?_, ?_⟩
  · intro i hxi
    obtain ⟨hbest, he⟩ := ha i j hxi (abs_le.mp hj)
    have hle := (raw_max (A := A) hp hh hg j).2 ⟨i, _, hbest.1, rfl⟩
    have hs := div_le_div_of_nonneg_right hle hpos.le
    rw [hx, on_site hp, level, sub_div]
    rw [add_div] at hs
    rw [rescaledReward, sub_div] at he
    unfold site
    linarith [(abs_le.mp he).1]
  · obtain ⟨i, hxi, r, hr, hval⟩ := hi
    refine ⟨i, abs_le.mp hxi, ?_⟩
    obtain ⟨hbest, he⟩ := ha i j (abs_le.mp hxi) (abs_le.mp hj)
    have hs := div_le_div_of_nonneg_right (hbest.2 hr) hpos.le
    rw [hx, on_site hp, level, hval, sub_div, add_div]
    rw [rescaledReward, sub_div] at he
    unfold site
    linarith [(abs_le.mp he).2]


/-- The upper bound uses the continuous maximum over the whole compact segment.
For the lower bound it suffices to round a single interior maximizer. -/
theorem test_limit {n : ℕ → ℝ} (hp : ∀ k, 0 < n k) (hn : Tendsto n atTop atTop)
    {R y z : ℝ} (hy : |y| < R) {I : ℕ → C(Square R, ℝ)} {L : C(Square R, ℝ)}
    {X : ℕ → C(ℝ, ℝ)} {b : C(ℝ, ℝ)} {v : ℕ → ℝ}
    (ht : Tendsto (fun k => (I k, X k)) atTop (𝓝 (L,b)))
    (he : ∀ k, Test R (tol k) (n k) (index (n k) y) (I k) (X k) (v k))
    (hub : ∀ x : Segment R, b x + L (x, ⟨y, abs_le.mp hy.le⟩) ≤ z)
    (hlb : ∃ x : Segment R, |x.val| < R ∧ b x + L (x, ⟨y, abs_le.mp hy.le⟩) = z) :
    Tendsto v atTop (𝓝 z) := by
  have hr : -R ≤ R := by linarith [abs_nonneg y]
  let r := projIcc (-R) R hr
  have cr : Continuous r := continuous_projIcc
  let a := fun k => site (n k) (index (n k) y)
  let u := (L, b)
  let P := fun k => ((I k, X k), r (a k))
  let D : Segment R := ⟨y, abs_le.mp hy.le⟩
  have ha : Tendsto (fun k => r (a k)) atTop (𝓝 D) := by
    have hh := (cr.tendsto y).comp (sites hp hn y)
    rwa [show r y = D from projIcc_of_mem hr (abs_le.mp hy.le)] at hh
  have hP : Tendsto P atTop (𝓝 (u, D)) := ht.prodMk_nhds ha
  let score := fun (p : (C(Square R, ℝ) × C(ℝ, ℝ)) × Segment R) (x : Segment R) =>
    p.1.2 x + p.1.1 (x, p.2)
  have cs : Continuous (Function.uncurry score) := by unfold score Function.uncurry; fun_prop
  obtain ⟨x, hx, heq⟩ := hlb
  have hsup : IsGreatest (score (u, D) '' univ) z :=
    ⟨⟨x, mem_univ _, heq⟩, fun _ ⟨x', _, he'⟩ => he' ▸ hub x'⟩
  have hU := ((isCompact_univ.continuous_sSup (f := score) cs).tendsto (u, D)).comp hP
  rw [hsup.csSup_eq] at hU
  let q := fun k => site (n k) (index (n k) x)
  have hq : Tendsto (fun k => r (q k)) atTop (𝓝 x) := by
    have hh := (cr.tendsto x).comp (sites hp hn x)
    rwa [show r x = x from projIcc_val hr x] at hh
  have hL := (cs.tendsto ((u,D),x)).comp (hP.prodMk_nhds hq)
  rw [show Function.uncurry score ((u,D),x) = z from heq] at hL
  have h1 := hL.sub tol_zero
  have h2 := hU.add tol_zero
  rw [sub_zero] at h1
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [(sites hp hn x).abs.eventually_lt_const hx] with k hk
    obtain ⟨hj, lo, -⟩ := he k
    have hqk : q k ∈ Icc (-R) R := abs_le.mp hk.le
    change X k (r (q k)) + I k (r (q k), r (a k)) - tol k ≤ v k
    rw [show r (q k) = _ from projIcc_of_mem hr hqk, show r (a k) = _ from projIcc_of_mem hr hj]
    exact lo _ hqk
  · filter_upwards with k
    obtain ⟨hj, _, i, hi, hu⟩ := he k
    refine hu.trans (add_le_add ?_ le_rfl)
    have hb := (isCompact_univ.image (show Continuous (score (P k)) from
      cs.comp (continuous_const.prodMk continuous_id))).bddAbove
    have h := le_csSup hb (mem_image_of_mem _ (mem_univ (⟨_, hi⟩ : Segment R)))
    change X k (site (n k) i) + I k (⟨_, hi⟩, r (a k)) ≤ _ at h
    rw [show r (a k) = _ from projIcc_of_mem hr hj] at h
    exact h

end StationaryB
end TetrominoDeposition.Goe
