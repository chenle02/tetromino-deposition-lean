/-
Le Chen. L:tt-repeat from the cost comparison P:tt-cost. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Repeat.Limit
public import TetrominoDeposition.Shells.Repeat.Good
public import TetrominoDeposition.Shells.Repeat.Small
public import TetrominoDeposition.Shells.Repeat.Choice
import TetrominoDeposition.Cell.LinearTilt
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace TetrominoDeposition.Shells.Repeat

open Cell (AxisZ)
open Variables (Scales Shape)

lemma window_finite (y r : ℝ) : (siteWindow y r).Finite := by
  refine (Set.finite_Icc ⌊y-r⌋ ⌈y+r⌉).subset fun i hi => ?_
  have h := abs_le.1 (show |(i:ℝ)-y| ≤ r from hi)
  exact ⟨by exact_mod_cast (Int.floor_le (y-r)).trans (by linarith : y-r ≤ i),
    by exact_mod_cast (by linarith : (i:ℝ) ≤ y+r).trans (Int.le_ceil (y+r))⟩

/-- The charge of the distance to A. -/
def toll (β : ℝ) (A : Set ℤ) (x : ℤ) : ℝ :=
  β * Metric.infDist (x:ℝ) ((fun i : ℤ => (i:ℝ)) '' A)

section toll

variable {β : ℝ} {A : Set ℤ}

lemma toll_nonneg (hβ : 0 ≤ β) (x : ℤ) : 0 ≤ toll β A x := mul_nonneg hβ Metric.infDist_nonneg

lemma toll_zero {x : ℤ} (hx : x ∈ A) : toll β A x = 0 := by
  rw [toll, Metric.infDist_zero_of_mem (mem_image_of_mem _ hx), mul_zero]

lemma toll_lip (hβ : 0 ≤ β) (x x' : ℤ) : toll β A x' ≤ toll β A x + β*|(x':ℝ)-x| := by
  rw [toll, toll, ← mul_add, ← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left Metric.infDist_le_infDist_add_dist hβ

lemma toll_near (hA : A.Nonempty) (hf : A.Finite) (x : ℤ) :
    ∃ x' ∈ A, β*|(x':ℝ)-x| ≤ toll β A x := by
  obtain ⟨_, ⟨x', hx', rfl⟩, h⟩ :=
    (hf.image (fun i : ℤ => (i:ℝ))).isCompact.exists_infDist_eq_dist (hA.image _) (x:ℝ)
  refine ⟨x', hx', le_of_eq ?_⟩
  rw [toll, h, Real.dist_eq, abs_sub_comm]

end toll

lemma price_of {S : Scales} {F : Shape} {w : ℝ → ℝ} {B₀ q β : ℝ} (f : F.Valid S w B₀)
    (out : ∀ z, q ≤ |z| → 4*β*(1+|z|) ≤ F.Φ 1 z) : Price F.Φ F.C q β where
  nonneg l z hl := f.nonneg l z hl
  zero l hl := f.at_origin hl
  lip l y z hl := by
    have := (abs_le.1 (f.lipschitz l l y z hl hl)).2
    rw [sub_self, abs_zero, zero_add] at this
    linarith
  out l z hl hz := by
    have h1 : |z/l| = |z|/l := by rw [abs_div, abs_of_pos hl]
    have h2 := out (z/l) (by rw [h1, le_div_iff₀ hl]; exact hz)
    rw [f.at_ratio hl]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h2 hl.le)
    rw [h1]; field_simp

section scale

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Graphical.Counts} {B : Ω → Cell.Bits} {α : unitInterval}
  {S : Scales} {w : ℝ → ℝ} {F : Shape} {A B' J : Set ℤ}
  {B₀ C u v ε q β A₀ ρ δ e h a s z ε₀ Mc : ℝ} {k k' : ℕ}

/-- The assertion at one scale s, with h the height, δ the least length of a
piece and e the error on pieces of length of order h. -/
lemma at_scale (hcl : MarkedClocks α P N B) (hS : S.Physical w) (valid : F.Valid S w B₀)
    (hP : Price F.Φ F.C q β) (hv : 0 ≤ v) (hC : 1 ≤ C) (hu : 1 ≤ u) (hk1 : (1:ℝ) ≤ k)
    (hε0 : 0 < ε) (hε4 : ε < 1/4) (hεk : ε*k = 1/1000)
    (hq : 0 < q) (hqF : q < F.q/2) (hβ : 0 < β) (hA₀ : 1 ≤ A₀) (hβA : 6 < 4*β*A₀)
    (hspeed : q + 5/(β*A₀) < F.q) (hρ : 0 < ρ) (hMc : Mc = 1 + q + (v+ρ)/(3*β))
    (hs8 : 8 ≤ s) (hh0 : 0 < h) (hδ : 0 < δ) (he : 0 ≤ e)
    (n1 : C*logs S u Mc s^k' ≤ δ)
    (n2 : C*S.errB (2*A₀*k*h+1)*logs S u Mc s^k' + (F.C+v) ≤ e)
    (n3 : C*S.errB s*logs S u Mc s^k' ≤ ρ*s) (n4 : 2*A₀*k*h+2 ≤ s)
    (m1 : (2*F.C+β+v)*20 ≤ h) (m2 : e ≤ h/100) (m4 : 1 ≤ (F.q-q)*δ)
    (m5 : (β*q+v)*δ ≤ h/4) (m6 : δ ≤ h/4) (m7 : 6*k*h/β ≤ s/4)
    (hAn : A.Nonempty) (hAJ : A ⊆ J) (hJw : J ⊆ siteWindow z (s/4))
    (cost : (P.prod P).real {ω | ¬ Interior.CostComparison S v F ε C k' a s (⌊z⌋:ℤ) u
      (Prod.map (Cell.stored N B) (Cell.stored N B) ω)} ≤ ε₀) :
    (P.prod P).real {ω | ¬ Joined v a s (v*(2*A₀*k*h)+(4*k+1)*h) A B'
        (Prod.map (Cell.stored N B) (Cell.stored N B) ω)} ≤
      (P.prod P).real {ω | ¬ JoinedIn v a s h A B' J
        (Prod.map (Cell.stored N B) (Cell.stored N B) ω)}^k + ε₀ := by
  have hs0 : 0 < s := by linarith
  have hFC : 0 ≤ F.C := zero_le_one.trans valid.C_ge
  have hkh : h ≤ k*h := le_mul_of_one_le_left hh0.le hk1
  have hkh0 : 0 < k*h := hh0.trans_le hkh
  have hA0kh : k*h ≤ A₀*(k*h) := le_mul_of_one_le_left hkh0.le hA₀
  have eL : 2*A₀*k*h = 2*(A₀*(k*h)) := by ring
  have hδL : δ ≤ 2*A₀*k*h := by rw [eL]; linarith
  have hz : |z - (⌊z⌋:ℤ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.2 (Int.floor_le z))]; linarith [Int.lt_floor_add_one z]
  have win : ∀ i : ℤ, |(i:ℝ)-z| ≤ s/4 → |(i:ℝ)-(⌊z⌋:ℤ)| ≤ s/4+1 := fun i hi => by
    have := abs_sub_le (i:ℝ) z (⌊z⌋:ℤ)
    linarith
  let V : Finset ℤ := (window_finite (⌊z⌋:ℤ) (Mc*s)).toFinset
  have hV : (V : Set ℤ) = siteWindow (⌊z⌋:ℤ) (Mc*s) := Set.Finite.coe_toFinset _
  have hr0 : 0 ≤ (v+ρ)/(3*β) := by positivity
  have hMc0 : 0 ≤ Mc := by rw [hMc]; positivity
  have hsM : s ≤ Mc*s := le_mul_of_one_le_left hs0.le (by linarith)
  have hJV : J ⊆ (V : Set ℤ) := fun i hi => by
    rw [hV]; exact (win i (hJw hi)).trans (by linarith)
  have hAf : A.Finite := (window_finite z (s/4)).subset (hAJ.trans hJw)
  have hms := Cell.stored_meas hcl
  have hH : (4*k+1)*h ≤ 5*(k*h) := by linarith
  have hreg : ∀ᵐ ω ∂P.prod P,
      RegularAxis (Prod.map (Cell.stored N B) (Cell.stored N B) ω) ∧
      Quiet a (a+s) (Prod.map (Cell.stored N B) (Cell.stored N B) ω) ∧
      ∀ n, Interior.GridExact a (a+s) n V (Prod.map (Cell.stored N B) (Cell.stored N B) ω) := by
    have hex := Interior.grid_exact hcl (by linarith : a < a+s)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Selected.good_half_ae hcl),
      Measure.quasiMeasurePreserving_snd.ae (Selected.good_half_ae hcl), hex,
      rational_quiet hcl] with ω hx hy he hr
    obtain ⟨n, b, hn, e1⟩ := hx
    obtain ⟨m, c, hm, e2⟩ := hy
    exact ⟨⟨n, m, b, c, hn, hm, Prod.ext e1 e2⟩, ⟨fun n => (he n).1, hr⟩, fun n => (he n).2 V⟩
  have hlaw : ∀ n, ((P.prod P).map (Prod.map (Cell.stored N B) (Cell.stored N B))).map
      (Interior.grid a (a+s) n V) = Measure.pi fun i =>
        ((P.prod P).map (Prod.map (Cell.stored N B) (Cell.stored N B))).map
          fun X => Interior.grid a (a+s) n V X i := fun n => by
    have := Interior.grid_law hcl (by linarith : a < a+s) n V
    dsimp only at this
    rwa [Measure.map_prod_map P P hms hms] at this
  have hloc : ∀ ω ∈ {ω | Interior.CostComparison S v F ε C k' a s (⌊z⌋:ℤ) u
        (Prod.map (Cell.stored N B) (Cell.stored N B) ω)},
      RegularAxis (Prod.map (Cell.stored N B) (Cell.stored N B) ω) →
      Local (Prod.map (Cell.stored N B) (Cell.stored N B) ω) F.Φ v a s (2*A₀*k*h) δ ε e F.q
        (siteWindow (⌊z⌋:ℤ) s) (V : Set ℤ) := by
    intro ω hω hX
    rw [hV]
    refine local_of_cost (Λ := logs S u Mc s) (w := w) hX valid hS hω hP hv hβ hε0.le hε4.le
      (by linarith) hu hδ hδL n4 le_rfl (mul_nonneg hMc0 hs0.le) hsM le_rfl
      ?_ ?_ n1 (by linarith)
    · have : 0 ≤ (v+ρ)/(3*β)*s := mul_nonneg hr0 hs0.le
      rw [hMc]; linarith
    · have e : 3*β*(Mc*s-s) = 3*β*q*s + (v+ρ)*s := by rw [hMc]; field_simp; ring
      have : 0 ≤ 3*β*q*s := by positivity
      rw [e]; linarith
  have hI : ∀ x, toll β A x ≤ (4*k+1)*h+h/2 → x ∈ siteWindow (⌊z⌋:ℤ) s := by
    intro x hx
    obtain ⟨x', hx', hd'⟩ := toll_near (β := β) hAn hAf x
    have h1 : |(x':ℝ)-x| ≤ 6*k*h/β := by
      rw [le_div_iff₀ hβ]; linarith
    have h2 := win x' (hJw (hAJ hx'))
    change |(x:ℝ)-(⌊z⌋:ℤ)| ≤ s
    have h3 := abs_sub_le (x:ℝ) x' (⌊z⌋:ℤ)
    rw [abs_sub_comm (x:ℝ) x'] at h3
    linarith
  have hlong : (4*k+1)*h + e < 3*β*(2*A₀*k*h) := by
    have h1 : 6*(k*h) < 4*β*A₀*(k*h) := mul_lt_mul_of_pos_right hβA hkh0
    have h2 : 3*β*(2*A₀*k*h) = 3/2*(4*β*A₀*(k*h)) := by ring
    linarith
  have hcone' : q*(2*A₀*k*h) + (4*k+1)*h/β ≤ F.q*(2*A₀*k*h) := by
    have h1 : (4*k+1)*h/β ≤ 5*(k*h)/β := div_le_div_of_nonneg_right hH hβ.le
    have h3 : 5/(β*A₀) ≤ F.q - q := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ A₀*(k*h))
    have h5 : 5/(β*A₀)*(A₀*(k*h)) = 5*(k*h)/β := by field_simp
    have h6 : 0 ≤ 5*(k*h)/β := by positivity
    rw [h5] at h4
    rw [eL]; linarith
  have g₁ : 2*ε*(2*((4*k+1)*h+e)) + 2*F.C + 4*e ≤ h/2 := by
    have h1 : ε*(k*h) = h/1000 := by rw [← mul_assoc, hεk]; ring
    have h2 : ε*e ≤ e := mul_le_of_le_one_left he (by linarith)
    have h3 : ε*((4*k+1)*h) ≤ ε*(5*(k*h)) := mul_le_mul_of_nonneg_left hH hε0.le
    have h4 : 2*ε*(2*((4*k+1)*h+e)) = 4*(ε*((4*k+1)*h)) + 4*(ε*e) := by ring
    rw [h4]; linarith
  exact power_limit (hms.prodMap hms) hs0 hreg hlaw cost hloc hP hv hFC hq.le hβ he hε0.le hε4.le
    hδ hδL (by linarith) (toll_lip hβ.le) (toll_nonneg hβ.le) (fun x hx => toll_zero hx) hI
    (fun x _ => toll_near hAn hAf x) hJV hAJ hlong (by linarith) hcone' (by linarith) g₁
    (by linarith) hh0.le (by linarith) (by linarith) (by linarith)

end scale

universe u

/-- H10. -/
theorem repeatSupply : RepeatSupply.{u} := by
  intro α hα Ω _ P _ N B hcl
  dsimp only
  intro S hS hcosts k hk
  have hα' : (0:ℝ) < α := by exact_mod_cast hα
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hv : 0 ≤ Cell.velocity P N (Cell.marks ∘ B) 0 := by
    simpa using Cell.velocity_abs hcl hα' 0
  generalize Cell.velocity P N (Cell.marks ∘ B) = w at *
  -- the constants that depend on k only
  obtain ⟨ε, hε0, hεk⟩ : ∃ ε : ℝ, 0 < ε ∧ ε*k = 1/1000 :=
    ⟨1/(1000*k), by positivity, by field_simp⟩
  have hε4 : ε < 1/4 := by nlinarith
  obtain ⟨B₀, -, hc⟩ := hcosts
  obtain ⟨F, C, k', valid, hC, -, cost⟩ := hc ε ⟨hε0, hε4⟩
  obtain ⟨q, β, A₀, hq, hqF, hβ, hA₀, hβA, hspeed, out⟩ := choice valid hS
  have hP := price_of valid out
  have hA0 : 0 < A₀ := zero_lt_one.trans_le hA₀
  have hFC : 0 ≤ F.C := zero_le_one.trans valid.C_ge
  refine ⟨max 1 ((2*w 0*A₀+5)*k), le_max_left _ _, fun η D D' ε₀ hη hD hDD hε₀ => ?_⟩
  have hDp : 0 < D' := hD.trans_le hDD
  obtain ⟨u, hu, hCε⟩ : ∃ u : ℝ, 1 ≤ u ∧ C*Real.exp (-u) ≤ ε₀ := by
    refine ⟨max 1 (Real.log (C/ε₀)), le_max_left _ _, ?_⟩
    have h1 : C/ε₀ ≤ Real.exp (max 1 (Real.log (C/ε₀))) := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; exact le_max_right _ _
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm]
    exact (div_le_iff₀ hε₀).1 h1
  obtain ⟨d₀, hd, hd1, hd2⟩ : ∃ d₀ : ℝ, 0 < d₀ ∧ (β*q+w 0)*d₀ ≤ η/4 ∧ d₀ ≤ η/4 := by
    have h0 : 0 ≤ β*q+w 0 := by positivity
    refine ⟨η/(4*(β*q+w 0+1)), by positivity, ?_, ?_⟩
    · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
    · rw [div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg hη.le h0]
  obtain ⟨ρ, hρ0, r1, r2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ η/100 ∧ ρ ≤ d₀ :=
    ⟨min (η/100) d₀, lt_min (by positivity) hd, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨Mc, hMc⟩ : ∃ Mc : ℝ, Mc = 1 + q + (w 0+ρ)/(3*β) := ⟨_, rfl⟩
  have hMc0 : 0 ≤ Mc := by rw [hMc]; positivity
  have hB := height_atTop hS
  have hFq : 0 < F.q - q := by linarith
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 ((eventually_ge_atTop (8:ℝ)).and
    ((small hS (u := u) (M := Mc) (C := C) (G := F.C+w 0) (l := 2*A₀*k*η) (ρ := ρ)
        hu hMc0 (by linarith) (by positivity) hρ0 k').and
    ((small hS (u := u) (M := Mc) (C := C) (G := F.C+w 0) (l := 24*k*η/β) (ρ := ρ)
        hu hMc0 (by linarith) (by positivity) hρ0 k').and
    (((width_small hS).eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(4*D')))).and
    ((hB.eventually_ge_atTop ((2*F.C+β+w 0)*20/η)).and
      (hB.eventually_ge_atTop (1/((F.q-q)*d₀))))))))
  refine ⟨max S.t₀ s₁, le_max_left _ _, fun s hs a z A B' J hAn hBn _ _ _ hAJ _ hJw => ?_⟩
  obtain ⟨hs8, ⟨n1, n2, n3, n4⟩, ⟨-, -, -, n5⟩, n6, n7, n8⟩ := hs₁ s ((le_max_right _ _).trans hs)
  have ht : S.t₀ ≤ s := (le_max_left _ _).trans hs
  have hs0 : 0 < s := by linarith
  have hBs : 0 < S.B s := hS.pos s hs0
  have hh0 : 0 < η*S.B s := mul_pos hη hBs
  have hL : 2*A₀*k*η*S.B s = 2*A₀*k*(η*S.B s) := by ring
  rw [hL] at n2 n4
  have m1 : (2*F.C+β+w 0)*20 ≤ η*S.B s := by
    rw [div_le_iff₀ hη] at n7; linarith
  have m4 : 1 ≤ (F.q-q)*(d₀*S.B s) := by
    rw [div_le_iff₀ (mul_pos hFq hd)] at n8; linarith
  have m7 : 6*k*(η*S.B s)/β ≤ s/4 := by
    have e : 24*k*η/β*S.B s = 4*(6*k*(η*S.B s)/β) := by ring
    rw [e] at n5; linarith
  have m8 : D'*S.W s ≤ s/4 := by
    rw [div_lt_div_iff₀ hs0 (by positivity)] at n6; linarith
  have key := at_scale (B' := B') hcl hS valid hP hv hC hu hk1 hε0 hε4 hεk hq hqF hβ hA₀ hβA hspeed
    hρ0 hMc hs8 hh0 (mul_pos hd hBs) (mul_pos hρ0 hBs).le
    (n1.trans (mul_le_mul_of_nonneg_right r2 hBs.le)) n2 n3 n4 m1
    (by linarith [mul_le_mul_of_nonneg_right r1 hBs.le]) m4
    (by linarith [mul_le_mul_of_nonneg_right hd1 hBs.le])
    (by linarith [mul_le_mul_of_nonneg_right hd2 hBs.le]) m7 hAn hAJ
    (fun i hi => (hJw hi).trans m8) ((cost s ht a ⌊z⌋ u hu).trans hCε)
  refine le_trans (real_mono (ae_of_all _ fun ω hω hj => hω ?_)) key
  obtain ⟨p, h1, h2, h3, h4⟩ := hj
  refine ⟨p, h1, h2, h3, peak_mono h4 ?_⟩
  have h5 := mul_le_mul_of_nonneg_right (le_max_right 1 ((2*w 0*A₀+5)*k)) hh0.le
  have h6 : η*S.B s ≤ k*(η*S.B s) := le_mul_of_one_le_left hh0.le hk1
  refine le_trans (le_of_eq_of_le ?_ (add_le_add_right h6
    (w 0*(2*A₀*k*(η*S.B s))+4*k*(η*S.B s)))) (le_of_eq_of_le ?_ h5) <;> ring

end TetrominoDeposition.Shells.Repeat
