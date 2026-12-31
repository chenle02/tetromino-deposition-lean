/-
Le Chen. III.1, Chapter 20. Adapted from Ring/Join/Based.lean for the square word length.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III1.Chain

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Slab.III1
open Graphical Cell
open Ring.Join hiding chain_route linkOK top_chain_at bot_chain_at central_link_at

/-- J2 step 7 (e), the chain on the side of the second end (r, x), deterministic. If every
level-j link family (j < J) is good, there is a route from the level-J grid point down to
the level-0 grid point, of cost ≤ the sum of the link costs. -/
lemma top_chain_at {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R)
    {o v D t z ρ ts D' K k u C₂ : ℝ} {J : ℕ} {n : Counts} {bm : Marks}
    (hts : 0 < ts) (hC₂ : 16 * ts ≤ C₂) (hC₂t : 2 * t₀ ≤ C₂) (hu : 1 ≤ u) (ht : 0 < t)
    (hfit : ∀ j ≤ J, C₂ * (u + j) ≤ levelLen t j) (hD' : 8 / 3 + 2 / B t₀ ^ 2 ≤ D')
    (hgood : ∀ j < J, ∀ τ ∈ topLinksAt o D t z ρ ts D' B u j, linkOK n bm v K k (12 * (u + j)) B τ)
    {r : ℝ} {x : ℤ} (ho : 0 ≤ o) (hr1 : o + t / 2 ≤ r) (hr2 : r ≤ o + D * t)
    (hx : |(x : ℝ) - z| ≤ ρ) :
    ∃ cs q, Route n bm (gridDown (levelLen t 0) r).toNNReal (gridSite (mesh B t J) x)
        (Ioc (gridDown (levelLen t 0) r).toNNReal (gridDown (levelLen t J) r).toNNReal) cs
        (gridSite (mesh B t 0) x) q ∧
      v * (((gridDown (levelLen t J) r).toNNReal : ℝ) - (gridDown (levelLen t 0) r).toNNReal)
        - (cs.length : ℝ) ≤ ∑ i ∈ Finset.range J, K * B (((gridDown (levelLen t (i + 1)) r).toNNReal : ℝ) -
          (gridDown (levelLen t i) r).toNNReal) * (12 * (u + i)) ^ k := by
  have ht₀ : 1 ≤ t₀ := hR.1
  have hB := hR.2.2.2.2.2.1
  have hmono := hR.2.2.2.2.2.2.1
  set τ : ℕ → Time := fun i => (gridDown (levelLen t i) r).toNNReal with hτ
  set zz : ℕ → ℤ := fun i => gridSite (mesh B t i) x with hzz
  have hlen : ∀ i, levelLen t i ≤ t / 32 := fun i => by
    unfold levelLen; exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have hpos : ∀ i, 0 < levelLen t i := levelLen_pos ht
  have hτc : ∀ i, (τ i : ℝ) = gridDown (levelLen t i) r := fun i => by
    have := (gridDown_bounds (b := r) (hpos i)).1
    have := hlen i
    exact Real.coe_toNNReal _ (by linarith)
  have hchain := chain_route (n := n) (b := bm) (v := v) τ zz
    (fun i => K * B ((τ (i + 1) : ℝ) - τ i) * (12 * (u + i)) ^ k) J
    (fun i _ => Real.toNNReal_le_toNNReal (down_times_mono ht i)) ?_
  · exact hchain.2
  intro i hi
  have hi1 : i + 1 ≤ J := hi
  set h := levelLen t i with hh_def
  have hh8 : levelLen t (i + 1) = h / 8 := levelLen_succ t i
  have hgap := down_gap (b := r) (hpos i)
  rw [← hh8] at hgap
  have hdur : (τ (i + 1) : ℝ) - τ i = gridDown (levelLen t (i + 1)) r - gridDown h r := by
    rw [hτc, hτc]
  have hfi := hfit i hi.le
  have hfi1 := hfit (i + 1) hi1
  have hJi : (1 : ℝ) ≤ u + i := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hh_t₀ : 2 * t₀ ≤ h := by
    have : C₂ ≤ C₂ * (u + i) := le_mul_of_one_le_right (by linarith) hJi
    linarith
  have hh1_t₀ : t₀ ≤ levelLen t (i + 1) := by
    have : C₂ ≤ C₂ * (u + (i + 1 : ℕ)) :=
      le_mul_of_one_le_right (by linarith) (by push_cast; linarith)
    linarith
  -- the tuple of the link is in the family
  obtain ⟨hm0, hmb⟩ := mesh_bounds B t i
  obtain ⟨hm0', hmb'⟩ := mesh_bounds B t (i + 1)
  have hMi : (0 : ℤ) < mesh B t i := by omega
  have hMi' : (0 : ℤ) < mesh B t (i + 1) := by omega
  obtain ⟨hidx, heq⟩ := down_index_at (o := o) (D := D) (t := t) (hpos i) (by linarith [hlen i]) hr2
  obtain ⟨hidx', heq'⟩ := down_index_at (o := o) (D := D) (t := t) (hpos (i + 1))
    (by linarith [hlen (i + 1)]) hr2
  have hs := site_index hMi hx
  have hs' := site_index hMi' hx
  have hcond : linkCond ts D' B (12 * (u + i)) (τ i, τ (i + 1), zz (i + 1), zz i) := by
    refine ⟨Real.toNNReal_le_toNNReal (down_times_mono ht i), ?_, ?_⟩
    · show 12 * (u + i) * ts ≤ (τ (i + 1) : ℝ) - τ i
      rw [hdur]
      have : 16 * ts * (u + i) ≤ h := by nlinarith
      nlinarith [hgap.1]
    · show |((zz i : ℤ) : ℝ) - zz (i + 1)| ≤ D' * B ((τ (i + 1) : ℝ) - τ i) ^ 2
      rw [hdur]
      have hclose := gridSite_close (x := x) hMi hMi'
      have hW1 : B (levelLen t (i + 1)) ^ 2 ≤ B h ^ 2 :=
        pow_le_pow_left₀ (hB _ hh1_t₀).le
          (hmono (mem_Ici.mpr hh1_t₀) (mem_Ici.mpr (by linarith)) (by rw [hh8]; linarith [hpos i]))
          2
      have he : |((zz i : ℤ) : ℝ) - zz (i + 1)| ≤ 2 * B h ^ 2 + 2 := by
        simp only [hzz]; linarith
      have hd : 3 / 4 * h ≤ gridDown (levelLen t (i + 1)) r - gridDown h r := by linarith [hgap.1]
      have hdl := link_dist hR (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) (by linarith) hd
        (by linarith) (by norm_num) he
      have : (2 : ℝ) / (3 / 4) = 8 / 3 := by norm_num
      rw [this] at hdl
      exact hdl.trans (mul_le_mul_of_nonneg_right hD' (sq_nonneg _))
  have hmem : (τ i, τ (i + 1), zz (i + 1), zz i) ∈ topLinksAt o D t z ρ ts D' B u i := by
    simp only [topLinksAt, Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨((⌈r / h⌉ - 2, ⌈r / levelLen t (i + 1)⌉ - 2), (x / mesh B t i, x / mesh B t (i + 1))),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hidx, hidx'⟩,
        Finset.mem_product.mpr ⟨hs, hs'⟩⟩, ?_⟩, hcond⟩
    simp only [hτ, hzz, gridSite, heq, heq', mul_comm, hh_def]
  exact hgood i hi _ hmem

/-- J2 step 7 (e), the chain on the side of the first end (s, y), deterministic. If every
level-j link family on this side is good (j < J), there is a route from the level-0 grid
point down to the level-J grid point, of cost ≤ the sum of the link costs; the link with
index i is at level J − (i + 1). -/
lemma bot_chain_at {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R)
    {o v D t z ρ ts D' K k u C₂ : ℝ} {J : ℕ} {n : Counts} {bm : Marks}
    (hts : 0 < ts) (hC₂ : 16 * ts ≤ C₂) (hC₂t : 2 * t₀ ≤ C₂) (hu : 1 ≤ u) (ht : 0 < t)
    (hfit : ∀ j ≤ J, C₂ * (u + j) ≤ levelLen t j) (hD' : 8 / 3 + 2 / B t₀ ^ 2 ≤ D')
    (hgood : ∀ j < J, ∀ τ ∈ botLinksAt o D t z ρ ts D' B u j, linkOK n bm v K k (12 * (u + j)) B τ)
    {s : Time} {y : ℤ} (hos : o ≤ s) (hs : (s : ℝ) ≤ o + D * t) (hy : |(y : ℝ) - z| ≤ ρ) :
    ∃ cs q, Route n bm (gridUp (levelLen t J) s).toNNReal (gridSite (mesh B t 0) y)
        (Ioc (gridUp (levelLen t J) s).toNNReal (gridUp (levelLen t 0) s).toNNReal) cs
        (gridSite (mesh B t J) y) q ∧
      v * (((gridUp (levelLen t 0) s).toNNReal : ℝ) - (gridUp (levelLen t J) s).toNNReal)
        - (cs.length : ℝ) ≤ ∑ i ∈ Finset.range J, K * B (((gridUp (levelLen t (J - (i + 1))) s).toNNReal : ℝ) -
          (gridUp (levelLen t (J - i)) s).toNNReal) * (12 * (u + (J - (i + 1) : ℕ))) ^ k := by
  have ht₀ : 1 ≤ t₀ := hR.1
  have hB := hR.2.2.2.2.2.1
  have hmono := hR.2.2.2.2.2.2.1
  have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
  set τ : ℕ → Time := fun i => (gridUp (levelLen t (J - i)) s).toNNReal with hτ
  set zz : ℕ → ℤ := fun i => gridSite (mesh B t (J - i)) y with hzz
  have hpos : ∀ i, 0 < levelLen t i := levelLen_pos ht
  have hτc : ∀ i, (τ i : ℝ) = gridUp (levelLen t (J - i)) s := fun i => by
    have := (gridUp_bounds (hpos (J - i)) hs0).1
    exact Real.coe_toNNReal _ (by linarith [hpos (J - i)])
  have hchain := chain_route (n := n) (b := bm) (v := v) τ zz
    (fun i => K * B ((τ (i + 1) : ℝ) - τ i) * (12 * (u + (J - (i + 1) : ℕ))) ^ k) J
    (fun i hi => Real.toNNReal_le_toNNReal (up_times_mono ht hs0 hi)) ?_
  · simpa [hτ, hzz] using hchain.2
  intro i hi
  set j := J - (i + 1) with hj
  have hji : J - i = j + 1 := by omega
  have hjJ : j < J := by omega
  set h := levelLen t j with hh_def
  have hh8 : levelLen t (j + 1) = h / 8 := levelLen_succ t j
  have hgap := up_gap (hpos j) hs0
  rw [← hh8] at hgap
  have hdur : (τ (i + 1) : ℝ) - τ i = gridUp h s - gridUp (levelLen t (j + 1)) s := by
    rw [hτc, hτc, hji]
  have hfi := hfit j hjJ.le
  have hfi1 := hfit (j + 1) hjJ
  have hJi : (1 : ℝ) ≤ u + j := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hh_t₀ : 2 * t₀ ≤ h := by
    have : C₂ ≤ C₂ * (u + j) := le_mul_of_one_le_right (by linarith) hJi
    linarith
  have hh1_t₀ : t₀ ≤ levelLen t (j + 1) := by
    have : C₂ ≤ C₂ * (u + (j + 1 : ℕ)) :=
      le_mul_of_one_le_right (by linarith) (by push_cast; linarith)
    linarith
  obtain ⟨hm0, hmb⟩ := mesh_bounds B t j
  obtain ⟨hm0', hmb'⟩ := mesh_bounds B t (j + 1)
  have hMi : (0 : ℤ) < mesh B t j := by omega
  have hMi' : (0 : ℤ) < mesh B t (j + 1) := by omega
  obtain ⟨hidx, heq⟩ := up_index_at (o := o) (D := D) (t := t) (hpos j) hs0 hos hs
  obtain ⟨hidx', heq'⟩ := up_index_at (o := o) (D := D) (t := t) (hpos (j + 1)) hs0 hos hs
  have hsi := site_index hMi hy
  have hsi' := site_index hMi' hy
  have hcond : linkCond ts D' B (12 * (u + j)) (τ i, τ (i + 1), zz (i + 1), zz i) := by
    refine ⟨Real.toNNReal_le_toNNReal (up_times_mono ht hs0 hi), ?_, ?_⟩
    · show 12 * (u + j) * ts ≤ (τ (i + 1) : ℝ) - τ i
      rw [hdur]
      have : 16 * ts * (u + j) ≤ h := by nlinarith
      nlinarith [hgap.1]
    · show |((zz i : ℤ) : ℝ) - zz (i + 1)| ≤ D' * B ((τ (i + 1) : ℝ) - τ i) ^ 2
      rw [hdur]
      have hclose := gridSite_close (x := y) hMi' hMi
      have hW1 : B (levelLen t (j + 1)) ^ 2 ≤ B h ^ 2 :=
        pow_le_pow_left₀ (hB _ hh1_t₀).le
          (hmono (mem_Ici.mpr hh1_t₀) (mem_Ici.mpr (by linarith)) (by rw [hh8]; linarith [hpos j]))
          2
      have he : |((zz i : ℤ) : ℝ) - zz (i + 1)| ≤ 2 * B h ^ 2 + 2 := by
        have e1 : zz i = gridSite (mesh B t (j + 1)) y := by simp only [hzz, hji]
        have e2 : zz (i + 1) = gridSite (mesh B t j) y := by simp only [hzz, hj]
        rw [e1, e2]; linarith
      have hd : 3 / 4 * h ≤ gridUp h s - gridUp (levelLen t (j + 1)) s := by linarith [hgap.1]
      have hdl := link_dist hR (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) (by linarith) hd
        (by linarith) (by norm_num) he
      have : (2 : ℝ) / (3 / 4) = 8 / 3 := by norm_num
      rw [this] at hdl
      exact hdl.trans (mul_le_mul_of_nonneg_right hD' (sq_nonneg _))
  have hmem : (τ i, τ (i + 1), zz (i + 1), zz i) ∈ botLinksAt o D t z ρ ts D' B u j := by
    simp only [botLinksAt, Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨((((⌊(s : ℝ) / h⌋₊ + 2 : ℕ) : ℤ), ((⌊(s : ℝ) / levelLen t (j + 1)⌋₊ + 2 : ℕ) : ℤ)),
      (y / mesh B t j, y / mesh B t (j + 1))),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hidx, hidx'⟩,
        Finset.mem_product.mpr ⟨hsi, hsi'⟩⟩, ?_⟩, hcond⟩
    rw [show τ i = (gridUp (levelLen t (j + 1)) s).toNNReal by simp only [hτ, hji],
      show τ (i + 1) = (gridUp h s).toNNReal by simp only [hτ, hh_def, hj],
      show zz (i + 1) = gridSite (mesh B t j) y by simp only [hzz, hj],
      show zz i = gridSite (mesh B t (j + 1)) y by simp only [hzz, hji], heq, heq']
    simp only [gridSite, mul_comm, hh_def]
  exact hgood j hjJ _ hmem

/-- J2 step 7 (e), the central link, deterministic: if the central family is good, the
level-0 grid point above the first end is joined to the level-0 grid point below the second
end, at cost ≤ K B(d) u^k for the duration d. -/
lemma central_link_at {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R)
    {o v D t z ts D' K k u C₂ : ℝ} {n : Counts} {bm : Marks}
    (hD : 1 ≤ D) (hts : 0 < ts) (hC₂ : 16 * ts ≤ C₂) (hC₂t : 2 * t₀ ≤ C₂) (hu : 1 ≤ u)
    (ht : 0 < t) (h0fit : C₂ * u ≤ levelLen t 0) (hD' : (2 * D + 1) * (8 / 3) + 2 / B t₀ ^ 2 ≤ D')
    (hgood : ∀ τ ∈ centralLinksAt o D t z (D * B t ^ 2) ts D' B u, linkOK n bm v K k u B τ)
    {s r : Time} {x y : ℤ} (hos : o ≤ s) (hr : (r : ℝ) ≤ o + D * t) (h1 : t / 2 ≤ (r : ℝ) - s)
    (h2 : (r : ℝ) - s ≤ 2 * t) (hx : |(x : ℝ) - z| ≤ D * B t ^ 2)
    (hy : |(y : ℝ) - z| ≤ D * B t ^ 2) :
    ∃ cs q, Route n bm (gridUp (levelLen t 0) s).toNNReal (gridSite (mesh B t 0) x)
        (Ioc (gridUp (levelLen t 0) s).toNNReal (gridDown (levelLen t 0) r).toNNReal) cs
        (gridSite (mesh B t 0) y) q ∧
      v * (((gridDown (levelLen t 0) r).toNNReal : ℝ) - (gridUp (levelLen t 0) s).toNNReal) - (cs.length : ℝ) ≤
        K * B (((gridDown (levelLen t 0) r).toNNReal : ℝ) - (gridUp (levelLen t 0) s).toNNReal) *
          u ^ k := by
  have ht₀ : 1 ≤ t₀ := hR.1
  have hB := hR.2.2.2.2.2.1
  have hmono := hR.2.2.2.2.2.2.1
  have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
  set h := levelLen t 0 with hh_def
  have hh : 0 < h := levelLen_pos ht 0
  have h32 : h = t / 32 := by simp [hh_def, levelLen]
  have hgap := central_gap ht hs0 h1 h2
  rw [← hh_def] at hgap
  have hup := gridUp_bounds hh hs0
  have hdn := gridDown_bounds (b := (r : ℝ)) hh
  have hτ1 : ((gridUp h s).toNNReal : ℝ) = gridUp h s := Real.coe_toNNReal _ (by linarith)
  have hτ2 : ((gridDown h r).toNNReal : ℝ) = gridDown h r := Real.coe_toNNReal _ (by linarith)
  have hdur : ((gridDown h r).toNNReal : ℝ) - (gridUp h s).toNNReal = gridDown h r - gridUp h s := by
    rw [hτ1, hτ2]
  have hCu : C₂ ≤ C₂ * u := le_mul_of_one_le_right (by linarith) hu
  have htt₀ : t₀ ≤ t := by linarith
  obtain ⟨hm0, -⟩ := mesh_bounds B t 0
  have hM : (0 : ℤ) < mesh B t 0 := by omega
  obtain ⟨hidx, heq⟩ := up_index_at (o := o) (D := D) (t := t) hh hs0 hos (by linarith)
  obtain ⟨hidx', heq'⟩ := down_index_at (o := o) (D := D) (t := t) hh (by linarith) hr
  have hsx := site_index hM hx
  have hsy := site_index hM hy
  have hcond : linkCond ts D' B u ((gridUp h s).toNNReal, (gridDown h r).toNNReal,
      gridSite (mesh B t 0) x, gridSite (mesh B t 0) y) := by
    refine ⟨Real.toNNReal_le_toNNReal (by linarith), ?_, ?_⟩
    · show u * ts ≤ ((gridDown h r).toNNReal : ℝ) - (gridUp h s).toNNReal
      rw [hdur]
      have : 16 * ts * u ≤ h := by nlinarith
      nlinarith
    · show |((gridSite (mesh B t 0) y : ℤ) : ℝ) - gridSite (mesh B t 0) x| ≤
        D' * B (((gridDown h r).toNNReal : ℝ) - (gridUp h s).toNNReal) ^ 2
      rw [hdur]
      have hWh : B h ^ 2 ≤ B t ^ 2 :=
        pow_le_pow_left₀ (hB h (by linarith)).le
          (hmono (mem_Ici.mpr (by linarith)) (mem_Ici.mpr htt₀) (by linarith)) 2
      have hmb := (mesh_bounds B t 0).2
      have hg := gridSite_gap hM x y
      have hyx : |(y : ℝ) - x| ≤ 2 * (D * B t ^ 2) := by
        have := abs_sub_le (y : ℝ) z x
        rw [abs_sub_comm (z : ℝ) x] at this; linarith
      have he : |((gridSite (mesh B t 0) y : ℤ) : ℝ) - gridSite (mesh B t 0) x| ≤
          (2 * D + 1) * B t ^ 2 + 2 := by nlinarith
      have hdl := link_dist hR (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num) htt₀
        (show 3 / 8 * t ≤ gridDown h r - gridUp h s by linarith) (by linarith)
        (by positivity) he
      have : (2 * D + 1) / (3 / 8) = (2 * D + 1) * (8 / 3) := by ring
      rw [this] at hdl
      exact hdl.trans (mul_le_mul_of_nonneg_right hD' (sq_nonneg _))
  have hmem : ((gridUp h s).toNNReal, (gridDown h r).toNNReal, gridSite (mesh B t 0) x,
      gridSite (mesh B t 0) y) ∈ centralLinksAt o D t z (D * B t ^ 2) ts D' B u := by
    simp only [centralLinksAt, Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨((((⌊(s : ℝ) / h⌋₊ + 2 : ℕ) : ℤ), ⌈(r : ℝ) / h⌉ - 2),
      (y / mesh B t 0, x / mesh B t 0)),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hidx, hidx'⟩,
        Finset.mem_product.mpr ⟨hsy, hsx⟩⟩, ?_⟩, hcond⟩
    rw [heq, heq']
    simp only [gridSite, mul_comm, hh_def]
  exact hgood _ hmem

end TetrominoDeposition.Sh.Crossing.Slab.III1
