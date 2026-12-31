/-
Le Chen. Joins J5, the ends: L:tt-join from a base time o, in route form. Book, Chapter 16.

The long join (L:tt-long-join) needs the end pieces at [s, s + h] with s arbitrary, but the
grid of `Ring/Join/Union.lean` starts at time 0 (r ≤ D t). This file repeats the parts of that
grid that depend on the start, now with a base time o, as parallel lemmas; the declarations of
Union.lean are unchanged.

Each based lemma and the lemma of Union.lean it generalises:
- `timeBoxAt o D t h`: indices ⌊o/h⌋..⌈(o + D t + 2h)/h⌉ (`timeBox`: 0..⌈(D t + 2h)/h⌉).
- `up_index_at`, `down_index_at`: for ends in [o, o + D t] (`up_index`, `down_index`: [0, D t]);
  `up_index_at` has the extra hypothesis o ≤ a.
- `timeBoxAt_card`: ≤ D t/h + 5 (`timeBox_card`: + 4; the floor at ⌊o/h⌋ costs one more).
- `box_bound_at`: ≤ 37 D 8^j times (`box_bound`: 36); `level_card_at`, `central_card_at`:
  37² in place of 36²; `walks_card_at`: D t/h_J + 5; `walk_count_at`: (D + 5) in place of
  (D + 4).
- `topLinksAt`, `botLinksAt`, `centralLinksAt`, `topWalksAt`, `botWalksAt`: the families over
  `timeBoxAt o` (in place of `timeBox`).
- `top_chain_at`, `bot_chain_at`, `central_link_at`: with o ≤ s, r ≤ o + D t (and o + t/2 ≤ r
  for the top chain) in place of r ≤ D t.
- `RouteJoin` (new): the route form behind `Joined`, the input of `joined_inner`;
  `RouteJoin.joined`, `RouteJoin.mono`, `ends_route` (`ends_joined` in route form).
- `route_of_good`: `joined_of_good` from o, concluding `RouteJoin` (so regularity is not
  needed there; it is asked for separately in the event of `tt_route_at`).
- `tt_route_at`: `tt_join` from o, the event asking regular ∧ RouteJoin; same constants as
  `tt_join` except 36 → 37 and D + 4 → D + 5 in A_D, A_c, Cw.
-/
module

public import TetrominoDeposition.Ring.Join.Union

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Ring.Join

open Graphical Cell

/-- The time indices of a level of mesh h from the base time o: grid times i h with
⌊o/h⌋ ≤ i ≤ ⌈(o + D t + 2h)/h⌉. -/
def timeBoxAt (o D t h : ℝ) : Finset ℤ := Finset.Icc ⌊o / h⌋ ⌈(o + D * t + 2 * h) / h⌉

/-- The grid time above an end a ∈ [o, o + D t] is i h for an index i in the time box. -/
lemma up_index_at {o D t h a : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (hoa : o ≤ a) (haD : a ≤ o + D * t) :
    ((⌊a / h⌋₊ + 2 : ℕ) : ℤ) ∈ timeBoxAt o D t h ∧
      gridUp h a = (((⌊a / h⌋₊ + 2 : ℕ) : ℤ) : ℝ) * h := by
  refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · have h1 := Int.floor_le (o / h)
    have h2 : o / h ≤ a / h := div_le_div_of_nonneg_right hoa hh.le
    have h3 := Nat.lt_floor_add_one (a / h)
    have : ((⌊o / h⌋ : ℤ) : ℝ) < (((⌊a / h⌋₊ : ℕ) : ℤ) : ℝ) + 1 := by push_cast; linarith
    have : ⌊o / h⌋ < ((⌊a / h⌋₊ : ℕ) : ℤ) + 1 := by exact_mod_cast this
    push_cast; omega
  · have h1 := Nat.floor_le (div_nonneg ha hh.le)
    have h2 : a / h ≤ (o + D * t) / h := div_le_div_of_nonneg_right haD hh.le
    have h3 : (o + D * t) / h + 2 = (o + D * t + 2 * h) / h := by field_simp
    have h4 := Int.le_ceil ((o + D * t + 2 * h) / h)
    have : ((((⌊a / h⌋₊ + 2 : ℕ) : ℤ)) : ℝ) ≤ (⌈(o + D * t + 2 * h) / h⌉ : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · unfold gridUp; push_cast; ring

/-- The grid time below an end b ∈ [o + 2h, o + D t] is i h for an index i in the time box. -/
lemma down_index_at {o D t h b : ℝ} (hh : 0 < h) (hb : o + 2 * h ≤ b) (hbD : b ≤ o + D * t) :
    ⌈b / h⌉ - 2 ∈ timeBoxAt o D t h ∧ gridDown h b = ((⌈b / h⌉ - 2 : ℤ) : ℝ) * h := by
  refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · have h1 : o / h + 2 ≤ b / h := by
      rw [div_add' _ _ _ hh.ne', div_le_div_iff_of_pos_right hh]; linarith
    have h2 := Int.le_ceil (b / h)
    have h3 := Int.floor_le (o / h)
    have : ((⌊o / h⌋ : ℤ) : ℝ) ≤ ((⌈b / h⌉ - 2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have h2 : b / h ≤ (o + D * t + 2 * h) / h :=
      div_le_div_of_nonneg_right (by linarith) hh.le
    have := Int.ceil_mono h2
    omega
  · unfold gridDown; push_cast; ring

lemma timeBoxAt_card {o D t h : ℝ} (hh : 0 < h) (hDt : 0 ≤ D * t) :
    ((timeBoxAt o D t h).card : ℝ) ≤ D * t / h + 5 := by
  unfold timeBoxAt
  rw [Int.card_Icc]
  have hf := Int.floor_le (o / h)
  have hf2 := Int.lt_floor_add_one (o / h)
  have hc := Int.le_ceil ((o + D * t + 2 * h) / h)
  have hc2 := Int.ceil_lt_add_one ((o + D * t + 2 * h) / h)
  have h3 : (o + D * t + 2 * h) / h = o / h + D * t / h + 2 := by field_simp
  have hDth : 0 ≤ D * t / h := div_nonneg hDt hh.le
  have hnn : 0 ≤ ⌈(o + D * t + 2 * h) / h⌉ + 1 - ⌊o / h⌋ := by
    have : (⌊o / h⌋ : ℝ) ≤ ⌈(o + D * t + 2 * h) / h⌉ := by linarith
    have : ⌊o / h⌋ ≤ ⌈(o + D * t + 2 * h) / h⌉ := by exact_mod_cast this
    omega
  have e : (((⌈(o + D * t + 2 * h) / h⌉ + 1 - ⌊o / h⌋).toNat : ℕ) : ℝ) =
      ⌈(o + D * t + 2 * h) / h⌉ + 1 - ⌊o / h⌋ := by
    have : (((⌈(o + D * t + 2 * h) / h⌉ + 1 - ⌊o / h⌋).toNat : ℕ) : ℤ) =
        ⌈(o + D * t + 2 * h) / h⌉ + 1 - ⌊o / h⌋ := Int.toNat_of_nonneg hnn
    exact_mod_cast this
  rw [e]
  linarith

open Classical in
/-- The level-j links on the side of the second end: from a level-(j+1) grid point (time
i' h_{j+1}, site m' M_{j+1}) down to a level-j one (time i h_j, site m M_j), in range. -/
def topLinksAt (o D t z ρ ts D' : ℝ) (B : ℝ → ℝ) (u : ℝ) (j : ℕ) :
    Finset (Time × Time × ℤ × ℤ) :=
  (((timeBoxAt o D t (levelLen t j) ×ˢ timeBoxAt o D t (levelLen t (j + 1))) ×ˢ
      (siteBox z ρ (mesh B t j) ×ˢ siteBox z ρ (mesh B t (j + 1)))).image fun p =>
    (((p.1.1 : ℝ) * levelLen t j).toNNReal, ((p.1.2 : ℝ) * levelLen t (j + 1)).toNNReal,
      p.2.2 * mesh B t (j + 1), p.2.1 * mesh B t j)).filter
    (linkCond ts D' B (12 * (u + j)))

open Classical in
/-- The level-j links on the side of the first end: from a level-j grid point (time i h_j,
site m M_j) down to a level-(j+1) one (time i' h_{j+1}, site m' M_{j+1}), in range. -/
def botLinksAt (o D t z ρ ts D' : ℝ) (B : ℝ → ℝ) (u : ℝ) (j : ℕ) :
    Finset (Time × Time × ℤ × ℤ) :=
  (((timeBoxAt o D t (levelLen t j) ×ˢ timeBoxAt o D t (levelLen t (j + 1))) ×ˢ
      (siteBox z ρ (mesh B t j) ×ˢ siteBox z ρ (mesh B t (j + 1)))).image fun p =>
    (((p.1.2 : ℝ) * levelLen t (j + 1)).toNNReal, ((p.1.1 : ℝ) * levelLen t j).toNNReal,
      p.2.1 * mesh B t j, p.2.2 * mesh B t (j + 1))).filter
    (linkCond ts D' B (12 * (u + j)))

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
        - q ≤ ∑ i ∈ Finset.range J, K * B (((gridDown (levelLen t (i + 1)) r).toNNReal : ℝ) -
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
        - q ≤ ∑ i ∈ Finset.range J, K * B (((gridUp (levelLen t (J - (i + 1))) s).toNNReal : ℝ) -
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

/-- The boxes of level j: at most 37 D 8^j grid times and 68 D 8^j grid sites
(radius D W_t, mesh M_j ≥ W_{h_j}, W_t ≤ (t/h_j) W_{h_j}). -/
lemma box_bound_at {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {o D t z : ℝ}
    (hD : 1 ≤ D) (ht : 0 < t) (j : ℕ) (hj : t₀ ≤ levelLen t j) (hjt : levelLen t j ≤ t) :
    ((timeBoxAt o D t (levelLen t j)).card : ℝ) ≤ 37 * D * 8 ^ j ∧
      ((siteBox z (D * B t ^ 2) (mesh B t j)).card : ℝ) ≤ 68 * D * 8 ^ j := by
  have hB := hR.2.2.2.2.2.1
  have ht₀ : 1 ≤ t₀ := hR.1
  have hh := levelLen_pos ht j
  have h8 : (1 : ℝ) ≤ 8 ^ j := one_le_pow₀ (by norm_num)
  have e : D * t / levelLen t j = 32 * D * 8 ^ j := by unfold levelLen; field_simp
  have et : t / levelLen t j = 32 * 8 ^ j := by unfold levelLen; field_simp
  have hWh := hB _ hj
  have hWh2 : 0 < B (levelLen t j) ^ 2 := by positivity
  have hMW : B (levelLen t j) ^ 2 ≤ (mesh B t j : ℝ) := by
    unfold mesh siteMesh; push_cast; exact le_max_of_le_right (Int.le_ceil _)
  have hM : (0 : ℝ) < mesh B t j := hWh2.trans_le hMW
  constructor
  · have := timeBoxAt_card (o := o) (D := D) (t := t) hh (by positivity)
    rw [e] at this; nlinarith
  · have hρ : 0 ≤ D * B t ^ 2 := by positivity
    have h1 := siteBox_card (z := z) hM hρ
    have h2 : 2 * (D * B t ^ 2) / mesh B t j ≤ 2 * (D * B t ^ 2) / B (levelLen t j) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hWh2 hMW
    have h3 : B t ^ 2 / B (levelLen t j) ^ 2 ≤ t / levelLen t j := by
      rw [div_le_iff₀ hWh2]; exact width_ratio hR hj hjt
    rw [et] at h3
    have h4 : 2 * (D * B t ^ 2) / B (levelLen t j) ^ 2 = 2 * D * (B t ^ 2 / B (levelLen t j) ^ 2) := by
      ring
    have h5 : 2 * D * (B t ^ 2 / B (levelLen t j) ^ 2) ≤ 2 * D * (32 * 8 ^ j) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith

/-- The level-j link families have at most A_D 8^{4j} members, A_D = 37² 68² 64 D⁴. -/
lemma level_card_at {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {o D t z ts D' u : ℝ}
    (hD : 1 ≤ D) (ht : 0 < t) (j : ℕ) (hj : t₀ ≤ levelLen t (j + 1)) :
    ((topLinksAt o D t z (D * B t ^ 2) ts D' B u j).card : ℝ) ≤
        37 ^ 2 * 68 ^ 2 * 64 * D ^ 4 * (8 : ℝ) ^ (4 * j) ∧
      ((botLinksAt o D t z (D * B t ^ 2) ts D' B u j).card : ℝ) ≤
        37 ^ 2 * 68 ^ 2 * 64 * D ^ 4 * (8 : ℝ) ^ (4 * j) := by
  have hlen : ∀ i, levelLen t i ≤ t := fun i => by
    unfold levelLen
    exact (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans
      (div_le_self ht.le (by norm_num))
  have hj0 : t₀ ≤ levelLen t j := hj.trans (by rw [levelLen_succ]; linarith [levelLen_pos ht j])
  obtain ⟨a1, a2⟩ := box_bound_at hR (o := o) (z := z) hD ht j hj0 (hlen j)
  obtain ⟨b1, b2⟩ := box_bound_at hR (o := o) (z := z) hD ht (j + 1) hj (hlen (j + 1))
  set T := ((timeBoxAt o D t (levelLen t j) ×ˢ timeBoxAt o D t (levelLen t (j + 1))) ×ˢ
      (siteBox z (D * B t ^ 2) (mesh B t j) ×ˢ siteBox z (D * B t ^ 2) (mesh B t (j + 1))))
  have hT : (T.card : ℝ) ≤ 37 ^ 2 * 68 ^ 2 * 64 * D ^ 4 * (8 : ℝ) ^ (4 * j) := by
    simp only [T, Finset.card_product, Nat.cast_mul]
    have e : 37 ^ 2 * 68 ^ 2 * 64 * D ^ 4 * (8 : ℝ) ^ (4 * j) =
        (37 * D * 8 ^ j) * (37 * D * 8 ^ (j + 1)) * ((68 * D * 8 ^ j) * (68 * D * 8 ^ (j + 1))) := by
      ring
    rw [e]
    apply mul_le_mul (mul_le_mul a1 b1 (by positivity) (by positivity))
      (mul_le_mul a2 b2 (by positivity) (by positivity)) (by positivity) (by positivity)
  constructor
  · refine le_trans ?_ hT
    unfold topLinksAt
    classical
    exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_image_le
  · refine le_trans ?_ hT
    unfold botLinksAt
    classical
    exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_image_le

open Classical in
/-- The central links: from a level-0 grid point above the first end (time i h_0, site of
y) up to one below the second end (time i' h_0, site of x), in range at parameter u. -/
def centralLinksAt (o D t z ρ ts D' : ℝ) (B : ℝ → ℝ) (u : ℝ) : Finset (Time × Time × ℤ × ℤ) :=
  (((timeBoxAt o D t (levelLen t 0) ×ˢ timeBoxAt o D t (levelLen t 0)) ×ˢ
      (siteBox z ρ (mesh B t 0) ×ˢ siteBox z ρ (mesh B t 0))).image fun p =>
    (((p.1.1 : ℝ) * levelLen t 0).toNNReal, ((p.1.2 : ℝ) * levelLen t 0).toNNReal,
      p.2.2 * mesh B t 0, p.2.1 * mesh B t 0)).filter (linkCond ts D' B u)

lemma central_card_at {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {o D t z ts D' u : ℝ}
    (hD : 1 ≤ D) (ht : 0 < t) (h0 : t₀ ≤ levelLen t 0) :
    ((centralLinksAt o D t z (D * B t ^ 2) ts D' B u).card : ℝ) ≤ 37 ^ 2 * 68 ^ 2 * D ^ 4 := by
  have hlen : levelLen t 0 ≤ t := by simp only [levelLen]; norm_num; linarith
  obtain ⟨a1, a2⟩ := box_bound_at hR (o := o) (z := z) hD ht 0 h0 hlen
  simp only [pow_zero, mul_one] at a1 a2
  refine le_trans (b := (((timeBoxAt o D t (levelLen t 0) ×ˢ timeBoxAt o D t (levelLen t 0)) ×ˢ
      (siteBox z (D * B t ^ 2) (mesh B t 0) ×ˢ siteBox z (D * B t ^ 2) (mesh B t 0))).card : ℝ))
    ?_ ?_
  · unfold centralLinksAt
    classical
    exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_image_le
  · simp only [Finset.card_product, Nat.cast_mul]
    have e : 37 ^ 2 * 68 ^ 2 * D ^ 4 = (37 * D) * (37 * D) * ((68 * D) * (68 * D)) := by ring
    rw [e]
    exact mul_le_mul (mul_le_mul a1 a1 (by positivity) (by positivity))
      (mul_le_mul a2 a2 (by positivity) (by positivity)) (by positivity) (by positivity)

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
      v * (((gridDown (levelLen t 0) r).toNNReal : ℝ) - (gridUp (levelLen t 0) s).toNNReal) - q ≤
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

/-- The end walks at the second end: from (r, x) down to a level-J grid time i h_J, at the
level-J grid site of x; windows (i h_J, i h_J + h_J/2]. -/
def topWalksAt (o D t z ρ : ℝ) (B : ℝ → ℝ) (J : ℕ) : Finset (Time × ℤ × ℤ) :=
  (timeBoxAt o D t (levelLen t J) ×ˢ endSites z ρ).image fun p =>
    (((p.1 : ℝ) * levelLen t J).toNNReal, p.2, gridSite (mesh B t J) p.2)

/-- The end walks at the first end: from a level-J grid time i h_J and the level-J grid site
of y down to (s, y); windows (i h_J − h_J/2, i h_J]. -/
def botWalksAt (o D t z ρ : ℝ) (B : ℝ → ℝ) (J : ℕ) : Finset (Time × ℤ × ℤ) :=
  (timeBoxAt o D t (levelLen t J) ×ˢ endSites z ρ).image fun p =>
    (((p.1 : ℝ) * levelLen t J - levelLen t J / 2).toNNReal, gridSite (mesh B t J) p.2, p.2)

lemma walks_card_at {o D t z ρ : ℝ} {B : ℝ → ℝ} {J : ℕ} (hh : 0 < levelLen t J) (hDt : 0 ≤ D * t)
    (hρ : 0 ≤ ρ) :
    ((topWalksAt o D t z ρ B J).card : ℝ) ≤ (D * t / levelLen t J + 5) * (2 * ρ + 1) ∧
      ((botWalksAt o D t z ρ B J).card : ℝ) ≤ (D * t / levelLen t J + 5) * (2 * ρ + 1) := by
  have hT : (((timeBoxAt o D t (levelLen t J) ×ˢ endSites z ρ).card : ℕ) : ℝ) ≤
      (D * t / levelLen t J + 5) * (2 * ρ + 1) := by
    rw [Finset.card_product, Nat.cast_mul]
    exact mul_le_mul (timeBoxAt_card hh hDt) (endSites_card hρ) (by positivity)
      (by have := timeBoxAt_card (o := o) (D := D) hh hDt; positivity)
  exact ⟨le_trans (by exact_mod_cast Finset.card_image_le) hT,
    le_trans (by exact_mod_cast Finset.card_image_le) hT⟩

/-- The route form behind `Joined` (the input of `joined_inner`): a route from x down to y
over (a', b'] with a ≤ a' ≤ b' < b, of cost ≤ K over the whole duration b − a. -/
def RouteJoin (n : Counts) (m : Bits) (v : ℝ) (a b : Time) (x y : ℤ) (K : ℝ) : Prop :=
  ∃ (a' b' : Time) (cs : List ℤ) (q : ℤ), a ≤ a' ∧ a' ≤ b' ∧ b' < b ∧
    Route n (marks m) a' x (Ioc a' b') cs y q ∧ v * ((b : ℝ) - a) - q ≤ K

lemma RouteJoin.joined {n : Counts} {m : Bits} {v : ℝ} {a b : Time} {x y : ℤ} {K : ℝ}
    (hn : regular n) (h : RouteJoin n m v a b x y K) : Joined n m v a b x y K := by
  obtain ⟨a', b', cs, q, h1, h2, h3, hr, hK⟩ := h
  exact joined_inner hn h1 h2 h3 hr hK

lemma RouteJoin.mono {n : Counts} {m : Bits} {v : ℝ} {a b : Time} {x y : ℤ} {K K' : ℝ}
    (h : RouteJoin n m v a b x y K) (hK : K ≤ K') : RouteJoin n m v a b x y K' := by
  obtain ⟨a', b', cs, q, h1, h2, h3, hr, hq⟩ := h
  exact ⟨a', b', cs, q, h1, h2, h3, hr, hq.trans hK⟩

/-- `ends_joined` in route form: the two end walks (weight ≥ 0) and the middle route glue
into one route over (a', b'], of cost ≤ K + v((b − a) − (g₂ − g₁)). -/
lemma ends_route {n : Counts} {m : Bits} {v : ℝ} {a a' g₁ g₂ b' b : Time}
    {x xh yh y : ℤ} {K : ℝ}
    (h1 : a ≤ a') (h2 : a' ≤ g₁) (h3 : g₁ ≤ g₂) (h4 : g₂ ≤ b') (h5 : b' < b)
    (top : ∃ cs q, Route n (marks m) g₂ x (Ioc g₂ b') cs xh q ∧ 0 ≤ q)
    (mid : ∃ cs q, Route n (marks m) g₁ xh (Ioc g₁ g₂) cs yh q ∧ v * ((g₂ : ℝ) - g₁) - q ≤ K)
    (bot : ∃ cs q, Route n (marks m) a' yh (Ioc a' g₁) cs y q ∧ 0 ≤ q) :
    RouteJoin n m v a b x y (K + v * (((b : ℝ) - a) - ((g₂ : ℝ) - g₁))) := by
  have top' : ∃ cs d, Route n (marks m) g₂ x (Ioc g₂ b') cs xh d ∧
      v * ((b' : ℝ) - g₂) - d ≤ v * ((b' : ℝ) - g₂) := by
    obtain ⟨cs, q, hr, hq⟩ := top
    exact ⟨cs, q, hr, by have : (0 : ℝ) ≤ q := (by exact_mod_cast hq); linarith⟩
  have bot' : ∃ cs e, Route n (marks m) a' yh (Ioc a' g₁) cs y e ∧
      v * ((g₁ : ℝ) - a') - e ≤ v * ((g₁ : ℝ) - a') := by
    obtain ⟨cs, q, hr, hq⟩ := bot
    exact ⟨cs, q, hr, by have : (0 : ℝ) ≤ q := (by exact_mod_cast hq); linarith⟩
  have upper := join_cost h3 h4 top' mid
  obtain ⟨cs, q, hr, hq⟩ := join_cost h2 (h3.trans h4) upper bot'
  exact ⟨a', b', cs, q, h1, h2.trans (h3.trans h4), h5, hr, by linarith⟩

/-- J2 step 7 (e), the deterministic assembly. On the good event (every link of the chains
and the central link good, every end walk good) every admissible (s, r, x, y) is joined, at
the cost of the chains, the central link and the two end windows. -/
lemma route_of_good {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R)
    {o v D t z ts D' K k u C₂ : ℝ} {J : ℕ} {n : Counts} {m : Bits}
    (hD : 1 ≤ D) (hts : 0 < ts) (hC₂ : 16 * ts ≤ C₂) (hC₂t : 2 * t₀ ≤ C₂) (hu : 1 ≤ u)
    (ht : 0 < t) (hfit : ∀ j ≤ J, C₂ * (u + j) ≤ levelLen t j)
    (hD' : (2 * D + 1) * (8 / 3) + 2 / B t₀ ^ 2 ≤ D')
    (gT : ∀ j < J, ∀ τ ∈ topLinksAt o D t z (D * B t ^ 2) ts D' B u j,
      linkOK n (marks m) v K k (12 * (u + j)) B τ)
    (gB : ∀ j < J, ∀ τ ∈ botLinksAt o D t z (D * B t ^ 2) ts D' B u j,
      linkOK n (marks m) v K k (12 * (u + j)) B τ)
    (gC : ∀ τ ∈ centralLinksAt o D t z (D * B t ^ 2) ts D' B u, linkOK n (marks m) v K k u B τ)
    (wT : ∀ τ ∈ topWalksAt o D t z (D * B t ^ 2) B J, ∃ cs q,
      Route n (marks m) τ.1 τ.2.1 (Ioc τ.1 (τ.1 + walkLen t J)) cs τ.2.2 q ∧ 0 ≤ q)
    (wB : ∀ τ ∈ botWalksAt o D t z (D * B t ^ 2) B J, ∃ cs q,
      Route n (marks m) τ.1 τ.2.1 (Ioc τ.1 (τ.1 + walkLen t J)) cs τ.2.2 q ∧ 0 ≤ q)
    {s r : Time} {x y : ℤ} (ho : 0 ≤ o) (hos : o ≤ s) (hr : (r : ℝ) ≤ o + D * t) (h1 : t / 2 ≤ (r : ℝ) - s)
    (h2 : (r : ℝ) - s ≤ 2 * t) (hx : |(x : ℝ) - z| ≤ D * B t ^ 2)
    (hy : |(y : ℝ) - z| ≤ D * B t ^ 2) :
    RouteJoin n m v s r x y
      ((∑ i ∈ Finset.range J, K * B (((gridDown (levelLen t (i + 1)) r).toNNReal : ℝ) -
          (gridDown (levelLen t i) r).toNNReal) * (12 * (u + i)) ^ k) +
        (K * B (((gridDown (levelLen t 0) r).toNNReal : ℝ) - (gridUp (levelLen t 0) s).toNNReal) *
            u ^ k +
          ∑ i ∈ Finset.range J, K * B (((gridUp (levelLen t (J - (i + 1))) s).toNNReal : ℝ) -
            (gridUp (levelLen t (J - i)) s).toNNReal) * (12 * (u + (J - (i + 1) : ℕ))) ^ k) +
        v * (((r : ℝ) - s) - (((gridDown (levelLen t J) r).toNNReal : ℝ) -
          (gridUp (levelLen t J) s).toNNReal))) := by
  have ht₀ : 1 ≤ t₀ := hR.1
  have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
  have hD3 : 8 / 3 + 2 / B t₀ ^ 2 ≤ D' := by
    have : (8 : ℝ) / 3 ≤ (2 * D + 1) * (8 / 3) := by nlinarith
    linarith
  have hρ : |(x : ℝ) - z| ≤ D * B t ^ 2 := hx
  have hlen : ∀ i, levelLen t i ≤ t / 32 := fun i => by
    unfold levelLen; exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  set hJ := levelLen t J with hJ_def
  have hhJ : 0 < hJ := levelLen_pos ht J
  have h0fit : C₂ * u ≤ levelLen t 0 := by simpa using hfit 0 (Nat.zero_le _)
  -- the chains and the central link
  have top := top_chain_at hR hts hC₂ hC₂t hu ht hfit hD3 gT (r := r) (x := x) ho (by linarith) hr hρ
  have bot := bot_chain_at hR hts hC₂ hC₂t hu ht hfit hD3 gB (s := s) (y := y) hos (by linarith) hy
  have cen := central_link_at hR hD hts hC₂ hC₂t hu ht h0fit hD' gC hos hr h1 h2 hx hy
  -- the times, as reals
  have hgap := central_gap ht hs0 h1 h2
  have hupJ := gridUp_bounds hhJ hs0
  have hdnJ := gridDown_bounds (b := (r : ℝ)) hhJ
  have hup0 := up_le ht hs0 J
  have hdn0 := down_le (b := (r : ℝ)) ht J
  have hend := end_times (b := (r : ℝ)) hhJ hs0
  rw [← hJ_def] at hup0 hdn0
  have c1 : ((gridUp hJ s).toNNReal : ℝ) = gridUp hJ s := Real.coe_toNNReal _ (by linarith)
  have c2 : ((gridUp (levelLen t 0) s).toNNReal : ℝ) = gridUp (levelLen t 0) s :=
    Real.coe_toNNReal _ (by linarith)
  have c3 : ((gridDown (levelLen t 0) r).toNNReal : ℝ) = gridDown (levelLen t 0) r :=
    Real.coe_toNNReal _ (by linarith)
  have c4 : ((gridDown hJ r).toNNReal : ℝ) = gridDown hJ r := Real.coe_toNNReal _ (by linarith)
  have cw : (walkLen t J : ℝ) = hJ / 2 := Real.coe_toNNReal _ (by linarith)
  have ca : ((gridUp hJ s - hJ / 2).toNNReal : ℝ) = gridUp hJ s - hJ / 2 :=
    Real.coe_toNNReal _ (by linarith)
  have o1 : (gridUp hJ s).toNNReal ≤ (gridUp (levelLen t 0) s).toNNReal :=
    Real.toNNReal_le_toNNReal hup0
  have o2 : (gridUp (levelLen t 0) s).toNNReal ≤ (gridDown (levelLen t 0) r).toNNReal :=
    Real.toNNReal_le_toNNReal (by linarith)
  have o3 : (gridDown (levelLen t 0) r).toNNReal ≤ (gridDown hJ r).toNNReal :=
    Real.toNNReal_le_toNNReal hdn0
  -- the middle part
  have mid := join_cost (o1.trans o2) o3 top (join_cost o1 o2 cen bot)
  -- the end walks
  obtain ⟨hm0, -⟩ := mesh_bounds B t J
  obtain ⟨idT, eqT⟩ := down_index_at (o := o) (D := D) (t := t) hhJ (by linarith [hlen J]) hr
  obtain ⟨idB, eqB⟩ := up_index_at (o := o) (D := D) (t := t) hhJ hs0 hos (by linarith)
  have memT : ((gridDown hJ r).toNNReal, x, gridSite (mesh B t J) x) ∈
      topWalksAt o D t z (D * B t ^ 2) B J := by
    simp only [topWalksAt, Finset.mem_image]
    exact ⟨(⌈(r : ℝ) / hJ⌉ - 2, x), Finset.mem_product.mpr ⟨idT, endSites_mem hx⟩,
      by rw [eqT, hJ_def]⟩
  have memB : ((gridUp hJ s - hJ / 2).toNNReal, gridSite (mesh B t J) y, y) ∈
      botWalksAt o D t z (D * B t ^ 2) B J := by
    simp only [botWalksAt, Finset.mem_image]
    exact ⟨(((⌊(s : ℝ) / hJ⌋₊ + 2 : ℕ) : ℤ), y), Finset.mem_product.mpr ⟨idB, endSites_mem hy⟩,
      by rw [eqB, hJ_def]⟩
  have topW := wT _ memT
  have botW := wB _ memB
  have hsum : (gridUp hJ s - hJ / 2).toNNReal + walkLen t J = (gridUp hJ s).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, ca, cw, c1]; ring
  rw [hsum] at botW
  have j := ends_route (m := m) (v := v)
    (a := s) (a' := (gridUp hJ s - hJ / 2).toNNReal) (b' := (gridDown hJ r).toNNReal + walkLen t J)
    (b := r)
    (NNReal.coe_le_coe.mp (by rw [ca]; linarith)) (Real.toNNReal_le_toNNReal (by linarith))
    ((o1.trans o2).trans o3) le_self_add
    (NNReal.coe_lt_coe.mp (by rw [NNReal.coe_add, c4, cw]; linarith)) topW mid botW
  convert j using 2

/-- The end walks number at most (D + 5)(2 D W_{t₀} + 1)(1 + t)² at each end (h_J ≥ 1,
W_t ≤ (t/t₀) W_{t₀}). -/
lemma walk_count_at {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {o D t z : ℝ} {J : ℕ}
    (hD : 1 ≤ D) (htt₀ : t₀ ≤ t) (hJ : 1 ≤ levelLen t J) :
    ((topWalksAt o D t z (D * B t ^ 2) B J).card : ℝ) ≤
        (D + 5) * (2 * D * B t₀ ^ 2 + 1) * (1 + t) ^ 2 ∧
      ((botWalksAt o D t z (D * B t ^ 2) B J).card : ℝ) ≤
        (D + 5) * (2 * D * B t₀ ^ 2 + 1) * (1 + t) ^ 2 := by
  have ht₀ : 1 ≤ t₀ := hR.1
  have ht : 0 < t := by linarith
  have hhJ : 0 < levelLen t J := by linarith
  obtain ⟨c1, c2⟩ := walks_card_at (o := o) (z := z) (B := B) hhJ (by positivity) (by positivity : (0 : ℝ) ≤ D * B t ^ 2)
  have hW := width_ratio hR le_rfl htt₀
  have hW0 : 0 ≤ B t₀ ^ 2 := sq_nonneg _
  have h1 : D * t / levelLen t J + 5 ≤ (D + 5) * (1 + t) := by
    have : D * t / levelLen t J ≤ D * t := div_le_self (by positivity) hJ
    nlinarith
  have h2 : 2 * (D * B t ^ 2) + 1 ≤ (2 * D * B t₀ ^ 2 + 1) * (1 + t) := by
    have h3 : t / t₀ ≤ t := div_le_self ht.le ht₀
    have h4 : B t ^ 2 ≤ t * B t₀ ^ 2 := hW.trans (mul_le_mul_of_nonneg_right h3 hW0)
    nlinarith
  have key : (D * t / levelLen t J + 5) * (2 * (D * B t ^ 2) + 1) ≤
      (D + 5) * (2 * D * B t₀ ^ 2 + 1) * (1 + t) ^ 2 := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith
  exact ⟨c1.trans key, c2.trans key⟩

section Families

universe w

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- J2 step 7 (e), the L:tt-join clause from a base time o, in route form: for every
D ≥ 1 there are C and k = max (1/(2a)) 1 such that, for 1 ≤ u and C u^k ≤ t, except with
probability ≤ C e^{−u} the clocks are regular and every (s, r, x, y) with o ≤ s, r ≤ o + D t,
t/2 ≤ r − s ≤ 2t and x, y within D W_t of z is joined in route form at cost C B(t) u^k. -/
theorem tt_route_at (hα : 0 < (α : ℝ)) (h : MarkedClocks α P N M) {v : ℝ} {B : ℝ → ℝ}
    {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) (hd : Directions.{w} α v B) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
      ∀ (z u : ℝ) (t o : Time), 1 ≤ u → C * u ^ k ≤ (t : ℝ) →
        P.real {ω | ¬ ∀ (s r : Time) (x y : ℤ), (o : ℝ) ≤ s → (r : ℝ) ≤ o + D * t →
          (t : ℝ) / 2 ≤ (r : ℝ) - s → (r : ℝ) - s ≤ 2 * t →
          |(x : ℝ) - z| ≤ D * B t ^ 2 → |(y : ℝ) - z| ≤ D * B t ^ 2 →
          regular (N ω) ∧ RouteJoin (N ω) (M ω) v s r x y (C * B t * u ^ k)} ≤
          C * Real.exp (-u) := by
  classical
  obtain ⟨c, Cs, t₁, F, hc, hCs, hS⟩ := directions_selector hd
  have ht₀ : 1 ≤ t₀ := hR.1
  have ha : 0 < a := hR.2.1
  have hR1 : 1 ≤ R := hR.2.2.2.2.1
  have hBpos := hR.2.2.2.2.2.1
  have hB0 := hBpos t₀ le_rfl
  set D' := (2 * D + 1) * (8 / 3) + 2 / B t₀ ^ 2 with hD'_def
  have hD'1 : 1 ≤ D' := by
    have : 0 ≤ 2 / B t₀ ^ 2 := by positivity
    linarith
  obtain ⟨K, Cst, ts, hK, hCst, hts, hpair⟩ := pair_route_cost hα h hR hc hCs hS hD'1
  set k₀ := (2 * a)⁻¹ with hk₀
  have hk0 : 0 ≤ k₀ := by positivity
  obtain ⟨S, hS0, hsum⟩ := level_sum ha hk0
  have hα4 : 0 < (α : ℝ) / 4 := by positivity
  obtain ⟨H, hH, hwide⟩ := width_small hR hα4
  set C₂ := max (max (16 * ts) (2 * t₀)) (max (128 / (α : ℝ)) (max H 1)) with hC₂_def
  have c2a : 16 * ts ≤ C₂ := le_trans (le_max_left _ _) (le_max_left _ _)
  have c2b : 2 * t₀ ≤ C₂ := le_trans (le_max_right _ _) (le_max_left _ _)
  have c2c : 128 / (α : ℝ) ≤ C₂ := le_trans (le_max_left _ _) (le_max_right _ _)
  have c2d : H ≤ C₂ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have c2e : 1 ≤ C₂ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hC₂0 : 0 < C₂ := by linarith
  obtain ⟨A, hA0, hAc⟩ := end_cost hR (v := v) hC₂0.le
  set A_D := 37 ^ 2 * 68 ^ 2 * 64 * D ^ 4 with hA_D
  set A_c := 37 ^ 2 * 68 ^ 2 * D ^ 4 with hA_c
  set Cw := (D + 5) * (2 * D * B t₀ ^ 2 + 1) with hCw
  set Cprob := 4 * A_D * Cst + A_c * Cst + 2 * (Cw * (4 * (257 * C₂) ^ 2)) with hCprob
  set Ccost := 2 * K * R * 12 ^ k₀ * S + 2 * K + A with hCcost
  set C := max (max Ccost Cprob) (max (32 * C₂) 1) with hC_def
  have hC1 : 1 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCc : Ccost ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCp : Cprob ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC32 : 32 * C₂ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  refine ⟨C, max k₀ 1, by linarith, by positivity, ?_⟩
  intro z u t o hu hCt
  have ho : (0 : ℝ) ≤ o := o.coe_nonneg
  have huk : u ≤ u ^ max k₀ 1 := by
    have := Real.rpow_le_rpow_of_exponent_le hu (le_max_right k₀ 1)
    rwa [Real.rpow_one] at this
  have ht32 : C₂ * u ≤ (t : ℝ) / 32 := by
    have : 32 * C₂ * u ≤ C * u ^ max k₀ 1 :=
      mul_le_mul hC32 huk (by linarith) (by linarith)
    linarith
  have ht : 0 < (t : ℝ) := by
    have := mul_pos hC₂0 (by linarith : (0 : ℝ) < u)
    linarith
  obtain ⟨J, hfit', hlast'⟩ := last_level (k₂ := 1) hC₂0 zero_le_one hu (by rwa [Real.rpow_one])
  have hfit : ∀ j ≤ J, C₂ * (u + j) ≤ levelLen t j := fun j hj => by
    simpa [Real.rpow_one] using hfit' j hj
  have hlast : levelLen t (J + 1) < C₂ * (u + J + 1) := by
    have := hlast'; rw [Real.rpow_one] at this; push_cast at this; linarith
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hJge : C₂ ≤ levelLen t J := by
    have := hfit J le_rfl
    have : C₂ ≤ C₂ * (u + J) := le_mul_of_one_le_right hC₂0.le (by linarith)
    linarith
  have hJ1 : 1 ≤ levelLen t J := c2e.trans hJge
  have hreach : B (levelLen t J) ^ 2 + 1 ≤ (α : ℝ) / 4 * levelLen t J := hwide _ (c2d.trans hJge)
  have hsucc : levelLen t (J + 1) = levelLen t J / 8 := levelLen_succ t J
  have h8J : levelLen t J * 8 ^ J * 32 = t := by unfold levelLen; field_simp
  have h2J : (2 : ℝ) ^ J < t := by
    have h1 : (2 : ℝ) ^ J ≤ 8 ^ J := pow_le_pow_left₀ (by norm_num) (by norm_num) J
    have h2 : (8 : ℝ) ^ J < levelLen t J * 8 ^ J * 32 := by
      have : (1 : ℝ) ≤ 8 ^ J := one_le_pow₀ (by norm_num)
      have := mul_le_mul_of_nonneg_right hJ1 (by positivity : (0 : ℝ) ≤ 8 ^ J)
      linarith
    linarith
  have hhJ8 : levelLen t J ≤ 8 * C₂ * (u + J + 1) := by linarith
  have htmax : (t : ℝ) ≤ 256 * C₂ * 8 ^ J * (u + J + 1) := by
    have := mul_le_mul_of_nonneg_left hhJ8 (by positivity : (0 : ℝ) ≤ 32 * 8 ^ J)
    linarith
  have htt₀ : t₀ ≤ t := by
    have := hfit 0 (Nat.zero_le _)
    have : levelLen t 0 ≤ t := by simp only [levelLen]; norm_num; linarith
    have : C₂ ≤ C₂ * (u + ((0 : ℕ) : ℝ)) := le_mul_of_one_le_right hC₂0.le (by simpa using hu)
    linarith
  -- the families
  set ρ := D * B t ^ 2 with hρ
  let badL : Finset (Time × Time × ℤ × ℤ) → ℝ → Set Ω := fun T u' =>
    {ω | ∃ τ ∈ T, ¬ ∃ cs r, Route (N ω) (marks (M ω)) τ.1 τ.2.2.1 (Ioc τ.1 τ.2.1) cs
        τ.2.2.2 r ∧ v * ((τ.2.1 : ℝ) - τ.1) - r ≤ K * B ((τ.2.1 : ℝ) - τ.1) * u' ^ k₀}
  let badW : Finset (Time × ℤ × ℤ) → Set Ω := fun E =>
    {ω | ∃ τ ∈ E, ¬ ∃ cs q, Route (N ω) (marks (M ω)) τ.1 τ.2.1 (Ioc τ.1 (τ.1 + walkLen t J)) cs
        τ.2.2 q ∧ 0 ≤ q}
  set E0 := {ω | ¬ regular (N ω)} with hE0
  set Bad := E0 ∪ (⋃ j ∈ Finset.range J, badL (topLinksAt o D t z ρ ts D' B u j) (12 * (u + j))) ∪
    (⋃ j ∈ Finset.range J, badL (botLinksAt o D t z ρ ts D' B u j) (12 * (u + j))) ∪
    badL (centralLinksAt o D t z ρ ts D' B u) u ∪ badW (topWalksAt o D t z ρ B J) ∪
    badW (botWalksAt o D t z ρ B J) with hBad
  -- off Bad, everything is joined
  have hsub : {ω | ¬ ∀ (s r : Time) (x y : ℤ), (o : ℝ) ≤ s → (r : ℝ) ≤ o + D * t →
      (t : ℝ) / 2 ≤ (r : ℝ) - s → (r : ℝ) - s ≤ 2 * t →
      |(x : ℝ) - z| ≤ D * B t ^ 2 → |(y : ℝ) - z| ≤ D * B t ^ 2 →
      regular (N ω) ∧ RouteJoin (N ω) (M ω) v s r x y (C * B t * u ^ max k₀ 1)} ⊆ Bad := by
    intro ω hω
    by_contra hnot
    apply hω
    have hreg : regular (N ω) := by
      by_contra hc; exact hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc)))))
    have gT : ∀ j ∈ Finset.range J, ∀ τ ∈ topLinksAt o D t z ρ ts D' B u j,
        linkOK (N ω) (marks (M ω)) v K k₀ (12 * (u + j)) B τ := fun j hj τ hτ => by
      by_contra hc
      exact hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, τ, hτ, hc⟩))))))
    have gB : ∀ j ∈ Finset.range J, ∀ τ ∈ botLinksAt o D t z ρ ts D' B u j,
        linkOK (N ω) (marks (M ω)) v K k₀ (12 * (u + j)) B τ := fun j hj τ hτ => by
      by_contra hc
      exact hnot (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, τ, hτ, hc⟩)))))
    have gC : ∀ τ ∈ centralLinksAt o D t z ρ ts D' B u,
        linkOK (N ω) (marks (M ω)) v K k₀ u B τ := fun τ hτ => by
      by_contra hc
      exact hnot (Or.inl (Or.inl (Or.inr ⟨τ, hτ, hc⟩)))
    have wT : ∀ τ ∈ topWalksAt o D t z ρ B J, ∃ cs q, Route (N ω) (marks (M ω)) τ.1 τ.2.1
        (Ioc τ.1 (τ.1 + walkLen t J)) cs τ.2.2 q ∧ 0 ≤ q := fun τ hτ => by
      by_contra hc
      exact hnot (Or.inl (Or.inr ⟨τ, hτ, hc⟩))
    have wB : ∀ τ ∈ botWalksAt o D t z ρ B J, ∃ cs q, Route (N ω) (marks (M ω)) τ.1 τ.2.1
        (Ioc τ.1 (τ.1 + walkLen t J)) cs τ.2.2 q ∧ 0 ≤ q := fun τ hτ => by
      by_contra hc
      exact hnot (Or.inr ⟨τ, hτ, hc⟩)
    intro s r x y hos hr h1 h2 hx hy
    have j := route_of_good hR (K := K) (k := k₀) (m := M ω) hD hts c2a c2b hu ht hfit le_rfl
      (fun j hj τ hτ => gT j (Finset.mem_range.mpr hj) τ hτ)
      (fun j hj τ hτ => gB j (Finset.mem_range.mpr hj) τ hτ) gC wT wB ho hos hr h1 h2 hx hy
    refine ⟨hreg, j.mono ?_⟩
    have hA := hAc u t (levelLen t J) J hu htt₀ h2J hhJ8
    have hsum' := hsum t u
    refine (total_cost hR hK c2b hu ht hfit (hsum' · ht hu) hA h1 h2).trans ?_
    have hBt := (hBpos t htt₀).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCc hBt)
      (Real.rpow_nonneg (by linarith) _)
  -- the bounds
  have bE0 : P E0 = 0 := by
    have := regular_ae (P := P) (N := N) h.1
    rw [ae_iff] at this
    simpa [hE0] using this
  have bL : ∀ (T : Finset (Time × Time × ℤ × ℤ)) (u' : ℝ), 1 ≤ u' →
      (∀ τ ∈ T, linkCond ts D' B u' τ) → P (badL T u') ≤ T.card * ENNReal.ofReal (Cst * exp (-u')) :=
    fun T u' hu' hT => tuples_fail hpair hu' T hT
  have memL : ∀ {T' : Finset (Time × Time × ℤ × ℤ)} {u' : ℝ},
      ∀ τ ∈ T'.filter (linkCond ts D' B u'), linkCond ts D' B u' τ :=
    fun τ hτ => (Finset.mem_filter.mp hτ).2
  have cardL : ∀ j < J, ((topLinksAt o D t z ρ ts D' B u j).card : ℝ) ≤ A_D * 8 ^ (4 * j) ∧
      ((botLinksAt o D t z ρ ts D' B u j).card : ℝ) ≤ A_D * 8 ^ (4 * j) := fun j hj => by
    have hj1 : t₀ ≤ levelLen t (j + 1) := by
      have := hfit (j + 1) hj
      have : C₂ ≤ C₂ * (u + (j + 1 : ℕ)) :=
        le_mul_of_one_le_right hC₂0.le (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
      linarith
    exact level_card_at hR hD ht j hj1
  have toReal_bound : ∀ (n : ℕ) (x y : ℝ), 0 ≤ x → (n : ℝ) ≤ y →
      (n : ℝ≥0∞) * ENNReal.ofReal x ≤ ENNReal.ofReal (y * x) := fun n x y hx hn => by
    rw [ENNReal.ofReal_mul (by linarith [Nat.cast_nonneg (α := ℝ) n]), ← ENNReal.ofReal_natCast]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hn) (by simp)
  have levels : ∀ (T : ℕ → Finset (Time × Time × ℤ × ℤ)),
      (∀ j < J, ((T j).card : ℝ) ≤ A_D * 8 ^ (4 * j)) →
      (∀ j < J, ∀ τ ∈ T j, linkCond ts D' B (12 * (u + j)) τ) →
      P (⋃ j ∈ Finset.range J, badL (T j) (12 * (u + j))) ≤
        ENNReal.ofReal (2 * A_D * Cst * exp (-u)) := fun T hcard hcond => by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ j ∈ Finset.range J, P (badL (T j) (12 * (u + j)))
        ≤ ∑ j ∈ Finset.range J, ENNReal.ofReal (A_D * 8 ^ (4 * j) * (Cst * exp (-(12 * (u + j))))) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' := Finset.mem_range.mp hj
          refine (bL (T j) _ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (hcond j hj')).trans ?_
          exact toReal_bound _ _ _ (by positivity) (hcard j hj')
      _ = ENNReal.ofReal (∑ j ∈ Finset.range J, A_D * 8 ^ (4 * j) * (Cst * exp (-(12 * (u + j))))) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity).symm
      _ ≤ ENNReal.ofReal (2 * A_D * Cst * exp (-u)) :=
          ENNReal.ofReal_le_ofReal (level_fail (by positivity) hCst (by linarith) J)
  have bT := levels (fun j => topLinksAt o D t z ρ ts D' B u j) (fun j hj => (cardL j hj).1)
    (fun j _ τ hτ => memL τ hτ)
  have bB := levels (fun j => botLinksAt o D t z ρ ts D' B u j) (fun j hj => (cardL j hj).2)
    (fun j _ τ hτ => memL τ hτ)
  have bC : P (badL (centralLinksAt o D t z ρ ts D' B u) u) ≤ ENNReal.ofReal (A_c * Cst * exp (-u)) := by
    refine (bL _ u hu fun τ hτ => memL τ hτ).trans ?_
    have h0 : t₀ ≤ levelLen t 0 := by
      have := hfit 0 (Nat.zero_le _)
      have : C₂ ≤ C₂ * (u + ((0 : ℕ) : ℝ)) := le_mul_of_one_le_right hC₂0.le (by simpa using hu)
      linarith
    have := toReal_bound _ (Cst * exp (-u)) _ (by positivity) (central_card_at (o := o) (z := z) (ts := ts)
      (D' := D') (u := u) hR hD ht h0)
    rwa [show A_c * (Cst * exp (-u)) = A_c * Cst * exp (-u) by ring] at this
  -- the walks
  have hwl : (walkLen t J : ℝ) = levelLen t J / 2 := Real.coe_toNNReal _ (by linarith)
  have hwl0 : 0 < walkLen t J := by
    rw [← NNReal.coe_pos, hwl]; linarith
  have hfrac : (((fraction α * walkLen t J : ℝ≥0)) : ℝ) = (α : ℝ) * (levelLen t J / 2) := by
    rw [NNReal.coe_mul, hwl]; rfl
  have hMJ := mesh_bounds B t J
  have hMpos : (0 : ℤ) < mesh B t J := by have := hMJ.1; omega
  have walkE : ∀ x : ℤ, |((gridSite (mesh B t J) x : ℤ) : ℝ) - x| ≤
      (((fraction α * walkLen t J : ℝ≥0)) : ℝ) / 2 := fun x => by
    obtain ⟨n1, n2⟩ := gridSite_near hMpos x
    have r1 : (0 : ℝ) ≤ x - gridSite (mesh B t J) x := by exact_mod_cast n1
    have r2 : (x : ℝ) - gridSite (mesh B t J) x < mesh B t J := by exact_mod_cast n2
    rw [hfrac, abs_sub_comm, abs_of_nonneg r1]
    linarith [hMJ.2]
  have walkE' : ∀ x : ℤ, |(x : ℝ) - ((gridSite (mesh B t J) x : ℤ) : ℝ)| ≤
      (((fraction α * walkLen t J : ℝ≥0)) : ℝ) / 2 := fun x => by
    rw [abs_sub_comm]; exact walkE x
  have hexp : ENNReal.ofReal (exp (-((((fraction α * walkLen t J : ℝ≥0)) : ℝ) / 8))) ≤
      ENNReal.ofReal (exp (-((α : ℝ) / 16 * C₂ * (u + J)))) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [hfrac]
    have := mul_le_mul_of_nonneg_left (hfit J le_rfl) (by positivity : (0 : ℝ) ≤ (α : ℝ) / 16)
    linarith
  obtain ⟨wc1, wc2⟩ := walk_count_at (z := z) hR hD htt₀ hJ1
  have hκ : 8 ≤ (α : ℝ) / 16 * C₂ := by
    have := (div_le_iff₀ hα).mp c2c
    linarith
  have hend := end_sum c2e (by linarith) ht.le htmax hκ
  have walkB : ∀ E : Finset (Time × ℤ × ℤ), ((E.card : ℝ) ≤ Cw * (1 + t) ^ 2) →
      (∀ τ ∈ E, |(τ.2.2 : ℝ) - τ.2.1| ≤ (((fraction α * walkLen t J : ℝ≥0)) : ℝ) / 2) →
      P (badW E) ≤ ENNReal.ofReal (Cw * (4 * (257 * C₂) ^ 2) * exp (-u)) := fun E hE hd => by
    refine (walks_fail h hwl0 E hd).trans ?_
    refine (mul_le_mul_of_nonneg_left hexp (by simp)).trans ?_
    refine (toReal_bound _ _ _ (by positivity) hE).trans (ENNReal.ofReal_le_ofReal ?_)
    have hCw0 : 0 ≤ Cw := by positivity
    calc Cw * (1 + t) ^ 2 * exp (-((α : ℝ) / 16 * C₂ * (u + J)))
        = Cw * ((1 + t) ^ 2 * exp (-((α : ℝ) / 16 * C₂ * (u + J)))) := by ring
      _ ≤ Cw * (4 * (257 * C₂) ^ 2 * exp (-u)) := mul_le_mul_of_nonneg_left hend hCw0
      _ = Cw * (4 * (257 * C₂) ^ 2) * exp (-u) := by ring
  have bWT := walkB (topWalksAt o D t z ρ B J) (by simpa [hCw] using wc1) (fun τ hτ => by
    simp only [topWalksAt, Finset.mem_image] at hτ
    obtain ⟨p, -, rfl⟩ := hτ
    exact walkE p.2)
  have bWB := walkB (botWalksAt o D t z ρ B J) (by simpa [hCw] using wc2) (fun τ hτ => by
    simp only [botWalksAt, Finset.mem_image] at hτ
    obtain ⟨p, -, rfl⟩ := hτ
    exact walkE' p.2)
  -- the sum
  have hPB : P Bad ≤ ENNReal.ofReal (Cprob * exp (-u)) := by
    have e : Cprob * exp (-u) = 2 * A_D * Cst * exp (-u) + 2 * A_D * Cst * exp (-u) +
        A_c * Cst * exp (-u) + Cw * (4 * (257 * C₂) ^ 2) * exp (-u) +
        Cw * (4 * (257 * C₂) ^ 2) * exp (-u) := by rw [hCprob]; ring
    rw [e, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (measure_union_le _ _).trans (add_le_add ?_ bWB)
    refine (measure_union_le _ _).trans (add_le_add ?_ bWT)
    refine (measure_union_le _ _).trans (add_le_add ?_ bC)
    refine (measure_union_le _ _).trans (add_le_add ?_ bB)
    refine (measure_union_le _ _).trans ?_
    rw [bE0, zero_add]
    exact bT
  have hP := (measure_mono hsub).trans hPB
  calc P.real _ ≤ Cprob * exp (-u) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hP
    _ ≤ C * exp (-u) := mul_le_mul_of_nonneg_right hCp (Real.exp_pos _).le

end Families

end TetrominoDeposition.Ring.Join
