/-
Le Chen. Proof of L:mix-a35, eighth part: the change of time between
sticky ages and the grid lemmas, and the good events at the ends of the grids. Book, Chapter
19.
-/
module

public import TetrominoDeposition.Mix.Joins.EndPieces
public import TetrominoDeposition.Mix.Joins.Middle
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix.Joins

open Graphical Cell Ring.Join
open Ages (Diagram)

universe v

/-! ### Change of time -/

lemma levelLen_div (t α : ℝ) (j : ℕ) : levelLen (t / α) j = levelLen t j / α := by
  unfold levelLen
  ring

lemma gridUp_div {α : ℝ} (hα : 0 < α) (h s : ℝ) : gridUp (h / α) (s / α) = gridUp h s / α := by
  unfold gridUp
  rw [div_div_div_cancel_right₀ hα.ne']
  ring

lemma gridDown_div {α : ℝ} (hα : 0 < α) (h s : ℝ) :
    gridDown (h / α) (s / α) = gridDown h s / α := by
  unfold gridDown
  rw [div_div_div_cancel_right₀ hα.ne']
  ring

/-- The ratios do not change when time is rescaled. -/
lemma ratios_div {B : ℝ → ℝ} {t₀ a b R α : ℝ} (hB : Ratios B t₀ a b R) (hα : 0 < α)
    (hα1 : α ≤ 1) : Ratios (fun s => B (α * s)) (t₀ / α) a b R := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hB
  have g {s : ℝ} (h : t₀ / α ≤ s) : t₀ ≤ α * s := by
    rwa [div_le_iff₀ hα, mul_comm] at h
  refine ⟨(one_le_div hα).2 (hα1.trans h1), h2, h3, h4, h5, fun s h => h6 _ (g h),
    fun s hs t ht k => h7 (g hs) (g ht) (mul_le_mul_of_nonneg_left k hα.le), fun s t h k => ?_⟩
  have := h8 _ _ (g h) (mul_le_mul_of_nonneg_left k hα.le)
  rwa [mul_div_mul_left _ _ hα.ne'] at this

/-! ### The ends -/

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- At the grid age i h: from every site of Y there is a walk to the grid site next to it over the
time h / 2 above, and back over the time h / 2 below, and both windows of length 2 h next to this
age are priced. -/
def EndGood (h : ℝ) (M : ℤ) (Y : Finset ℤ) (i : ℤ) (ω : S) : Prop :=
  (∀ x ∈ Y, ∃ cs q, Route (X.N ω) (marks (X.B ω)) (X.physical (i * h)) x
      (Ioc (X.physical (i * h)) (X.physical (i * h) + len X (h / 2))) cs (gridSite M x) q) ∧
    (∀ y ∈ Y, ∃ cs q, Route (X.N ω) (marks (X.B ω)) (X.physical (i * h - h / 2)) (gridSite M y)
      (Ioc (X.physical (i * h - h / 2)) (X.physical (i * h - h / 2) + len X (h / 2))) cs y q) ∧
    Priced X (i * h).toNNReal ((i * h).toNNReal + (2 * h).toNNReal) Y h ω ∧
    Priced X ((i * h).toNNReal - (2 * h).toNNReal) (i * h).toNNReal (Y.image (gridSite M)) h ω

lemma walk_fail (a : Time) {h : ℝ} (hh : 0 < h) (x y : ℤ) (hxy : |(y : ℝ) - x| ≤ h / 4) :
    X.law {ω | ¬ ∃ cs q, Route (X.N ω) (marks (X.B ω)) a x (Ioc a (a + len X (h / 2))) cs y q} ≤
      ENNReal.ofReal (exp (-(h / 16))) := by
  have hl : 0 < len X (h / 2) := Real.toNNReal_pos.2 (div_pos (by linarith) X.pos)
  have e : ((fraction X.α * len X (h / 2) : ℝ≥0) : ℝ) = h / 2 := by
    rw [NNReal.coe_mul, len_coe X (by linarith)]
    exact mul_div_cancel₀ _ X.pos.ne'
  have k := last_fail X.clocks a hl x y (by rw [e]; linarith)
  rw [e, show h / 2 / 8 = h / 16 by ring] at k
  refine (measure_mono ?_).trans k
  rintro ω bad ⟨cs, q, hq, -⟩
  exact bad ⟨cs, q, hq⟩

lemma priced_fail {A B : Time} (Y : Finset ℤ) {h : ℝ} (hh : 1 ≤ h) (hAB : A ≤ B)
    (hB : (B : ℝ) - A ≤ 2 * h) :
    X.law {ω | ¬ Priced X A B Y h ω} ≤ ENNReal.ofReal (3 * Y.card * exp (-(h / 16))) := by
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ((priced_prob X Y hh hAB hB).trans ?_)
  gcongr
  linarith

lemma end_fail {h : ℝ} (hh : 1 ≤ h) {M : ℤ} (hM : 0 < M) (hMh : (M : ℝ) ≤ h / 4) (Y : Finset ℤ)
    (i : ℤ) : X.law {ω | ¬ EndGood X h M Y i ω} ≤
      ENNReal.ofReal (8 * Y.card * exp (-(h / 16))) := by
  have near (x : ℤ) : |((gridSite M x : ℤ) : ℝ) - x| ≤ h / 4 := by
    obtain ⟨n1, n2⟩ := gridSite_near hM x
    have r1 : (0 : ℝ) ≤ x - gridSite M x := by exact_mod_cast n1
    have r2 : (x : ℝ) - gridSite M x < M := by exact_mod_cast n2
    rw [abs_sub_comm, abs_of_nonneg r1]
    linarith
  have walks (a : Time) (f g : ℤ → ℤ) (hfg : ∀ x, |(g x : ℝ) - f x| ≤ h / 4) :
      X.law {ω | ¬ ∀ x ∈ Y, ∃ cs q, Route (X.N ω) (marks (X.B ω)) a (f x)
        (Ioc a (a + len X (h / 2))) cs (g x) q} ≤ ENNReal.ofReal (Y.card * exp (-(h / 16))) := by
    have e : {ω | ¬ ∀ x ∈ Y, ∃ cs q, Route (X.N ω) (marks (X.B ω)) a (f x)
        (Ioc a (a + len X (h / 2))) cs (g x) q} = ⋃ x ∈ Y, {ω | ¬ ∃ cs q, Route (X.N ω)
          (marks (X.B ω)) a (f x) (Ioc a (a + len X (h / 2))) cs (g x) q} := by
      ext ω
      simp
    rw [e, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact union_card _ Y _ _ fun x _ => walk_fail X a (by linarith) _ _ (hfg x)
  have h2 : ((2 * h).toNNReal : ℝ) = 2 * h := Real.coe_toNNReal _ (by linarith)
  have b1 := walks (X.physical (i * h)) id (gridSite M) near
  have b2 := walks (X.physical (i * h - h / 2)) (gridSite M) id fun x => by
    rw [abs_sub_comm]
    exact near x
  have b3 := priced_fail X (A := (i * h).toNNReal) (B := (i * h).toNNReal + (2 * h).toNNReal) Y hh
    le_self_add (by rw [NNReal.coe_add, h2]; linarith)
  have b4 := (priced_fail X (A := (i * h).toNNReal - (2 * h).toNNReal) (B := (i * h).toNNReal)
    (Y.image (gridSite M)) hh tsub_le_self (by
      have : (((i * h).toNNReal : ℝ≥0) : ℝ) ≤
          (((i * h).toNNReal - (2 * h).toNNReal : ℝ≥0) : ℝ) + ((2 * h).toNNReal : ℝ) := by
        exact_mod_cast le_tsub_add
      linarith)).trans (ENNReal.ofReal_le_ofReal (show _ ≤ 3 * (Y.card : ℝ) * exp (-(h / 16)) by
        have : ((Y.image (gridSite M)).card : ℝ) ≤ Y.card := by exact_mod_cast Finset.card_image_le
        gcongr))
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add b1 b2))
    ((measure_union_le _ _).trans (add_le_add b3 b4)))) |>.trans ?_
  · intro ω bad
    by_contra good
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at good
    exact bad ⟨good.1.1, good.1.2, good.2.1, good.2.2⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### From the good events to the joins -/

/-- The velocity of the centring in physical time and physical cost. -/
def pace : ℝ := X.α * (X.speed 0 + X.drift) / X.d

/-- On the good events all pairs are joined. -/
lemma connects_of_good {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R)
    {e D t z ts D' K u C₂ L : ℝ} {J : ℕ} {ω : S} (hn : regular (X.N ω))
    (hD : 1 ≤ D) (hts : 0 < ts) (hC₂ : 16 * ts ≤ C₂) (hC₂t : 2 * t₀ ≤ C₂) (hu : 1 ≤ u)
    (ht : 0 < t) (hfit : ∀ j ≤ J, C₂ * (u + j) ≤ levelLen t j) (h1J : 1 ≤ levelLen t J)
    (hD' : (2 * D + 1) * (8 / 3) + 2 / B t₀ ^ 2 ≤ D') (hK : 0 ≤ K)
    (hL : ∀ I : ℕ, ∑ j ∈ Finset.range I, (2 * levelLen t j / t) ^ a * (u + j) ^ (2 * a)⁻¹ ≤
      L * u ^ (2 * a)⁻¹)
    (gT : ∀ j < J, ∀ τ ∈ topLinksAt (e / X.α) D (t / X.α) z (D * B t ^ 2) (ts / X.α) D'
      (fun s => B (X.α * s)) u j, linkOK (X.N ω) (marks (X.B ω)) (pace X) (K / X.d) (2 * a)⁻¹
        (12 * (u + j)) (fun s => B (X.α * s)) τ)
    (gB : ∀ j < J, ∀ τ ∈ botLinksAt (e / X.α) D (t / X.α) z (D * B t ^ 2) (ts / X.α) D'
      (fun s => B (X.α * s)) u j, linkOK (X.N ω) (marks (X.B ω)) (pace X) (K / X.d) (2 * a)⁻¹
        (12 * (u + j)) (fun s => B (X.α * s)) τ)
    (gC : ∀ τ ∈ centralLinksAt (e / X.α) D (t / X.α) z (D * B t ^ 2) (ts / X.α) D'
      (fun s => B (X.α * s)) u, linkOK (X.N ω) (marks (X.B ω)) (pace X) (K / X.d) (2 * a)⁻¹ u
        (fun s => B (X.α * s)) τ)
    (gE : ∀ i ∈ timeBoxAt e D t (levelLen t J),
      EndGood X (levelLen t J) (mesh B t J) (endSites z (D * B t ^ 2)) i ω)
    {s r : ℝ} {x y : ℤ} (he : 0 ≤ e) (hes : e ≤ s) (hr : r ≤ e + D * t)
    (h1 : t / 2 ≤ r - s) (h2 : r - s ≤ 2 * t) (hx : |(x : ℝ) - z| ≤ D * B t ^ 2)
    (hy : |(y : ℝ) - z| ≤ D * B t ^ 2) :
    Connects X s r x y ((2 * K * R * 12 ^ (2 * a)⁻¹ * L + 2 * K) * B t * u ^ max (2 * a)⁻¹ 1 +
      165 * levelLen t J) ω := by
  have hα : 0 < (X.α : ℝ) := X.pos
  have hα1 : (X.α : ℝ) ≤ 1 := X.α.2.2
  have hd := X.d_pos
  have hs : 0 ≤ s := he.trans hes
  have hr0 : 0 ≤ r := by linarith
  have cs' : ((X.physical s : Time) : ℝ) = s / X.α := Real.coe_toNNReal _ (div_nonneg hs hα.le)
  have cr' : ((X.physical r : Time) : ℝ) = r / X.α := Real.coe_toNNReal _ (div_nonneg hr0 hα.le)
  have eB : B (X.α * (t / X.α)) = B t := by rw [mul_div_cancel₀ _ hα.ne']
  have eB0 : B (X.α * (t₀ / X.α)) = B t₀ := by rw [mul_div_cancel₀ _ hα.ne']
  have eM : mesh (fun s => B (X.α * s)) (t / X.α) J = mesh B t J := by
    unfold Ring.Join.mesh
    simp only []
    rw [levelLen_div, mul_div_cancel₀ _ hα.ne']
  have dv {p q : ℝ} (h : p ≤ q) : p / X.α ≤ q / X.α := div_le_div_of_nonneg_right h hα.le
  have mid := middle_of_good (ratios_div hR hα hα1) (o := e / X.α) (v := pace X) (D := D)
    (t := t / X.α) (z := z) (ts := ts / X.α) (D' := D') (K := K / X.d) (u := u) (C₂ := C₂ / X.α)
    (L := L) (J := J) (n := X.N ω) (m := marks (X.B ω)) hD (div_pos hts hα)
    (by rw [← mul_div_assoc]; exact dv hC₂) (by rw [← mul_div_assoc]; exact dv hC₂t) hu
    (div_pos ht hα)
    (fun j hj => by rw [levelLen_div, div_mul_eq_mul_div]; exact dv (hfit j hj))
    (by simp only [eB0]; exact hD') (div_nonneg hK hd.le)
    (fun I => by
      simp only [levelLen_div, ← mul_div_assoc, div_div_div_cancel_right₀ hα.ne']
      exact hL I)
    (by simp only [eB]; exact gT) (by simp only [eB]; exact gB) (by simp only [eB]; exact gC)
    (s := X.physical s) (r := X.physical r) (x := x) (y := y) (div_nonneg he hα.le)
    (by rw [cs']; exact dv hes) (by rw [cr', ← mul_div_assoc, ← add_div]; exact dv hr)
    (by rw [cs', cr', ← sub_div, div_right_comm]; exact dv h1)
    (by rw [cs', cr', ← sub_div, ← mul_div_assoc]; exact dv h2)
    (by simp only [eB]; exact hx) (by simp only [eB]; exact hy)
  rw [eM, cs', cr', levelLen_div, gridUp_div hα, gridDown_div hα] at mid
  simp only [eB] at mid
  set h := levelLen t J
  have hh : 0 < h := by linarith
  have hlen : h ≤ t / 32 := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have u1 := gridUp_bounds hh hs
  have u2 := gridDown_bounds (b := r) hh
  have hgap := central_gap ht hs h1 h2
  have g12 := (up_le ht hs J).trans (le_trans (by linarith) (down_le (b := r) ht J))
  change gridUp h s ≤ gridDown h r at g12
  obtain ⟨idT, eqT⟩ := down_index_at (o := e) (D := D) (t := t) hh (by linarith) hr
  obtain ⟨idB, eqB⟩ := up_index_at (o := e) (D := D) (t := t) hh hs hes (by linarith)
  obtain ⟨wT, -, pT, -⟩ := gE _ idT
  obtain ⟨-, wB, -, pB⟩ := gE _ idB
  rw [← eqT] at wT pT
  rw [← eqB] at wB pB
  have hg1 : 0 ≤ gridUp h s := by linarith
  have hg2 : 0 ≤ gridDown h r := by linarith
  have step {p : ℝ} (hp : 0 ≤ p) : X.physical p + len X (h / 2) = X.physical (p + h / 2) := by
    rw [len, Diagram.physical, Diagram.physical, add_div,
      Real.toNNReal_add (div_nonneg hp hα.le) (div_nonneg (by linarith) hα.le)]
  have link : Linked X (gridUp h s) (gridDown h r - gridUp h s) (gridSite (mesh B t J) x)
      (gridSite (mesh B t J) y)
      ((2 * K * R * 12 ^ (2 * a)⁻¹ * L + 2 * K) * B t * u ^ max (2 * a)⁻¹ 1) ω := by
    obtain ⟨cs, q, m1, m2⟩ := mid
    refine ⟨cs, q, by rw [add_sub_cancel]; exact m1, ?_⟩
    rw [Real.coe_toNNReal _ (div_nonneg hg1 hα.le),
      Real.coe_toNNReal _ (div_nonneg hg2 hα.le)] at m2
    have m3 := mul_le_mul_of_nonneg_left m2 hd.le
    have e1 : X.d * (pace X * (gridDown h r / X.α - gridUp h s / X.α) - q) =
        (gridDown h r - gridUp h s) * X.speed 0 -
          (X.d * q - X.drift * (gridDown h r - gridUp h s)) := by
      unfold pace
      field_simp
      ring
    have e2 : X.d * ((2 * (K / X.d) * R * 12 ^ (2 * a)⁻¹ * L + 2 * (K / X.d)) * B t *
        u ^ max (2 * a)⁻¹ 1) =
          (2 * K * R * 12 ^ (2 * a)⁻¹ * L + 2 * K) * B t * u ^ max (2 * a)⁻¹ 1 := by
      field_simp
    rwa [e1, e2] at m3
  have c2h : ((2 * h).toNNReal : ℝ) = 2 * h := Real.coe_toNNReal _ (by linarith)
  have c1 : ((gridUp h s).toNNReal : ℝ) = gridUp h s := Real.coe_toNNReal _ hg1
  have c2 : ((gridDown h r).toNNReal : ℝ) = gridDown h r := Real.coe_toNNReal _ hg2
  have low1 : (((gridUp h s).toNNReal - (2 * h).toNNReal : ℝ≥0) : ℝ) ≤ s := by
    rw [NNReal.coe_sub_def, c1, c2h]
    exact max_le (by linarith) hs
  have low2 : gridUp h s - (((gridUp h s).toNNReal - (2 * h).toNNReal : ℝ≥0) : ℝ) ≤ 2 * h := by
    rw [NNReal.coe_sub_def, c1, c2h]
    linarith [le_max_left (gridUp h s - 2 * h) 0]
  refine connects_ends (a' := gridUp h s - h / 2) (b' := gridDown h r + h / 2) hn h1J hs
    (by linarith) (by linarith) g12 (by linarith) (by linarith) c1 c2 low1
    (by rw [NNReal.coe_add, c2, c2h]; linarith) low2 (by rw [NNReal.coe_add, c2, c2h]; linarith)
    pB pT (endSites_mem hx) (Finset.mem_image_of_mem _ (endSites_mem hy)) ?_ link ?_
  · have := wT x (endSites_mem hx)
    rwa [step hg2] at this
  · have := wB y (endSites_mem hy)
    rwa [step (by linarith), sub_add_cancel] at this

end TetrominoDeposition.Mix.Joins
