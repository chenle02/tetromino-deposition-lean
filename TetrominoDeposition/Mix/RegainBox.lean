/-
Le Chen. L:mix-n-55, Step 3: if no connection between two sites gains, then no path in a box
gains. The joins of L:mix-a35 on many small boxes extend a path to a grid of times and sites,
at a small cost. The number of boxes grows like a power of the mesh, so the joins cost a power
of its logarithm, which the scale at the mesh beats. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RegainRare
public import TetrominoDeposition.Mix.RepeatNumbers
public import TetrominoDeposition.Shells.GainBox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Regain

open Graphical (Time Route regular ring)
open Ages (Diagram)
open Shells Shells.GainLinks Shells.GainLaw Shells.GainBox
open Shells.Diameter (panel)
open Repeated

universe v

/-- A path in the middle half of the slab, extended to the grid of times and sites. -/
lemma to_grid {Y : Cell.AxisZ} (hY : Cutting Y) {v a T g A R q Wg WT : ℝ} {y : ℤ}
    (hg0 : 0 < g) (hgT : 8 * g ≤ T) (hWg : 1 ≤ Wg) (hratio : A * WT ≤ R * Wg)
    (join : ∀ c d, IsLayer none c → IsLayer none d → a ≤ time c → time d ≤ a + T →
      g ≤ time d - time c → time d - time c ≤ 2 * g →
      ∀ i j : ℤ, |(j:ℝ) - i| ≤ 2 * Wg → min |(i:ℝ) - y| |(j:ℝ) - y| ≤ A * WT →
        ∃ p, Endpoints Y none c d i j p ∧ p.cost v ≤ q)
    {p : History} (hp : p.Valid Y none) (ha : a + T/4 ≤ time p.first)
    (hb : time p.last ≤ a + 3 * T/4)
    (hi : |(p.start:ℝ) - y| ≤ A * WT) (hj : |(p.finish:ℝ) - y| ≤ A * WT) :
    ∃ (n₁ n₂ : ℕ) (k₁ k₂ : ℤ), n₁ ≤ ⌈T/g⌉₊ ∧ n₂ ≤ ⌈T/g⌉₊ + 2 ∧ |(k₁:ℝ)| ≤ R + 1 ∧
      |(k₂:ℝ)| ≤ R + 1 ∧ 0 < (n₂:ℝ) * g - n₁ * g ∧ (n₂:ℝ) * g - n₁ * g ≤ T ∧
      ∃ w, panel (a + n₁ * g) (n₂ * g - n₁ * g) Y w ∧ w.start = y + k₁ * ⌈Wg⌉ ∧
        w.finish = y + k₂ * ⌈Wg⌉ ∧ w.cost v ≤ p.cost v + 2 * q := by
  have hd : time p.first ≤ time p.last := Shells.Repeat.time_mono hp.2.2.1
  let α := (time p.first - a) / g
  let β := (time p.last - a) / g
  have hα : α * g = time p.first - a := div_mul_cancel₀ _ hg0.ne'
  have hβ : β * g = time p.last - a := div_mul_cancel₀ _ hg0.ne'
  have hα2 : 2 ≤ α := (le_div_iff₀ hg0).mpr (by linarith)
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) hg0.le
  have hn2 : 2 ≤ ⌊α⌋₊ := Nat.le_floor (by exact_mod_cast hα2)
  have f1 := mul_le_mul_of_nonneg_right (Nat.floor_le (show 0 ≤ α by linarith)) hg0.le
  have f2 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one α) hg0
  have f3' := Nat.floor_le hβ0
  have f3 := mul_le_mul_of_nonneg_right f3' hg0.le
  have f4 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one β) hg0
  obtain ⟨n₁, hn₁, e₁⟩ : ∃ n₁ : ℕ, n₁ + 1 = ⌊α⌋₊ ∧ (n₁:ℝ) * g = ⌊α⌋₊ * g - g := by
    refine ⟨⌊α⌋₊ - 1, by omega, ?_⟩
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e₂ : ((⌊β⌋₊ + 2 : ℕ) : ℝ) * g = ⌊β⌋₊ * g + 2 * g := by push_cast; ring
  have u₅ : 0 ≤ (n₁:ℝ) * g := by positivity
  have hβT : ⌊β⌋₊ ≤ ⌈T/g⌉₊ := by
    exact_mod_cast f3'.trans ((div_le_div_of_nonneg_right
      (show time p.last - a ≤ T by linarith) hg0.le).trans (Nat.le_ceil _))
  have hαβ : ⌊α⌋₊ ≤ ⌊β⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hg0.le)
  have f5 : (⌊α⌋₊:ℝ) * g ≤ ⌊β⌋₊ * g :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hαβ) hg0.le
  obtain ⟨k₁, hk₁, hi'⟩ := site_near hWg (hi.trans hratio)
  obtain ⟨k₂, hk₂, hj'⟩ := site_near hWg (hj.trans hratio)
  obtain ⟨p₁, ⟨h1, h2, h3⟩, h4⟩ := join (Shells.before (a + n₁ * g)) p.first (.inl rfl) hp.1
    (show a ≤ a + n₁ * g by linarith) (by linarith)
    (show g ≤ time p.first - (a + n₁ * g) by linarith)
    (show time p.first - (a + n₁ * g) ≤ 2 * g by linarith) _ p.start hi'
    ((min_le_right _ _).trans hi)
  obtain ⟨p₂, ⟨h5, h6, h7⟩, h8⟩ := join p.last (Shells.before (a + (⌊β⌋₊ + 2 : ℕ) * g)) hp.2.1
    (.inl rfl) (by linarith) (show a + (⌊β⌋₊ + 2 : ℕ) * g ≤ a + T by linarith)
    (show g ≤ a + (⌊β⌋₊ + 2 : ℕ) * g - time p.last by linarith)
    (show a + (⌊β⌋₊ + 2 : ℕ) * g - time p.last ≤ 2 * g by linarith) p.finish _
    (by rw [abs_sub_comm]; exact hj') ((min_le_left _ _).trans hj)
  obtain ⟨w₁, w₂⟩ := Diameter.splice_two hY h1 ⟨hp, rfl, rfl⟩ h3
  obtain ⟨w₃, w₄⟩ := Diameter.splice_two hY w₁ h5 (w₂.trans h6.symm)
  refine ⟨n₁, ⌊β⌋₊ + 2, k₁, k₂, by omega, by omega, hk₁, hk₂, by linarith, by linarith,
    (p₁.join p).join p₂, ?_, h2, w₄.trans h7, ?_⟩
  · unfold panel
    rw [show a + n₁ * g + ((⌊β⌋₊ + 2 : ℕ) * g - n₁ * g) = a + (⌊β⌋₊ + 2 : ℕ) * g by ring]
    exact w₃
  · rw [Variables.cost_join _ (w₁.2.2.trans h5.2.1.symm), Variables.cost_join _ h1.2.2]
    linarith

/-- The mesh. The logarithmic cost of the joins loses against the scale at the mesh. -/
lemma mesh_number {a J G M θ ρ : ℝ} (ha : 0 < a) (hJ : 0 < J) (hG : 0 < G) (hM : 0 < M)
    (hθ : 0 < θ) (hρ : 0 < ρ) (k : ℕ) : ∃ x u : ℝ, 8 ≤ x ∧ 1 ≤ u ∧
      M * x ^ 2 * (J * Real.exp (-u)) ≤ θ ∧ G * u ^ k ≤ ρ * x ^ a := by
  let u₀ := 1 + M * J / θ
  have hu₀ : 1 ≤ u₀ := le_add_of_nonneg_right (by positivity)
  obtain ⟨E, hE, hlog⟩ := logSize_power hu₀ zero_le_one (half_pos ha) k
  obtain ⟨x, hx, h8⟩ := ((power_wins (a := a / 2) (b := a) (G := G * E) (by linarith) hρ).and
    (eventually_ge_atTop 8)).exists
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log (2 + 1 * x) := Real.log_nonneg (by linarith)
  refine ⟨x, logSize u₀ 1 x, h8, by unfold logSize; linarith, ?_, ?_⟩
  · have h1 : Real.exp (-logSize u₀ 1 x) = Real.exp (-u₀) * ((2 + 1 * x) ^ 2)⁻¹ := by
      rw [logSize, neg_add, Real.exp_add]
      congr 1
      rw [Real.exp_neg]
      congr 1
      rw [show 2 * Real.log (2 + 1 * x) = ((2:ℕ):ℝ) * Real.log (2 + 1 * x) by norm_num,
        Real.exp_natCast_mul, Real.exp_log (by linarith)]
    have h2 : ((2 + 1 * x) ^ 2)⁻¹ ≤ (x ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hx0.le (by linarith) 2)
    have h3 : M * J * Real.exp (-u₀) ≤ θ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have h4 : M * J / θ ≤ Real.exp u₀ := by
        have := Real.add_one_le_exp u₀
        simp only [u₀] at this ⊢
        linarith
      rwa [div_le_iff₀' hθ] at h4
    calc M * x ^ 2 * (J * Real.exp (-logSize u₀ 1 x))
        = M * J * Real.exp (-u₀) * (x ^ 2 * ((2 + 1 * x) ^ 2)⁻¹) := by rw [h1]; ring
      _ ≤ M * J * Real.exp (-u₀) * (x ^ 2 * (x ^ 2)⁻¹) := by gcongr
      _ = M * J * Real.exp (-u₀) := by rw [mul_inv_cancel₀ (by positivity), mul_one]
      _ ≤ θ := h3
  · calc G * logSize u₀ 1 x ^ k ≤ G * (E * x ^ (a / 2)) :=
          mul_le_mul_of_nonneg_left (hlog x (by linarith)).2 hG.le
      _ = G * E * x ^ (a / 2) := by ring
      _ ≤ _ := hx

/-- Every two nearby sites are joined over every time of one to two meshes, at a cost of at most
ρ B. The window has the ages E to E + T. -/
def MeshJoins {S : Type v} [MeasurableSpace S] (X : Diagram S) (E T B x A G ρ : ℝ) (y : ℤ)
    (Y : Cell.AxisZ) : Prop :=
  ∀ c d, IsLayer none c → IsLayer none d → -(X.physical (E + T) : ℝ) ≤ time c →
    time d ≤ -(X.physical (E + T) : ℝ) + T / X.α → T / x / X.α ≤ time d - time c →
    time d - time c ≤ 2 * (T / x / X.α) → ∀ i j : ℤ, |(j:ℝ) - i| ≤ 2 * G ^ 2 →
      min |(i:ℝ) - y| |(j:ℝ) - y| ≤ A * B ^ 2 →
        ∃ p, Endpoints Y none c d i j p ∧ p.cost (launchSpeed X) ≤ ρ * B / X.d

theorem mesh_joins (hscale : UniformScale.{v}) (hratio : UniformPowerRatio.{v})
    (hjoin : UniformJoins.{v}) {A ρ θ : ℝ} (hA : 0 < A) (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ x T₁ : ℝ, 8 ≤ x ∧ 1 ≤ T₁ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T B : ℝ),
      T₁ ≤ T → IsScale X T B → ∃ G : ℝ, 1 ≤ G ∧ B ^ 2 ≤ x * G ^ 2 ∧ ∀ (E : ℝ) (y : ℤ), 0 ≤ E →
        (X.law.prod X.law).real {w | ¬ MeshJoins X E T B x A G ρ y (copies X w)} ≤ θ := by
  classical
  obtain ⟨_, _, s₀, -, -, hs₀, hscale⟩ := hscale
  obtain ⟨a, b, R, t₀, ha, -, -, hR, ht₀, hratio⟩ := hratio
  obtain ⟨k, -, hjoin⟩ := hjoin
  obtain ⟨J, hJ, hjoin⟩ := hjoin 4 (by norm_num)
  have hR0 : 0 < R := by linarith
  have hJ0 : 0 < J := by linarith
  let M := 2 * (2 * A + 11)
  have hM : 0 < M := by positivity
  obtain ⟨x, u, hx, hu, hnum, hcost⟩ := mesh_number ha hJ0 (mul_pos hJ0 hR0) hM hθ (half_pos hρ) k
  have hx0 : 0 < x := by linarith
  refine ⟨x, x * max (max s₀ t₀) (J * u ^ k), hx, ?_, ?_⟩
  · have h1 : 1 ≤ max (max s₀ t₀) (J * u ^ k) :=
      hs₀.trans ((le_max_left _ _).trans (le_max_left _ _))
    nlinarith
  intro S _ X T B hT hB
  let g := T / x
  have hg : max (max s₀ t₀) (J * u ^ k) ≤ g := (le_div_iff₀' hx0).2 hT
  have g₁ : s₀ ≤ g := ((le_max_left _ _).trans (le_max_left _ _)).trans hg
  have g₂ : t₀ ≤ g := ((le_max_right _ _).trans (le_max_left _ _)).trans hg
  have g₃ : J * u ^ k ≤ g := (le_max_right _ _).trans hg
  have hg0 : 0 < g := by linarith
  have hT0 : T = x * g := by simp only [g]; field_simp
  have hgT : g ≤ T := by rw [hT0]; nlinarith
  obtain ⟨G, hG, -⟩ := (hscale S X g g₁).1
  have hG0 : 0 < G := by linarith [hG.1]
  have hG2 : 1 ≤ G ^ 2 := one_le_pow₀ hG.1
  have hB0 : 0 < B := by linarith [hB.1]
  obtain ⟨r₁, -, r₂⟩ := hratio S X g T G B g₂ hgT hG hB
  have eT : T / g = x := by rw [hT0]; field_simp
  rw [eT] at r₁ r₂
  have hBG : B ^ 2 ≤ x * G ^ 2 := by
    have h1 := (div_le_iff₀ hG0).1 r₂
    calc B ^ 2 ≤ (Real.sqrt x * G) ^ 2 := pow_le_pow_left₀ hB0.le h1 2
      _ = x * G ^ 2 := by rw [mul_pow, Real.sq_sqrt hx0.le]
  have hGB : G * x ^ a ≤ R * B := by
    rw [div_le_div_iff₀ hR0 hG0] at r₁
    linarith
  refine ⟨G, hG.1, hBG, fun E y hE => ?_⟩
  have hα := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.2 hα
  let I : Finset (ℕ × ℤ) := Finset.range (⌈x⌉₊) ×ˢ
    Finset.Icc (-⌈A * x + 3⌉) ⌈A * x + 3⌉
  let c : ℤ → ℤ := fun m => y + m * ⌈G ^ 2⌉
  let Bad : ℕ × ℤ → Set S := fun i =>
    (joinsNear X (E + i.1 * g) g G 4 (J * G * u ^ k) (c i.2))ᶜ
  have hbad : ∀ i, X.law.real (Bad i) ≤ J * Real.exp (-u) := fun i =>
    hjoin S X g G u _ _ hu g₃ hG (by positivity)
  have hcard : (I.card:ℝ) ≤ M * x ^ 2 := by
    have h0 : 0 ≤ ⌈A * x + 3⌉ := Int.ceil_nonneg (by positivity)
    have h1 : (I.card:ℝ) = ⌈x⌉₊ * (2 * ⌈A * x + 3⌉ + 1) := by
      rw [Finset.card_product, Finset.card_range, Int.card_Icc, Nat.cast_mul]
      congr 1
      have h2 : ((⌈A * x + 3⌉ + 1 - -⌈A * x + 3⌉).toNat : ℤ) = 2 * ⌈A * x + 3⌉ + 1 := by omega
      exact_mod_cast h2
    have h2 := (Nat.ceil_lt_add_one hx0.le).le
    have h3 := (Int.ceil_lt_add_one (A * x + 3)).le
    have h4 : (⌈x⌉₊:ℝ) ≤ 2 * x := by linarith
    have h5 : 2 * (⌈A * x + 3⌉:ℝ) + 1 ≤ (2 * A + 11) * x := by nlinarith
    rw [h1]
    have h6 : (0:ℝ) ≤ ⌈A * x + 3⌉ := by exact_mod_cast h0
    calc _ ≤ 2 * x * ((2 * A + 11) * x) := mul_le_mul h4 h5 (by positivity) (by positivity)
      _ = M * x ^ 2 := by simp only [M]; ring
  have hU : X.law.real (⋃ i ∈ I, Bad i) ≤ θ := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => hbad i).trans ?_)
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans hnum
  rw [← copy_real X] at hU
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hU
  filter_upwards [copies_axis X, Measure.quasiMeasurePreserving_snd (μ := X.law) |>.ae
    (regular_all X)] with w hw hn hmesh
  by_contra hcon
  have hgood : ∀ i ∈ I, w.2 ∈ joinsNear X (E + i.1 * g) g G 4 (J * G * u ^ k) (c i.2) := by
    intro i hi
    by_contra h
    exact hcon (mem_biUnion hi h)
  refine hmesh fun l l' hl hl' t₁ t₂ t₃ t₄ i j hij hmin => ?_
  have hTα : 0 ≤ E + T := by rw [hT0]; positivity
  rw [physical_coe hTα] at t₁ t₂
  have t₅ : time l' ≤ -(E / X.α) := by
    refine t₂.trans (le_of_eq ?_); ring
  -- the box of the later end
  let r := X.α * -time l' - E
  have hr : E + r = X.α * -time l' := by simp only [r]; ring
  have hr0 : 0 ≤ r := by
    have := mul_le_mul_of_nonneg_left t₅ hα.le
    have e : X.α * -(E / X.α) = -E := by field_simp
    simp only [r]; linarith
  have hrT : r ≤ T := by
    have h1 : -time l' ≤ (E + T) / X.α := by
      have : 0 ≤ T / x / X.α := by positivity
      linarith
    have := (le_div_iff₀' hα).1 h1
    simp only [r]; linarith
  have hrT' : r < x * g := by
    have h1 : -time l' + g / X.α ≤ (E + T) / X.α := by
      change g / X.α ≤ _ at t₃; linarith
    have h2 := (le_div_iff₀' hα).1 h1
    have e : X.α * (g / X.α) = g := by field_simp
    rw [mul_add, e, ← hr] at h2
    rw [← hT0]; linarith
  let m := ⌊r / g⌋₊
  have m₁ : (m:ℝ) * g ≤ r := (le_div_iff₀ hg0).1 (Nat.floor_le (div_nonneg hr0 hg0.le))
  have m₂ : r < (m + 1) * g := (div_lt_iff₀ hg0).1 (Nat.lt_floor_add_one _)
  have m₃ : m < ⌈x⌉₊ := by
    refine Nat.lt_ceil.2 (lt_of_le_of_lt (Nat.floor_le (div_nonneg hr0 hg0.le)) ?_)
    exact (div_lt_iff₀ hg0).2 hrT'
  -- the box of the sites
  have hWT : A * B ^ 2 ≤ A * x * G ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hBG hA.le
  have hiy : |(i:ℝ) - y| ≤ (A * x + 2) * G ^ 2 := by
    rcases min_le_iff.1 hmin with h | h
    · linarith
    · have := abs_sub_le (i:ℝ) j y
      rw [abs_sub_comm (i:ℝ) j] at this
      linarith
  obtain ⟨n, hn₁, hn₂⟩ := site_near hG2 hiy
  have hnI : (m, n) ∈ I := by
    refine Finset.mem_product.2 ⟨Finset.mem_range.2 m₃, ?_⟩
    have : ((|n| : ℤ) : ℝ) ≤ ⌈A * x + 3⌉ := by
      rw [Int.cast_abs]
      exact (hn₁.trans (by linarith)).trans (Int.le_ceil (A * x + 3))
    exact Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast this))
  have hjn : |(j:ℝ) - (y + n * ⌈G ^ 2⌉ : ℤ)| ≤ 4 * G ^ 2 := by
    have := abs_sub_le (j:ℝ) i (y + n * ⌈G ^ 2⌉ : ℤ)
    linarith
  have key := join_layers (X := X) (ω := w.2) (u := Cell.stored X.N X.B w.1) (t := g)
    (ξ := ρ * B / 2) hn hw hl hl' (hgood _ hnI) (by positivity) hg0
    (by
      have h1 : (E + m * g) / X.α ≤ -time l' := by
        rw [div_le_iff₀' hα, ← hr]; linarith
      change time l' ≤ -((E + m * g) / X.α)
      linarith)
    (by
      have h1 : -time l ≤ -time l' + 2 * (g / X.α) := by
        change _ ≤ 2 * (g / X.α) at t₄; linarith
      have h2 : -time l' + 2 * (g / X.α) = (E + r + 2 * g) / X.α := by
        rw [hr]; field_simp
      have h3 : (E + r + 2 * g) / X.α ≤ (E + m * g + 4 * g) / X.α :=
        div_le_div_of_nonneg_right (by linarith) hα.le
      change -((E + m * g + 4 * g) / X.α) ≤ time l
      linarith)
    t₃ (by rw [mul_div_assoc]; exact t₄) (hn₂.trans (by linarith)) hjn (by positivity)
  obtain ⟨p, hp, hpc⟩ := key
  refine ⟨p, hp, (le_div_iff₀' hd).2 (hpc.trans ?_)⟩
  -- the cost
  have h1 : J * G * u ^ k * x ^ a ≤ ρ / 2 * B * x ^ a := by
    calc J * G * u ^ k * x ^ a = J * u ^ k * (G * x ^ a) := by ring
      _ ≤ J * u ^ k * (R * B) := mul_le_mul_of_nonneg_left hGB (by positivity)
      _ = J * R * u ^ k * B := by ring
      _ ≤ ρ / 2 * x ^ a * B := mul_le_mul_of_nonneg_right hcost hB0.le
      _ = _ := by ring
  have h2 := le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hx0 a)
  linarith

/-- Every path in the middle half of the window of the ages E to E + T, with ends near y, costs at
least -r. -/
def Costly {S : Type v} [MeasurableSpace S] (X : Diagram S) (E T B A r : ℝ) (y : ℤ)
    (Y : Cell.AxisZ) : Prop :=
  ∀ p : History, p.Valid Y none → -(X.physical (E + T) : ℝ) + T / X.α / 4 ≤ time p.first →
    time p.last ≤ -(X.physical (E + T) : ℝ) + 3 * (T / X.α) / 4 →
    |(p.start:ℝ) - y| ≤ A * B ^ 2 → |(p.finish:ℝ) - y| ≤ A * B ^ 2 → -r ≤ p.cost (launchSpeed X)

/-- **Step 3.** Without a connection that gains, no path in the box gains. -/
theorem no_gain (hscale : UniformScale.{v}) (hratio : UniformPowerRatio.{v})
    (hjoin : UniformJoins.{v}) {A κ θ : ℝ} (hA : 0 < A) (hκ : 0 < κ) (hθ : 0 < θ) :
    ∃ ζ T₁ : ℝ, 0 < ζ ∧ 1 ≤ T₁ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T B : ℝ),
      T₁ ≤ T → IsScale X T B →
      (∀ l, 0 < l → l ≤ T / X.α → ∀ b i j,
        odds (filmMeasure X) b l (launchSpeed X) (-(κ * B / X.d)) {i} {j} < ζ) →
      ∀ (E : ℝ) (y : ℤ), 0 ≤ E →
        (X.law.prod X.law).real
          {w | ¬ Costly X E T B A (2 * (κ * B / X.d)) y (copies X w)} ≤ θ := by
  classical
  obtain ⟨x, T₁, hx, hT₁, hmesh⟩ := mesh_joins hscale hratio hjoin hA (half_pos hκ) (half_pos hθ)
  have hx0 : 0 < x := by linarith
  let N := ⌈x⌉₊ + 3
  let M := ⌈A * x + 1⌉
  let I := (Finset.range N ×ˢ Finset.range N) ×ˢ (Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M)
  let ζ := θ / (2 * (I.card + 1))
  have hζ : 0 < ζ := by positivity
  refine ⟨ζ, T₁, hζ, hT₁, ?_⟩
  intro S _ X T B hT hB none E y hE
  obtain ⟨G, hG, hBG, hmesh⟩ := hmesh S X T B hT hB
  have hα := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.2 hα
  have hT0 : 0 < T := by linarith
  have hB0 : 0 < B := by linarith [hB.1]
  let T' := T / X.α
  let g := T / x / X.α
  have hg0 : 0 < g := by positivity
  have hTg : T' / g = x := by simp only [T', g]; field_simp
  have hgT : 8 * g ≤ T' := by
    have h := hx
    rw [← hTg] at h
    exact (le_div_iff₀ hg0).1 h
  let a : ℝ := -(X.physical (E + T) : ℝ)
  let c : ℤ → ℤ := fun k => y + k * ⌈G ^ 2⌉
  let len : ℕ × ℕ → ℝ := fun j => (j.2:ℝ) * g - j.1 * g
  let F : (ℕ × ℕ) × (ℤ × ℤ) → Set Cell.AxisZ := fun i =>
    if 0 < len i.1 ∧ len i.1 ≤ T' then
      (links_read (a + i.1.1 * g) (len i.1) (launchSpeed X) (-(κ * B / X.d)) {c i.2.1} {c i.2.2}
        univ).choose
    else ∅
  have hF : ∀ i, (X.law.prod X.law).real (copies X ⁻¹' F i) ≤ ζ := by
    intro i
    simp only [F]
    split
    · rename_i h
      have h1 := (none _ h.1 h.2 (a + i.1.1 * g) (c i.2.1) (c i.2.2)).le
      unfold odds filmMeasure at h1
      rwa [map_measureReal_apply (copies_meas X) (odds_reads _ _ _ _ _ _).1] at h1
    · simpa using hζ.le
  have hall : (X.law.prod X.law).real
      ({w | ¬ MeshJoins X E T B x A G (κ / 2) y (copies X w)} ∪ ⋃ i ∈ I, copies X ⁻¹' F i) ≤ θ := by
    refine (measureReal_union_le _ _).trans ?_
    have h1 := hmesh E y hE
    have h2 : (X.law.prod X.law).real (⋃ i ∈ I, copies X ⁻¹' F i) ≤ θ / 2 := by
      refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _
        fun i _ => hF i).trans ?_)
      rw [nsmul_eq_mul]
      simp only [ζ]
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    linarith
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hall
  filter_upwards [copies_axis X] with w hw hlow
  by_contra hcon
  have hcon' : w ∉ ({w | ¬ MeshJoins X E T B x A G (κ / 2) y (copies X w)} ∪
      ⋃ i ∈ I, copies X ⁻¹' F i) := hcon
  rw [mem_union, not_or] at hcon'
  obtain ⟨hcc, hno⟩ := hcon'
  have join := not_not.mp hcc
  apply hlow
  intro p hp ha hb hi hj
  by_contra! hpc
  obtain ⟨n₁, n₂, k₁, k₂, m₁, m₂, m₃, m₄, hl1, hl2, q, hq, h1, h2, h3⟩ :=
    to_grid (cuttingPlanarity _ hw).1 (R := A * x) (T := T') hg0 hgT (one_le_pow₀ hG)
      ((mul_le_mul_of_nonneg_left hBG hA.le).trans_eq (by ring)) join hp ha hb hi hj
  rw [hTg] at m₁ m₂
  have hin : ∀ k : ℤ, |(k:ℝ)| ≤ A * x + 1 → k ∈ Finset.Icc (-M) M := by
    intro k hk
    have : ((|k| : ℤ) : ℝ) ≤ M := by rw [Int.cast_abs]; exact hk.trans (Int.le_ceil _)
    exact Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast this))
  apply hno
  refine mem_iUnion₂.mpr ⟨((n₁, n₂), (k₁, k₂)), ?_, ?_⟩
  · refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩,
      Finset.mem_product.mpr ⟨hin _ m₃, hin _ m₄⟩⟩ <;> simp only [N] <;> omega
  · change copies X w ∈ F _
    simp only [F, len]
    rw [ite_eq_left ⟨hl1, hl2⟩]
    refine ((odds_reads _ _ _ _ _ _).2 _ hw).mpr ?_
    rintro i rfl j rfl
    refine ⟨q, ⟨hq, fun _ _ => mem_univ _⟩, h1, h2, ?_⟩
    have e : 2 * (κ / 2 * B / X.d) = κ * B / X.d := by ring
    linarith

end TetrominoDeposition.Mix.Regain
