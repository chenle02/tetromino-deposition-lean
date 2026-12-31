/-
Le Chen. L:mix-a46, the gain, from L:mix-n-55. In the outer quarters all sites are joined to
one site near the centre. In the middle half the path returns to this site with a large gain.
No cheap path leaves a wide box. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.LossProof
public import TetrominoDeposition.Mix.GainTests

public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix

open Graphical (Counts Time regular ring)
open Ages (Diagram)
open Ring.Confined (traceLine)

universe v

section OneDiagram

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

lemma cost_add (t t' : ℝ) (q q' : ℤ) :
    pathCost X (t + t') (q + q') = pathCost X t q + pathCost X t' q' := by
  simp only [pathCost]
  push_cast
  ring

/-- Connections of all pairs over (e, e+t] pass the test, up to a null set. -/
lemma connects_link {e t K : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t) {I₁ I₂ : Set ℤ} {E : Set S}
    (hE : ∀ ω ∈ E, ∀ x ∈ I₁, ∀ y ∈ I₂, Connects X e (e + t) x y K ω) :
    ∀ᵐ ω ∂X.law, ω ∈ E → Cell.fieldOf (X.N ω) (X.B ω) ∈
      linkTest (X.physical e) (X.physical t) I₁ I₂ univ fun q => pathCost X t q ≤ K := by
  filter_upwards [regular_all X] with ω hn hω
  rw [linkTest_read hn, ← X.physical_add he ht]
  intro x hx y hy
  obtain ⟨q, V, hp, hK⟩ := hE ω hω x hx y hy (Ioc (X.physical e) (X.physical (e + t)))
    Ioo_subset_Ioc_self Ioc_subset_Icc_self
  rw [add_sub_cancel_left] at hK
  exact ⟨q, V, (Ring.Box.segment_ordinary _ _ _ _ _ _ _ _).1 hp, subset_univ _, hK⟩

lemma field_meas_all : Measurable fun ω => Cell.fieldOf (X.N ω) (X.B ω) :=
  Cell.clocks_meas X.clocks

/-- If the connections fail with probability at most 1/2, then the test has probability 1/2. -/
lemma link_half {e t K : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t) {I₁ I₂ : Set ℤ} {E : Set S}
    (hE : ∀ ω ∈ E, ∀ x ∈ I₁, ∀ y ∈ I₂, Connects X e (e + t) x y K ω)
    (hp : X.law.real Eᶜ ≤ 1 / 2) :
    1 / 2 ≤ X.law.real {ω | Cell.fieldOf (X.N ω) (X.B ω) ∈
      linkTest (X.physical e) (X.physical t) I₁ I₂ univ fun q => pathCost X t q ≤ K} := by
  let F := {ω | Cell.fieldOf (X.N ω) (X.B ω) ∈
    linkTest (X.physical e) (X.physical t) I₁ I₂ univ fun q => pathCost X t q ≤ K}
  have hF : MeasurableSet F := field_meas_all X (linkTest_meas _ _ _ _ _ _)
  have h₁ : X.law.real Fᶜ ≤ X.law.real Eᶜ := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [connects_link X he ht hE] with ω h hF' hω
    exact hF' (h hω)
  rw [probReal_compl_eq_one_sub hF] at h₁
  change 1 / 2 ≤ X.law.real F
  linarith

/-- The three pieces give one path. -/
lemma three_links {ω : S} {e s K₀ K₁ K₂ : ℝ} {U : Set ℤ} {c : ℤ} (hn : regular (X.N ω))
    (he : 0 ≤ e) (hs : 0 ≤ s)
    (h₀ : Cell.fieldOf (X.N ω) (X.B ω) ∈ linkTest (X.physical e) (X.physical s) {c} U univ
      fun q => pathCost X s q ≤ K₀)
    (h₁ : Cell.fieldOf (X.N ω) (X.B ω) ∈ linkTest (X.physical (e + s)) (X.physical (2 * s)) {c} {c}
      univ fun q => pathCost X (2 * s) q ≤ K₁)
    (h₂ : Cell.fieldOf (X.N ω) (X.B ω) ∈ linkTest (X.physical (e + s + 2 * s)) (X.physical s) U {c}
      univ fun q => pathCost X s q ≤ K₂) {x y : ℤ} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ (q : ℤ) (V : Set ℤ), traceLine (X.N ω) (X.B ω) (X.physical e)
      (Ioc (X.physical e) (X.physical (e + 4 * s))) x y q V ∧
        pathCost X (4 * s) q ≤ K₀ + K₁ + K₂ := by
  rw [linkTest_read hn, ← X.physical_add (by positivity) (by positivity)] at h₀ h₁ h₂
  obtain ⟨q₀, V₀, p₀, -, c₀⟩ := h₀ c rfl y hy
  obtain ⟨q₁, V₁, p₁, -, c₁⟩ := h₁ c rfl c rfl
  obtain ⟨q₂, V₂, p₂, -, c₂⟩ := h₂ x hx c rfl
  have a₁ : X.physical e ≤ X.physical (e + s) := X.physical_mono (by linarith)
  have a₂ : X.physical (e + s) ≤ X.physical (e + s + 2 * s) := X.physical_mono (by linarith)
  have a₃ : X.physical (e + s + 2 * s) ≤ X.physical (e + s + 2 * s + s) :=
    X.physical_mono (by linarith)
  have j₁ := Ring.Box.trace_join a₂ Ioc_subset_Ioi_self p₂ p₁
  rw [Ioc_union_Ioc_eq_Ioc a₂ a₃] at j₁
  have j₂ := Ring.Box.trace_join a₁ Ioc_subset_Ioi_self j₁ p₀
  rw [Ioc_union_Ioc_eq_Ioc a₁ (a₂.trans a₃)] at j₂
  have e₁ : e + s + 2 * s + s = e + 4 * s := by ring
  rw [e₁] at j₂
  refine ⟨_, _, j₂, ?_⟩
  have e₂ : (4:ℝ) * s = s + (2 * s + s) := by ring
  rw [e₂, cost_add, cost_add]
  linarith

end OneDiagram

/-- **L:mix-a46, the gain.** -/
theorem boxGainSupply : BoxGainSupply.{v} := by
  intro hscale hratio hmot hjoin hret a H ha hH
  obtain ⟨_, _, s₁, -, -, hs₁, hscale⟩ := hscale
  obtain ⟨a', b, R, s₂, ha', -, -, hR, hs₂, hratio⟩ := hratio
  obtain ⟨k, -, hjoin⟩ := hjoin
  obtain ⟨J, hJ, hjoin⟩ := hjoin (4 * a + 1) (by linarith)
  let u : ℝ := 2 * J
  have hu : 1 ≤ u := by simp only [u]; linarith
  have hhalf : J * Real.exp (-u) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
    have := Real.add_one_le_exp u
    simp only [u] at this ⊢
    linarith
  let G : ℝ := J * u ^ k
  have hG : 0 < G := by positivity
  let H' : ℝ := 2 * (2 * G * R + H)
  obtain ⟨p, s₃, hp, hs₃, hret⟩ := hret H' (by positivity)
  obtain ⟨D₀, s₄, hD₀, hs₄, hstay⟩ := stays_likely hmot ha hH (show 0 < p / 8 by positivity)
  let s' := max (max (max s₁ s₂) (max s₃ s₄)) G
  have hs' : 1 ≤ s' := hs₁.trans
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨D₀ + a, p / 8, 4 * s', by linarith, by positivity, by linarith, ?_⟩
  intro S _ X t A ht hA e z he
  let s := t / 4
  have hts : t = 4 * s := by simp only [s]; ring
  have hs : s' ≤ s := by linarith
  have hsp : 0 < s := (zero_lt_one.trans_le hs').trans_le hs
  have ht0 : 0 ≤ t := by linarith
  have l₀ : max (max s₁ s₂) (max s₃ s₄) ≤ s := (le_max_left _ _).trans hs
  have hle₁ : s₁ ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans l₀
  have hle₂ : s₂ ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans l₀
  have hle₃ : s₃ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans l₀
  have hle₄ : s₄ ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans l₀
  have hle₅ : G ≤ s := (le_max_right _ _).trans hs
  obtain ⟨B, hB, -⟩ := (hscale S X s hle₁).1
  obtain ⟨C, hC, -⟩ := (hscale S X (2 * s) (by linarith)).1
  have hA0 : 0 < A := zero_lt_one.trans_le hA.1
  have hB0 : 0 < B := zero_lt_one.trans_le hB.1
  have hC0 : 0 < C := zero_lt_one.trans_le hC.1
  obtain ⟨hlow, -, hrB⟩ := hratio S X s t B A hle₂ (by linarith) hB hA
  obtain ⟨-, -, hrC⟩ := hratio S X (2 * s) t C A (by linarith) (by linarith) hC hA
  have q₁ : t / s = 4 := by rw [hts]; field_simp
  have q₂ : t / (2 * s) = 2 := by rw [hts]; field_simp; norm_num
  have hAB : A ≤ 2 * B := by
    rw [q₁, show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hrB
    exact (div_le_iff₀ hB0).1 hrB
  have hAC : A ≤ 2 * C := by
    rw [q₂] at hrC
    exact (div_le_iff₀ hC0).1 (hrC.trans (Real.sqrt_le_iff.2 (by norm_num)))
  have hBA : B ≤ R * A := by
    have h₁ : 1 / R ≤ A / B := by
      refine le_trans ?_ hlow
      rw [q₁]
      gcongr
      exact Real.one_le_rpow (by norm_num) ha'.le
    rw [div_le_div_iff₀ (by linarith) hB0] at h₁
    linarith
  have hsq : A ^ 2 ≤ 4 * B ^ 2 := by nlinarith
  let c : ℤ := round z
  let U := sitesNear z (a * A ^ 2)
  let W := sitesNear z ((D₀ + a) * A ^ 2)
  have hUn : ∀ x ∈ U, |(x:ℝ) - z| ≤ (4 * a + 1) * B ^ 2 := by
    intro x hx
    have h₁ : |(x:ℝ) - z| ≤ a * A ^ 2 := hx
    have h₂ : a * A ^ 2 ≤ a * (4 * B ^ 2) := by gcongr
    nlinarith [sq_nonneg B]
  have hcn : |(c:ℝ) - z| ≤ (4 * a + 1) * B ^ 2 := by
    have h₁ : |z - c| ≤ 1 / 2 := abs_sub_round z
    rw [abs_sub_comm] at h₁
    have h₂ : 1 ≤ B ^ 2 := one_le_pow₀ hB.1
    nlinarith
  have hJs : J * u ^ k ≤ s := hle₅
  have hquart (e' : ℝ) (he' : 0 ≤ e') {I₁ I₂ : Set ℤ}
      (h₁ : ∀ x ∈ I₁, |(x:ℝ) - z| ≤ (4 * a + 1) * B ^ 2)
      (h₂ : ∀ x ∈ I₂, |(x:ℝ) - z| ≤ (4 * a + 1) * B ^ 2) :
      1 / 2 ≤ X.law.real {ω | Cell.fieldOf (X.N ω) (X.B ω) ∈
        linkTest (X.physical e') (X.physical s) I₁ I₂ univ fun q =>
          pathCost X s q ≤ J * B * u ^ k} := by
    refine link_half X he' hsp.le (E := joinsNear X e' s B (4 * a + 1) (J * B * u ^ k) z) ?_
      ((hjoin S X s B u e' z hu hJs hB he').trans hhalf)
    intro ω hω x hx y hy
    exact hω e' (e' + s) x y le_rfl (by nlinarith) (by linarith) (by linarith) (h₁ x hx) (h₂ y hy)
  let T : Fin 3 → Set Cell.ClockField := ![
    linkTest (X.physical e) (X.physical s) {c} U univ fun q => pathCost X s q ≤ J * B * u ^ k,
    linkTest (X.physical (e + s)) (X.physical (2 * s)) {c} {c} univ
      fun q => pathCost X (2 * s) q ≤ -(H' * C),
    linkTest (X.physical (e + s + 2 * s)) (X.physical s) U {c} univ
      fun q => pathCost X s q ≤ J * B * u ^ k]
  have p₀ : 1 / 2 ≤ X.law.real {ω | Cell.fieldOf (X.N ω) (X.B ω) ∈ T 0} :=
    hquart e he (by rintro x rfl; exact hcn) hUn
  have p₂ : 1 / 2 ≤ X.law.real {ω | Cell.fieldOf (X.N ω) (X.B ω) ∈ T 2} :=
    hquart (e + s + 2 * s) (by positivity) hUn (by rintro x rfl; exact hcn)
  have p₁ : p ≤ X.law.real {ω | Cell.fieldOf (X.N ω) (X.B ω) ∈ T 1} := by
    refine (hret S X (2 * s) C (by linarith) hC (e + s) c (by positivity)).2.trans ?_
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    exact connects_link X (by positivity) (by positivity) (by rintro ω hω x rfl y rfl; exact hω)
  have hup (r l K : ℝ) (I₁ I₂ : Set ℤ) := linkTest_up X.clocks (X.physical r) (X.physical l)
    I₁ I₂ univ (P := fun q => pathCost X l q ≤ K) fun q q' h hK => (cost_anti X l h).trans hK
  have hassoc := (Cell.association X.α S X.law X.N X.B X.clocks).2 (Fin 3) true T
    (by intro i; fin_cases i <;> exact linkTest_meas _ _ _ _ _ _)
    (by intro i; fin_cases i <;> exact hup _ _ _ _ _)
  rw [Fin.prod_univ_three] at hassoc
  let L := {ω | ∀ i, Cell.fieldOf (X.N ω) (X.B ω) ∈ T i}
  let Q := {ω | Cell.fieldOf (X.N ω) (X.B ω) ∈ staysTest X e t (H * A) U W}
  have hL : p / 4 ≤ X.law.real L := by
    refine le_trans ?_ hassoc
    calc p / 4 = 1 / 2 * p * (1 / 2) := by ring
      _ ≤ _ := by gcongr
  have hWsub : sitesNear z (D₀ * A ^ 2) ⊆ W := by
    intro i hi
    have h₁ : |(i:ℝ) - z| ≤ D₀ * A ^ 2 := hi
    change |(i:ℝ) - z| ≤ (D₀ + a) * A ^ 2
    nlinarith [mul_nonneg ha.le (sq_nonneg A)]
  have hQ : X.law.real Qᶜ ≤ p / 8 := by
    have h₁ := hstay S X t A (by linarith) hA e z he W hWsub
    have h₂ : MeasurableSet Q := field_meas_all X (allSeen_meas _ _ _)
    rw [probReal_compl_eq_one_sub h₂]
    change 1 - p / 8 ≤ X.law.real Q at h₁
    linarith
  have hread := gain_reads X (K := -(H * A)) he ht0 U W
  refine ⟨⟨_, ?_, hread⟩, ?_⟩
  · rw [X.physical_add he ht0]
    exact linkTest_local _ _ _ _ _ _ _
  have hsplit : X.law.real L ≤ X.law.real (L ∩ Q) + X.law.real Qᶜ := by
    refine (measureReal_mono (fun ω hω => ?_)).trans (measureReal_union_le _ _)
    by_cases h : ω ∈ Q
    · exact Or.inl ⟨hω, h⟩
    · exact Or.inr h
  have hmain : X.law.real (L ∩ Q) ≤ X.law.real (gainIn X e (e + t) U W (-(H * A))) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [regular_all X, hread.2.1] with ω hn hω hLQ
    refine hω.2 ((linkTest_read hn).2 fun x hx y hy => ?_)
    obtain ⟨q, V, hp', hcost⟩ := three_links X hn he hsp.le (hLQ.1 0) (hLQ.1 1) (hLQ.1 2) hx hy
    rw [← hts] at hp' hcost
    have hK : pathCost X t q ≤ -(H * A) := by
      have h₁ : J * B * u ^ k = G * B := by simp only [G]; ring
      have h₂ : G * B ≤ G * (R * A) := by gcongr
      have h₃ : (2 * G * R + H) * A ≤ (2 * G * R + H) * (2 * C) := by gcongr
      have h₄ : H' * C = (2 * G * R + H) * (2 * C) := by simp only [H']; ring
      rw [h₁, h₄] at hcost
      linarith
    rw [← X.physical_add he ht0]
    refine ⟨q, V, hp', ?_, hK⟩
    have hconf := (allSeen_read hn).1 hLQ.2 y x q V
    rw [← X.physical_add he ht0] at hconf
    exact hconf hp' hx (hK.trans (by nlinarith))
  change p / 8 ≤ X.law.real (gainIn X e (e + t) U W (-(H * A)))
  linarith

end TetrominoDeposition.Mix
