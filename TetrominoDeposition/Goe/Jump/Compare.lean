/-
Le Chen. The comparison of the two kernels in the tests of two fixed profiles U and V: a sum
over the cells of the probability that both tests nearly reach their extreme values in the
cell. The input of the first kernel is exchanged for the reverse input of the second one cell
at a time. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Cell
import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Goe.Jump

set_option linter.unusedSectionVars false

/-- The profile A up to g and B from r on; between them the value of G at g. -/
def fill (g r : ℚ) (A G B : Path) : Path := fun q =>
  if q ≤ g then A q else if q < r then G g else B q

lemma fill_drop (g r : ℚ) (A G B : Path) (c : ℝ) :
    drop (fill g r A G B) c = fill g r (drop A c) (drop G c) (drop B c) := by
  ext q
  simp only [drop, fill]
  split_ifs <;> rfl

@[fun_prop] lemma fill_comp {α : Type*} [MeasurableSpace α] {A G B : α → Path} (hA : Measurable A)
    (hG : Measurable G) (hB : Measurable B) (g r : ℚ) :
    Measurable fun a => fill g r (A a) (G a) (B a) := by
  refine measurable_pi_iff.2 fun q => ?_
  simp only [fill]
  split_ifs
  · exact (measurable_pi_apply q).comp hA
  · exact (measurable_pi_apply g).comp hG
  · exact (measurable_pi_apply q).comp hB

lemma fill_close {F : Set ℚ} {g r : ℚ} {A G B : Path} {Δ : ℝ} (hA : ∀ q ∈ F, |A q - G q| ≤ Δ)
    (hB : ∀ q ∈ F, |B q - G q| ≤ Δ) (h : ∀ q ∈ F, g < q → q < r → |G g - G q| ≤ Δ) :
    ∀ q ∈ F, |fill g r A G B q - G q| ≤ Δ := by
  intro q hq
  simp only [fill]
  split_ifs with h1 h2
  · exact hA q hq
  · exact h q hq (not_le.1 h1) h2
  · exact hB q hq

/-- The lengths. The cells are [z k - 4 w, z k + 6 w] with z k = z₀ + k w. -/
structure Frame (w z₀ : ℚ) (M ρ l m₀ : ℝ) (n : ℕ) : Prop where
  w0 : 0 < w
  wM : 10 * (w : ℝ) ≤ M
  low : -(2 * M) - 3 * w ≤ z₀
  low' : (z₀ : ℝ) + 2 * w < -(2 * M)
  high : 2 * M ≤ (z₀ : ℝ) + n * w
  high' : (z₀ : ℝ) + n * w ≤ 2 * M + 2 * w
  ρ0 : 0 < ρ
  ρw : 4 * ρ ≤ w
  box : 3 * M + w ≤ m₀
  length : 6 * M + w ≤ l

section Swap

variable {κ₁ κ₂ κ' : Measure Ker} {β : Measure Path} [IsProbabilityMeasure κ₁]
  [IsProbabilityMeasure κ₂] [IsProbabilityMeasure κ'] [IsProbabilityMeasure β]
  {w z₀ : ℚ} {M ρ l m₀ ε : ℝ} {n : ℕ} {ψ : ℝ → ℝ} {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {C : ℝ}

/-- The output of the kernel k on the whole line. -/
abbrev out (k : Ker) (G : Path) : Path := act univ 0 k G

@[fun_prop] lemma back_comp {α : Type*} [MeasurableSpace α] {f : α → Ker} {g : α → Path}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => back (f a) (g a) :=
  backW_comp hf hg _ _

/-- The two sets of sites. -/
abbrev inner (M : ℝ) : Set ℚ := rats (Icc (-M) M)
abbrev outer (M : ℝ) : Set ℚ := rats (Icc (-(2 * M)) (2 * M))

/-- **The exchange of the laws in the tests**, for one cell and the two hybrid inputs. -/
theorem swap (T : Tests ψ φ C) (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε) (hε : 0 ≤ ε)
    (fr : Frame w z₀ M ρ l m₀ n) {z u : ℚ} (z1 : z₀ ≤ z) (z2 : (z : ℝ) ≤ 2 * M + 2 * w)
    (hu : u = z ∨ u = z + w) (U : Path) (V : Fin m → Path) :
    |∫ p, duo ψ φ (inner M) (outer M) U V (fill u (u + 2 * w) p.2.2 p.2.2
          (back p.1 (out p.2.1 p.2.2)))
        (fill (z - 3 * w) (z + 5 * w) (out p.2.1 p.2.2) p.2.2 (out p.2.1 p.2.2))
          ∂κ'.prod (κ₁.prod β) -
      ∫ p, duo ψ φ (inner M) (outer M) U V (fill u (u + 2 * w) p.2.2 p.2.2 p.2.2)
        (fill (z - 3 * w) (z + 5 * w) (out p.1 p.2.2) p.2.2 (out p.2.1 p.2.2))
          ∂κ₁.prod (κ₂.prod β)| ≤ 18 * C * ε := by
  obtain ⟨w0, wM, low, low', high, high', ρ0, ρw, box, len⟩ := fr
  have w0' : (0 : ℝ) < w := by exact_mod_cast w0
  have z1' : (z₀ : ℝ) ≤ z := by exact_mod_cast z1
  have hu1 : (z : ℝ) ≤ u ∧ (u : ℝ) ≤ z + w := by
    rcases hu with rfl | rfl
    · exact ⟨le_rfl, by linarith⟩
    · push_cast; exact ⟨by linarith, le_rfl⟩
  set g : ℚ := z - 3 * w with hg
  have g' : (g : ℝ) = z - 3 * w := by rw [hg]; push_cast; ring
  have r' : ((z + 5 * w : ℚ) : ℝ) = z + 5 * w := by push_cast; ring
  have s' : ((u + 2 * w : ℚ) : ℝ) = u + 2 * w := by push_cast; ring
  have hy := kit.hybrid hε ρ0 ρw (a := -(3 * M)) (e := 3 * M) (g := g) hu1.1 hu1.2 (by linarith)
    (by linarith) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith)
  let F : Path × Path × Path × Path → ℝ := fun D => duo ψ φ (inner M) (outer M) U V
    (fill u (u + 2 * w) D.1 D.1 D.2.2.2) (fill g (z + 5 * w) D.2.1 (fun _ => 0) D.2.2.1)
  have mF : Measurable F := duo_comp T.cψ T.cφ measurable_const (fun _ => measurable_const)
    (by fun_prop) (by fun_prop)
  have M0 : 0 < M := by linarith
  have o1 : (0 : ℚ) ∈ inner M := by
    constructor <;> push_cast <;> linarith
  have o2 : (0 : ℚ) ∈ outer M := by
    constructor <;> push_cast <;> linarith
  have h := hy.integral mF T.pos fun D => T.bound _ _
  have key (G A₁ A₂ B' : Path) (D₁ D₂ D₃ D₄ : Path)
      (h1 : ∀ q ∈ rats (Icc (-(3 * M)) u), D₁ q = drop G (G g) q)
      (h2 : ∀ q ∈ rats (Icc (-(3 * M) + w) (z - 3 * w)), D₂ q = drop A₁ (G g) q)
      (h3 : ∀ q ∈ rats (Icc ((z : ℝ) + 5 * w) (3 * M)), D₃ q = drop A₂ (G g) q)
      (h4 : ∀ q ∈ rats (Icc ((u : ℝ) + 2 * w) (3 * M)), D₄ q = drop B' (G g) q) :
      F (D₁, D₂, D₃, D₄) = duo ψ φ (inner M) (outer M) U V (fill u (u + 2 * w) G G B')
        (fill g (z + 5 * w) A₁ G A₂) := by
    rw [← duo_drop ψ φ _ _ U V _ _ (G g), fill_drop, fill_drop]
    refine duo_congr o1 o2 U V (fun q hq => ?_) fun q hq => ?_
    · simp only [fill]
      split_ifs with c1 c2
      · have c1' : (q : ℝ) ≤ u := by exact_mod_cast c1
        exact h1 q ⟨by linarith [hq.1], c1'⟩
      · exact h1 u ⟨by linarith, le_rfl⟩
      · have c2' : ((u + 2 * w : ℚ) : ℝ) ≤ q := by exact_mod_cast not_lt.1 c2
        exact h4 q ⟨by linarith, by linarith [hq.2]⟩
    · simp only [fill]
      split_ifs with c1 c2
      · have c1' : (q : ℝ) ≤ g := by exact_mod_cast c1
        exact h2 q ⟨by linarith [hq.1], by linarith⟩
      · simp [drop]
      · have c2' : ((z + 5 * w : ℚ) : ℝ) ≤ q := by exact_mod_cast not_lt.1 c2
        exact h3 q ⟨by linarith, by linarith [hq.2]⟩
  rw [worldA, worldB, integral_map (by fun_prop) mF.aestronglyMeasurable,
    integral_map (by fun_prop) mF.aestronglyMeasurable] at h
  have e1 (p : Ker × Ker × Path) := key p.2.2 (out p.2.1 p.2.2) (out p.2.1 p.2.2)
    (back p.1 (out p.2.1 p.2.2)) _ _ _ _ (fun q hq => clip_on (pin g p.2.2) hq)
    (fun q hq => (clip_on _ hq).trans (pin_sub p.2.2 g univ 0 p.2.1 q))
    (fun q hq => (clip_on _ hq).trans (pin_sub p.2.2 g univ 0 p.2.1 q))
    (fun q hq => (clip_on (back p.1 (act univ 0 p.2.1 (pin g p.2.2))) hq).trans (by
      rw [act_pin]
      exact congrFun (backW_shift univ 0 p.1 (out p.2.1 p.2.2) (p.2.2 g)) q))
  have e2 (p : Ker × Ker × Path) := key p.2.2 (out p.1 p.2.2) (out p.2.1 p.2.2)
    p.2.2 _ _ _ _ (fun q hq => clip_on (pin g p.2.2) hq)
    (fun q hq => (clip_on _ hq).trans (pin_sub p.2.2 g univ 0 p.1 q))
    (fun q hq => (clip_on _ hq).trans (pin_sub p.2.2 g univ 0 p.2.1 q))
    (fun q hq => clip_on (pin g p.2.2) hq)
  rw [integral_congr_ae (.of_forall e1), integral_congr_ae (.of_forall e2)] at h
  exact h.trans (by linarith)

end Swap

/-- The integral of a bounded function that off a small event is at most a sum of indicators. -/
lemma cell_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {β : Measure Path} {p : X → Path} (mp : Measurable p) (law : μ.map p = β) {f : X → ℝ}
    {m : ℕ} {c K η : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η) (hc : 0 ≤ c) (bf : ∀ x, |f x| ≤ K) {N : Set X}
    (hN : μ N ≤ ENNReal.ofReal η) {s : Fin m → Set Path} (ms : ∀ i, MeasurableSet (s i))
    (h : ∀ᵐ x ∂μ, x ∉ N → |f x| ≤ c * ∑ i, (s i).indicator 1 (p x)) :
    |∫ x, f x ∂μ| ≤ c * ∑ i, β.real (s i) + K * η := by
  have mN := measurableSet_toMeasurable μ N
  have i1 (i : Fin m) : Integrable (fun x => (s i).indicator (1 : Path → ℝ) (p x)) μ := by
    refine (integrable_const (1 : ℝ)).mono' ((measurable_one.indicator (ms i)).comp
      mp).aestronglyMeasurable (.of_forall fun x => ?_)
    by_cases hx : p x ∈ s i <;> simp [hx]
  have i2 : Integrable ((toMeasurable μ N).indicator fun _ => K) μ :=
    (integrable_const K).indicator mN
  have i3 : Integrable (fun x => c * ∑ i, (s i).indicator (1 : Path → ℝ) (p x)) μ :=
    (integrable_finsetSum _ fun i _ => i1 i).const_mul c
  have b : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * ∑ i, (s i).indicator (1 : Path → ℝ) (p x) +
      (toMeasurable μ N).indicator (fun _ => K) x := by
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs]
    by_cases hn : x ∈ toMeasurable μ N
    · rw [indicator_of_mem hn]
      have : 0 ≤ c * ∑ i, (s i).indicator (1 : Path → ℝ) (p x) :=
        mul_nonneg hc (Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _)
      linarith [bf x]
    · rw [indicator_of_notMem hn, add_zero]
      exact hx fun hh => hn (subset_toMeasurable _ _ hh)
  have e (i : Fin m) : ∫ x, (s i).indicator (1 : Path → ℝ) (p x) ∂μ = β.real (s i) := by
    rw [← law, map_measureReal_apply mp (ms i), ← integral_indicator_one (mp (ms i))]
    rfl
  have hN' : μ.real (toMeasurable μ N) ≤ η := by
    rw [measureReal_def, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hη hN
  calc |∫ x, f x ∂μ| ≤ ∫ x, (c * ∑ i, (s i).indicator (1 : Path → ℝ) (p x) +
        (toMeasurable μ N).indicator (fun _ => K) x) ∂μ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le (i3.add i2) b
    _ = c * ∑ i, β.real (s i) + K * μ.real (toMeasurable μ N) := by
        rw [integral_add i3 i2, integral_const_mul, integral_finsetSum _ fun i _ => i1 i,
          integral_indicator_const _ mN, smul_eq_mul, mul_comm K]
        simp only [e]
    _ ≤ _ := by gcongr

end TetrominoDeposition.Goe.Jump
