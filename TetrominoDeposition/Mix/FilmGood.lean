/-
Le Chen. L:mix-repeat, the good event. The event is the cost event of L:mix-cost with three
tests of the redraw bound (L:mix-redraw): for the whole window, for the long pieces and for
the short pieces. On it the film has `Local` and both forms of `Brief`, and the powers of
`power_joined` follow. All lengths are sticky lengths and all errors are in sticky units.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.FilmLocal
import TetrominoDeposition.Mix.RedrawClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Mix.Repeated

open Graphical (Time Counts Marks regular)
open Ages (Diagram)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The good event: the ages are A₀ to B₀, and D and L are the sticky lengths of the short and of
the long pieces. -/
def goodOn (W : ℝ → ℝ) (t₀ qs lam ε C : ℝ) (k : ℕ) (b z : ℝ) (A₀ B₀ D L : Time) (Y : Finset ℤ) :
    Set S :=
  {ω | regular (X.N ω) ∧ ω ∈ costsHold X W t₀ qs lam ε C k A₀ (B₀ - A₀) b z ∧
    RedrawTest ((B₀:ℝ) - A₀) A₀ B₀ Y (eClocks X ω) (sNoise X ω) ∧
    RedrawTest D (B₀ - D) B₀ Y (eClocks X ω) (sNoise X ω) ∧
    RedrawTest L (B₀ - L) B₀ Y (eClocks X ω) (sNoise X ω)}

/-- The redraw bound for the clocks of a diagram. -/
lemma test_fails {R : ℝ} {A B : Time} (Y : Finset ℤ) (hR : 1 ≤ R) (hAB : A ≤ B)
    (h : (B:ℝ) - A ≤ R) : X.law.real {ω | ¬ RedrawTest R A B Y (eClocks X ω) (sNoise X ω)} ≤
      3 * Y.card * Real.exp (-3 * R) :=
  have := X.prob
  redrawBound S X.law _ _ (Bridge.noise_law X).toStickyNoise R A B Y hR hAB (by linarith)

/-- The probability that the cost bounds fail, from the form of L:mix-cost. -/
lemma costs_fail {W : ℝ → ℝ} {t₀ qs lam ε C e T b z : ℝ} {k : ℕ} {G : Set (Counts × Marks)}
    {record : S → Counts × Marks}
    (h₁ : ∀ᵐ ω ∂X.law, record ω ∈ G → ω ∈ costsHold X W t₀ qs lam ε C k e T b z)
    (h₂ : X.law.real {ω | record ω ∉ G} ≤ C * Real.exp (-b)) :
    X.law.real (costsHold X W t₀ qs lam ε C k e T b z)ᶜ ≤ C * Real.exp (-b) := by
  have := X.prob
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) h₂
  filter_upwards [h₁] with ω h hω using fun hG => hω (h hG)

variable {W : ℝ → ℝ} {t₀ qs lam ε C b z ε₁ : ℝ} {k : ℕ} {A₀ B₀ D L : Time} {Y : Finset ℤ}

/-- **The good event is likely.** -/
theorem good_likely (hD : 1 ≤ D) (hDL : D ≤ L) (hL : A₀ + L ≤ B₀)
    (hcost : X.law.real (costsHold X W t₀ qs lam ε C k A₀ (B₀ - A₀) b z)ᶜ ≤ ε₁) :
    X.law.real (goodOn X W t₀ qs lam ε C k b z A₀ B₀ D L Y)ᶜ ≤
      ε₁ + 9 * Y.card * Real.exp (-3 * D) := by
  have := X.prob
  have d₁ : (1:ℝ) ≤ D := hD
  have d₂ : (D:ℝ) ≤ L := hDL
  have d₃ : (A₀:ℝ) + L ≤ B₀ := by exact_mod_cast hL
  have hLB : L ≤ B₀ := le_trans le_add_self hL
  have hle : ∀ R : Time, R ≤ B₀ → (B₀:ℝ) - (B₀ - R : Time) = R := fun R h => by
    rw [NNReal.coe_sub h]; ring
  have t₁ := test_fails X (R := (B₀:ℝ) - A₀) (A := A₀) (B := B₀) Y (by linarith)
    (le_trans le_self_add hL) le_rfl
  have t₂ := test_fails X (R := D) (A := B₀ - D) (B := B₀) Y d₁ tsub_le_self
    (hle D (hDL.trans hLB)).le
  have t₃ := test_fails X (R := L) (A := B₀ - L) (B := B₀) Y (d₁.trans d₂) tsub_le_self
    (hle L hLB).le
  have m : ∀ R : ℝ, (D:ℝ) ≤ R → 3 * (Y.card:ℝ) * Real.exp (-3 * R) ≤
      3 * Y.card * Real.exp (-3 * D) := fun R h =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  have hreg : X.law.real {ω | ¬ regular (X.N ω)} = 0 := by
    rw [measureReal_def, ae_iff.1 (regular_all X), ENNReal.toReal_zero]
  have cover : (goodOn X W t₀ qs lam ε C k b z A₀ B₀ D L Y)ᶜ ⊆ {ω | ¬ regular (X.N ω)} ∪
      ((costsHold X W t₀ qs lam ε C k A₀ (B₀ - A₀) b z)ᶜ ∪
      ({ω | ¬ RedrawTest ((B₀:ℝ) - A₀) A₀ B₀ Y (eClocks X ω) (sNoise X ω)} ∪
      ({ω | ¬ RedrawTest D (B₀ - D) B₀ Y (eClocks X ω) (sNoise X ω)} ∪
      {ω | ¬ RedrawTest L (B₀ - L) B₀ Y (eClocks X ω) (sNoise X ω)}))) := by
    intro ω h
    by_contra hn
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not] at hn
    exact h hn
  have u₁ := measureReal_mono (μ := X.law) cover
  have u₂ := measureReal_union_le (μ := X.law) {ω | ¬ regular (X.N ω)}
    ((costsHold X W t₀ qs lam ε C k A₀ (B₀ - A₀) b z)ᶜ ∪
      ({ω | ¬ RedrawTest ((B₀:ℝ) - A₀) A₀ B₀ Y (eClocks X ω) (sNoise X ω)} ∪
      ({ω | ¬ RedrawTest D (B₀ - D) B₀ Y (eClocks X ω) (sNoise X ω)} ∪
      {ω | ¬ RedrawTest L (B₀ - L) B₀ Y (eClocks X ω) (sNoise X ω)})))
  have u₃ := measureReal_union_le (μ := X.law)
    (costsHold X W t₀ qs lam ε C k A₀ (B₀ - A₀) b z)ᶜ
      ({ω | ¬ RedrawTest ((B₀:ℝ) - A₀) A₀ B₀ Y (eClocks X ω) (sNoise X ω)} ∪
      ({ω | ¬ RedrawTest D (B₀ - D) B₀ Y (eClocks X ω) (sNoise X ω)} ∪
      {ω | ¬ RedrawTest L (B₀ - L) B₀ Y (eClocks X ω) (sNoise X ω)}))
  have u₄ := measureReal_union_le (μ := X.law)
    {ω | ¬ RedrawTest ((B₀:ℝ) - A₀) A₀ B₀ Y (eClocks X ω) (sNoise X ω)}
      ({ω | ¬ RedrawTest D (B₀ - D) B₀ Y (eClocks X ω) (sNoise X ω)} ∪
      {ω | ¬ RedrawTest L (B₀ - L) B₀ Y (eClocks X ω) (sNoise X ω)})
  have u₅ := measureReal_union_le (μ := X.law)
    {ω | ¬ RedrawTest D (B₀ - D) B₀ Y (eClocks X ω) (sNoise X ω)}
    {ω | ¬ RedrawTest L (B₀ - L) B₀ Y (eClocks X ω) (sNoise X ω)}
  have m₁ := m _ (by linarith : (D:ℝ) ≤ B₀ - A₀)
  have m₂ := m _ d₂
  linarith

/-- An event of the second copy has the same probability on the film. -/
lemma second_copy (E : Set S) :
    (X.law.prod X.law).real {w : S × S | w.2 ∈ E}ᶜ = X.law.real Eᶜ := by
  have := X.prob
  have h : {w : S × S | w.2 ∈ E}ᶜ = univ ×ˢ Eᶜ := by ext w; simp
  rw [h, measureReal_def, Measure.prod_prod, measure_univ, one_mul, measureReal_def]

variable {R₁ Λ E₁ er : ℝ} {I₀ V : Set ℤ}

/-- **The good event gives the local estimates and both bounds for short pieces.** The set V has
the sites that a path from I₀ can reach, and Y those that a path from V can reach. -/
theorem local_of_good {w : S × S} (hX : Shells.RegularAxis (copies X w))
    (hw : w.2 ∈ goodOn X W t₀ qs lam ε C k b z A₀ B₀ D L Y) (hv : 0 ≤ launchSpeed X)
    (hD : 1 ≤ D) (hDL : D ≤ L) (hL : A₀ + L ≤ B₀)
    (hV : ∀ x ∈ I₀, ∀ y : ℤ, |(y:ℝ) - x| ≤ 30 * ((B₀:ℝ) - A₀) → y ∈ V)
    (hY : ∀ x ∈ V, ∀ y : ℤ, |(y:ℝ) - x| ≤ 30 * ((B₀:ℝ) - A₀) → y ∈ Y)
    (hz : ∀ x ∈ V, |(x:ℝ) - z| ≤ R₁) (hb : 1 ≤ b) (hC : 0 ≤ C)
    (hΛ : b + Real.log (2 + ((B₀:ℝ) - A₀)) +
      Real.log (2 + R₁ / W (max ((B₀:ℝ) - A₀) t₀) ^ 2) ≤ Λ)
    (hdual : ∀ q, 0 ≤ cutDual X qs lam q) (hε : ε ≤ 1/4)
    (hW : ∀ h : ℝ, 0 < h → h ≤ L → 0 ≤ W (max h t₀) ∧ W (max h t₀) ≤ E₁)
    (cut : C * Λ ^ k ≤ D) (err : C * E₁ * Λ ^ k ≤ X.d * er) :
    Shells.Repeat.Local (copies X w) (filmCharge X qs lam) (launchSpeed X)
      (-(X.physical B₀ : ℝ)) (((B₀:ℝ) - A₀) / X.α) (L / X.α) (D / X.α) ε er (qs * X.α) I₀ V ∧
    Brief (copies X w) (launchSpeed X) (-(X.physical B₀ : ℝ)) (D / X.α)
      (D * (X.speed 0 + 50) / X.d) V ∧
    Brief (copies X w) (launchSpeed X) (-(X.physical B₀ : ℝ)) (L / X.α)
      (L * (X.speed 0 + 50) / X.d) V := by
  obtain ⟨hn, hcost, h₁, h₂, h₃⟩ := hw
  have d₁ : (1:ℝ) ≤ D := hD
  have d₂ : (D:ℝ) ≤ L := hDL
  have d₃ : (A₀:ℝ) + L ≤ B₀ := by exact_mod_cast hL
  have hLB : L ≤ B₀ := le_trans le_add_self hL
  have hle : ∀ R : Time, R ≤ B₀ → (B₀:ℝ) - (B₀ - R : Time) = R := fun R h => by
    rw [NNReal.coe_sub h]; ring
  have hs : (0:ℝ) < B₀ - A₀ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · exact local_of_costs X (u := Cell.stored X.N X.B w.1) hn hX hv rfl hs hcost h₁
      (fun x hx => hY x (hV x hx x (by simpa using hs.le)) x (by simpa using hs.le)) hV hz hb hC
      hΛ hdual hε hW (by linarith) (by linarith) cut err
  · exact brief_of_test X (u := Cell.stored X.N X.B w.1) hn D.coe_nonneg
      (hle D (hDL.trans hLB)) h₂ fun x hx y hy => hY x hx y (hy.trans (by linarith))
  · exact brief_of_test X (u := Cell.stored X.N X.B w.1) hn L.coe_nonneg
      (hle L hLB) h₃ fun x hx y hy => hY x hx y (hy.trans (by linarith))

variable {Kc q β θ H g h : ℝ} {m : ℕ} {U J I₁ : Set ℤ} {c : ℤ → ℝ} {V : Finset ℤ}

/-- **The powers with the good event supplied.** What is left are conditions on the constants and
on the cut dual cost. The window has the sticky ages A₀ to B₀. -/
theorem power_costs (hD : 1 ≤ D) (hDL : D ≤ L) (hL : A₀ + L ≤ B₀)
    (hcost : X.law.real (costsHold X W t₀ qs lam ε C k A₀ (B₀ - A₀) b z)ᶜ ≤ ε₁)
    (hV : ∀ x ∈ I₁, ∀ y : ℤ, |(y:ℝ) - x| ≤ 30 * ((B₀:ℝ) - A₀) → y ∈ V)
    (hY : ∀ x ∈ V, ∀ y : ℤ, |(y:ℝ) - x| ≤ 30 * ((B₀:ℝ) - A₀) → y ∈ Y)
    (hz : ∀ x ∈ V, |(x:ℝ) - z| ≤ R₁) (hb : 1 ≤ b) (hC : 0 ≤ C)
    (hΛ : b + Real.log (2 + ((B₀:ℝ) - A₀)) +
      Real.log (2 + R₁ / W (max ((B₀:ℝ) - A₀) t₀) ^ 2) ≤ Λ)
    (hdual : ∀ q, 0 ≤ cutDual X qs lam q)
    (hW : ∀ h : ℝ, 0 < h → h ≤ L → 0 ≤ W (max h t₀) ∧ W (max h t₀) ≤ E₁)
    (cut : C * Λ ^ k ≤ D) (err : C * E₁ * Λ ^ k ≤ X.d * er)
    (hθ : 0 < θ) (hP : Charge (filmCharge X qs lam) Kc q β θ) (hv : 0 ≤ launchSpeed X)
    (hK : 0 ≤ Kc) (hq : 0 ≤ q) (hβ : 0 < β) (her : 0 ≤ er) (hε : 0 ≤ ε) (hε' : ε ≤ 1/4)
    (hc : ∀ x x' : ℤ, c x' ≤ c x + β*|(x':ℝ)-x|) (hc0 : ∀ x, 0 ≤ c x) (hcU : ∀ x ∈ U, c x = 0)
    (hI : ∀ x, c x ≤ H+g → x ∈ I₁) (hU : ∀ x, c x ≤ H → ∃ x' ∈ U, β*|(x':ℝ)-x| ≤ c x)
    (hJV : J ⊆ (V : Set ℤ)) (hUJ : U ⊆ J) {T : Set ℤ}
    (hlong : H + er < 3*β*(θ*(L / X.α))) (hcone : q*(D / X.α)+1 ≤ qs*X.α*(D / X.α))
    (hcone' : q*(L / X.α) + H/β ≤ qs*X.α*(L / X.α)) (hqκ : q ≤ qs*X.α)
    (g₁ : 2*ε*(2*(H+er)) + 2*Kc + 4*er ≤ g)
    (g₂ : β + β*q*(D / X.α) + D * (X.speed 0 + 50) / X.d + 4*er ≤ g)
    (hh : 0 ≤ h) (hg0 : 0 ≤ g) (hH : 4*m*h < H) (hg : g < h) :
    X.law.real (joinedIn X A₀ B₀ U T univ (L * (X.speed 0 + 50) + X.d * H))ᶜ ≤
      X.law.real (joinedIn X A₀ B₀ U T J (X.d * h))ᶜ ^ m +
        (ε₁ + 9 * Y.card * Real.exp (-3 * D)) := by
  have hd : X.d ≠ 0 := (Real.sqrt_pos.2 X.pos).ne'
  have d₁ : (1:ℝ) ≤ D := hD
  have d₂ : (D:ℝ) ≤ L := hDL
  have d₃ : (A₀:ℝ) + L ≤ B₀ := by exact_mod_cast hL
  have hα := X.pos
  have e₁ : (A₀:ℝ) + (B₀ - A₀) = B₀ := by ring
  have key := power_joined X (e := A₀) (s := (B₀:ℝ) - A₀) (W := T) A₀.coe_nonneg (by linarith)
    (Good := {w | w.2 ∈ goodOn X W t₀ qs lam ε C k b z A₀ B₀ D L Y})
    ((second_copy X _).trans_le (good_likely X hD hDL hL hcost))
    (fun w hw hX => by
      rw [e₁]
      exact local_of_good X hX hw hv hD hDL hL hV hY hz hb hC hΛ hdual hε' hW cut err)
    hθ hP hv hK hq hβ her hε hε' (div_pos (by linarith) hα)
    (div_le_div_of_nonneg_right d₂ hα.le) (div_le_div_of_nonneg_right (by linarith) hα.le)
    hc hc0 hcU hI hU hJV hUJ hlong hcone hcone' hqκ g₁ g₂ hh hg0 hH hg
  rwa [e₁, mul_add, mul_div_cancel₀ _ hd] at key

end TetrominoDeposition.Mix.Repeated
