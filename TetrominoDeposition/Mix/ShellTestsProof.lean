/-
Le Chen. The proof of `ShellTestsSupply` (D11): the tests on single shells at a dyadic radius,
from L:mix-shell (C8), the count L:mix-shells and the three consequences at a good radius
(C9). The constants are chosen before the fraction. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ShellTestsTarget
import TetrominoDeposition.Cell.PairExchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix.ShellTests

open Ages (Diagram)
open Cell (RecordZ AxisZ Copies)
open Exchange.Match (Bounds)
open Shells
open Shells.Variables (Band side span left right radius sampled indices)

universe v

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

lemma budget_mono {A : ℝ → ℝ} {t₀ T u u' h : ℝ} {x y : ℤ} (hT : 0 ≤ T) (hu : 0 ≤ u)
    (huu : u ≤ u') : 0 ≤ costBudget A t₀ T u 0 h x y ∧
      costBudget A t₀ T u 0 h x y ≤ costBudget A t₀ T u' 0 h x y ∧
        u ≤ costBudget A t₀ T u 0 h x y := by
  have h₁ : 0 ≤ Real.log (2 + T / max 1 h) := Real.log_nonneg (by
    have : 0 ≤ T / max 1 h := div_nonneg hT (zero_le_one.trans (le_max_left _ _))
    linarith)
  have h₂ : 0 ≤ Real.log (2 + min |(x:ℝ) - 0| |(y:ℝ) - 0| / A (max T t₀) ^ 2) :=
    Real.log_nonneg (by
      have : 0 ≤ min |(x:ℝ) - 0| |(y:ℝ) - 0| / A (max T t₀) ^ 2 := by positivity
      linarith)
  unfold costBudget
  exact ⟨by linarith, by linarith, by linarith⟩

lemma span_nonneg (I : Band) : 0 ≤ span I := by
  unfold span radius
  positivity

/-- A larger budget gives weaker bounds, so U_I(r) ≤ V_s can be used in the shell. -/
lemma bound_mono {A : ℝ → ℝ} {t₀ qs lam ε C G u u' : ℝ} {k : ℕ} {I : Band} {Y : AxisZ}
    (hA : ∀ s, t₀ ≤ s → 0 ≤ A s) (hC : 0 ≤ C) (hG : 0 ≤ G) (hu : 0 ≤ u) (huu : u ≤ u')
    (H : ShellBound X A t₀ qs lam ε C G k I u Y) :
    ShellBound X A t₀ qs lam ε C G k I u' Y := by
  refine ⟨fun p hp hi => ?_, fun a b ha hb hi x y hq hh => ?_, fun a b ha hb hi x => ?_⟩
  · refine le_trans (sub_le_sub_left ?_ _) (H.lower p hp hi)
    obtain ⟨h₁, h₂, -⟩ := budget_mono (A := A) (t₀ := t₀) (h := ageBetween X p.first p.last)
      (x := p.start) (y := p.finish) (span_nonneg I) hu huu
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ k)
      (mul_nonneg hC (hA _ (le_max_right _ _)))
  · obtain ⟨h₁, h₂, -⟩ := budget_mono (A := A) (t₀ := t₀) (h := ageBetween X a b)
      (x := x) (y := y) (span_nonneg I) hu huu
    have h₃ := pow_le_pow_left₀ h₁ h₂ k
    obtain ⟨p, hp, hc⟩ := H.upper a b ha hb hi x y hq
      ((mul_le_mul_of_nonneg_left h₃ hC).trans hh)
    exact ⟨p, hp, hc.trans (add_le_add_right (mul_le_mul_of_nonneg_left h₃
      (mul_nonneg hC (hA _ (le_max_right _ _)))) _)⟩
  · obtain ⟨p, hp, hs, hc⟩ := H.stay a b ha hb hi x
    exact ⟨p, hp, hs, hc.trans (mul_le_mul_of_nonneg_left (by linarith) hG)⟩

/-- The space of the "almost every" of L:mix-shell. -/
lemma copies_law : MeasurePreserving (sampled (Cell.stored X.N X.B))
    ((X.law.prod X.law).prod (X.law.prod X.law)) (copiesLaw X) := by
  have h : MeasurePreserving (Cell.stored X.N X.B) X.law (X.law.map (Cell.stored X.N X.B)) :=
    ⟨Cell.stored_meas X.clocks, rfl⟩
  have := Cell.stored_prob X.clocks
  exact (h.prod h).prod (h.prod h)

instance : IsProbabilityMeasure (copiesLaw X) := by
  have := Cell.stored_prob X.clocks
  unfold copiesLaw
  infer_instance

/-- At a radius that passes the test in every shell, both fields are good after every assignment. -/
lemma good_sides {A : ℝ → ℝ} {t₀ qs lam ε C G D F κ Z : ℝ} {k m : ℕ}
    {U : Band → ℕ → RecordZ × RecordZ → ℝ} {z : Copies} (hA : ScaleFrom X t₀ A) (hC : 1 ≤ C)
    (hG : 1 ≤ G) (hU : ShellReaders X A t₀ D F U) (h : ShellsHold X A t₀ qs lam ε C G D k U z)
    (good : ∀ I, U I m (ageRead X I z) ≤ shellAllowance κ Z (radius m) (span I))
    (L : List ℕ) (i : Bool) (hL : ∀ l ∈ L, l ≤ m) :
    GoodField X A t₀ qs lam ε C G k κ Z (radius m) (side i (ageAssign X A t₀ D L z)) := by
  obtain ⟨reg, hI⟩ := h L i
  exact ⟨reg, fun I => (hI I).1, fun I =>
    bound_mono X (fun s hs => zero_le_one.trans (hA s hs).1) (zero_le_one.trans hC)
      (zero_le_one.trans hG) (zero_le_one.trans (hU.one_le _ _ _)) (good I) ((hI I).2 m hL)⟩

end OneDiagram

/-- **C9 supplies test 1.** The hypothesis is the conclusion of `UniformGoodRadius` once its
constants are chosen, for the time radius 8 and the gap 1/16. It gives one `Bounds` E, before the
triples and before the fraction. For finitely many triples and small h, every good field passes the
test from one size on, with the longest duration n^P / α and the farthest offer n^P. -/
lemma tested_of_radius {t₀ ε rs C G ξ P κ Z : ℝ} {k : ℕ}
    (H : ∃ (M : ℝ) (g : ℕ), 1 ≤ M ∧ ∀ K B : ℝ, 1 ≤ K → 1 ≤ B →
      let L := M * (1 + K + B) ^ g
      ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
        (∃ n₀ : ℝ, 2 ≤ n₀ ∧ AtGoodRadii.{v} t₀ ε rs C G k ξ P κ Z n₀ fun v r w b N R Y o =>
          Variables.BoundedPaths Y o v r w b 8 K B L δ η ∧
          Variables.Connections Y o v r w b 8 K (1/16) L δ η ∧
          OfferedPaths Y o v r w b 8 K L δ η N R) ∧
        ∀ h : ℝ, 0 < h → h ≤ δ →
          ∃ n₀ : ℝ, 2 ≤ n₀ ∧ AtGoodRadii.{v} t₀ ε rs C G k ξ P κ Z n₀ fun v r w b _ _ Y o =>
            Variables.Returns Y o v r w b K h η) :
    ∃ E : Bounds, ∀ Φ : Finset (ℝ × ℝ × ℝ), (∀ φ ∈ Φ, 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2) →
      ∀ h : ℝ, 0 < h → (∀ φ ∈ Φ, h ≤ E.δ φ.1 φ.2.1 φ.2.2) → ∃ n₀ : ℝ,
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ), ScaleFrom X t₀ A →
          ∀ lam : ℝ, Supports X (A rs ^ 2 / rs) lam → ∀ (Y : AxisZ) (n r : ℝ), n₀ ≤ n →
            n ^ ξ ≤ r → r ≤ n ^ P → GoodField X A t₀ (A rs ^ 2 / rs) lam ε C G k κ Z r Y →
              CutTested E Φ (cutUnits X r (A r)) (rawSpeed X) h (n ^ P / X.α) (n ^ P) Y := by
  obtain ⟨M, g, hM, H⟩ := H
  choose δ hδ h1 h2 using H
  classical
  let E : Bounds := ⟨M, g,
    fun K A η => if h : 1 ≤ K ∧ 1 ≤ A ∧ 0 < η then δ K A h.1 h.2.1 η h.2.2 else 1, hM,
    fun K A η hK hA hη => by simpa only [hK, hA, hη, and_self, dite_true] using hδ K A hK hA η hη⟩
  have e {K A η : ℝ} (a : 1 ≤ K) (b : 1 ≤ A) (c : 0 < η) : E.δ K A η = δ K A a b η c := by
    simp only [E, a, b, c, and_self, dite_true]
  refine ⟨E, fun Φ hΦ h hh hs => ?_⟩
  have one : ∀ φ : ℝ × ℝ × ℝ, ∃ n₀ : ℝ, φ ∈ Φ → AtGoodRadii.{v} t₀ ε rs C G k ξ P κ Z n₀
      fun v r w b N R Y o =>
        let L := E.C * (1 + φ.1 + φ.2.1) ^ E.k
        let d := E.δ φ.1 φ.2.1 φ.2.2
        Variables.BoundedPaths Y o v r w b 8 φ.1 φ.2.1 L d φ.2.2 ∧
        Variables.Connections Y o v r w b 8 φ.1 (1/16) L d φ.2.2 ∧
        OfferedPaths Y o v r w b 8 φ.1 L d φ.2.2 N R ∧
        Variables.Returns Y o v r w b φ.1 h φ.2.2 := by
    intro φ
    by_cases hφ : φ ∈ Φ
    · obtain ⟨a, b, c⟩ := hΦ φ hφ
      obtain ⟨n₁, -, q1⟩ := h1 φ.1 φ.2.1 a b φ.2.2 c
      obtain ⟨n₂, -, q2⟩ := h2 φ.1 φ.2.1 a b φ.2.2 c h hh ((hs φ hφ).trans_eq (e a b c))
      refine ⟨max n₁ n₂, fun _ S _ X A hA lam hl Y n r hn hr hr' hY o => ?_⟩
      have p1 := q1 S X A hA lam hl Y n r ((le_max_left _ _).trans hn) hr hr' hY o
      have p2 := q2 S X A hA lam hl Y n r ((le_max_right _ _).trans hn) hr hr' hY o
      dsimp only
      rw [e a b c]
      exact ⟨p1.1, p1.2.1, p1.2.2, p2⟩
    · exact ⟨0, fun q => absurd q hφ⟩
  choose m hm using one
  obtain ⟨n₀, hn₀⟩ := (Φ.image m).bddAbove
  refine ⟨n₀, fun S _ X A hA lam hl Y n r hn hr hr' hY o φ hφ => ?_⟩
  exact hm φ hφ S X A hA lam hl Y n r
    ((hn₀ (Finset.mem_coe.2 (Finset.mem_image_of_mem m hφ))).trans hn) hr hr' hY o

/-! ### The tests -/

section Tests

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)
  {A : ℝ → ℝ} {t₀ D F κ Z : ℝ} {U : Band → ℕ → RecordZ × RecordZ → ℝ}

/-- The dyadic radii of `indices` lie in [n^ξ, n^e]. -/
lemma radius_mem {ξ e n : ℝ} (hn : 1 ≤ n) (he : 0 ≤ e) {j : ℕ} (hj : j ∈ indices ξ e n) :
    n ^ ξ ≤ radius j ∧ radius j ≤ n ^ e := by
  have hn0 : 0 < n := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn
  obtain ⟨h₁, h₃⟩ := Finset.mem_Ico.1 hj
  have k₁ := (div_le_iff₀ h2).1 (Nat.ceil_le.1 h₁)
  have k₂ := (le_div_iff₀ h2).1
    ((Nat.le_floor_iff (by positivity)).1 (Nat.lt_succ_iff.1 h₃))
  have hr : radius j = Real.exp (j * Real.log 2) := by
    unfold radius
    rw [Real.exp_natCast_mul, Real.exp_log two_pos]
  rw [hr, Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hn0]
  exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩

/-- **Few radii fail**, from the first half of `UniformShellCount`. -/
lemma few_missed (hU : ShellReaders X A t₀ D F U) {ξ e η n J : ℝ}
    (H : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (V : Band → ℕ → Ω → ℝ), (∀ I j, Measurable (V I j)) → iIndepFun (fun I ω j => V I j ω) P →
        (∀ I y, 1 ≤ y → P.real {ω | ∃ j, y < V I j ω} ≤ F * Real.exp (-y)) →
          P.real {ω | ¬ ∃ J₀ : Finset ℕ, J₀ ⊆ indices ξ e n ∧
            (J₀.card : ℝ) ≤ η * (indices ξ e n).card ∧ ∀ j ∈ indices ξ e n, j ∉ J₀ →
              ∀ I, V I j ω ≤ shellAllowance κ Z (radius j) (span I)} ≤ n ^ (-J)) :
    (copiesLaw X).real (shellsMissed X U κ Z ξ e η n) ≤ n ^ (-J) :=
  H Copies (copiesLaw X) (fun I j z => U I j (ageRead X I z))
    (fun I j => (hU.measurable I j).comp (hU.read I)) hU.independent hU.tail

/-- **One shell seldom fails**, from the second half of `UniformShellCount`. -/
lemma shell_fails (hU : ShellReaders X A t₀ D F U) (I : Band) (i : ℕ) (hZ : 1 ≤ Z)
    (H : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (V : ℕ → Ω → ℝ),
      (∀ y, 1 ≤ y → P.real {ω | ∃ j, y < V j ω} ≤ F * Real.exp (-y)) →
        ∀ (Z : ℝ) (I : Band) (i : ℕ), 1 ≤ Z → P.real {ω | ∃ j, radius i * span I ≤ radius j ∧
          shellAllowance κ Z (radius j) (span I) < V j ω} ≤ F * Real.exp (-(Z * radius i ^ κ))) :
    (copiesLaw X).real {z | ∃ j, radius i * span I ≤ radius j ∧ z ∉ shellTest X U κ Z I j} ≤
      F * Real.exp (-(Z * radius i ^ κ)) := by
  have h := H Copies (copiesLaw X) (fun j z => U I j (ageRead X I z)) (hU.tail I) Z I i hZ
  simpa only [shellTest, mem_ofPred_eq, not_le] using h

end Tests

/-- **The shell tests** with constants common to all fractions. -/
theorem shellTests (hs : UniformShell.{v}) (hc : UniformShellCount.{0})
    (hr : UniformGoodRadius.{v}) : UniformShellTests.{v} := by
  obtain ⟨t₀, G, h₀, hG, hs⟩ := hs
  obtain ⟨ε, t₁, hε, hε', ht₁, hr⟩ := hr
  obtain ⟨k, r₀, hk, hr₀, hs⟩ := hs ε hε hε'
  obtain ⟨C, F, hC, hF, hs⟩ := hs (max r₀ t₁) (le_max_left _ _)
  refine ⟨t₀, h₀, fun ξ e P η J hξ he hP hη hη' hJ => ?_⟩
  obtain ⟨κ, hκ, hr⟩ := hr t₀ ε (max r₀ t₁) C G k h₀ hε le_rfl (hr₀.trans (le_max_left _ _))
    (le_max_right _ _) hC hG hk ξ P hξ (he.trans hP)
  obtain ⟨hcount, hshell⟩ := hc F κ hF hκ
  obtain ⟨Z, n₀, hZ, hn₀, hcount⟩ := hcount ξ e η J hξ he hη hη' hJ
  obtain ⟨E, hE⟩ := tested_of_radius
    (hr κ Z 8 (1 / 16) hκ le_rfl hZ (by norm_num) (by norm_num))
  have hE' : ∀ (Φ : Finset (ℝ × ℝ × ℝ)) (h : ℝ), ∃ n₁ : ℝ,
      (∀ φ ∈ Φ, 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2) → 0 < h →
        (∀ φ ∈ Φ, h ≤ E.δ φ.1 φ.2.1 φ.2.2) →
          ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ), ScaleFrom X t₀ A →
            ∀ lam : ℝ, Supports X (A (max r₀ t₁) ^ 2 / max r₀ t₁) lam →
              ∀ (Y : AxisZ) (n r : ℝ), n₁ ≤ n → n ^ ξ ≤ r → r ≤ n ^ P →
                GoodField X A t₀ (A (max r₀ t₁) ^ 2 / max r₀ t₁) lam ε C G k κ Z r Y →
                  CutTested E Φ (cutUnits X r (A r)) (rawSpeed X) h (n ^ P / X.α) (n ^ P) Y := by
    intro Φ h
    by_cases hyp : (∀ φ ∈ Φ, 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2) ∧ 0 < h ∧
        ∀ φ ∈ Φ, h ≤ E.δ φ.1 φ.2.1 φ.2.2
    · obtain ⟨n₁, h₁⟩ := hE Φ hyp.1 h hyp.2.1 hyp.2.2
      exact ⟨n₁, fun _ _ _ => h₁⟩
    · exact ⟨0, fun a b c => absurd ⟨a, b, c⟩ hyp⟩
  choose n₁ hn₁ using hE'
  refine ⟨F, κ, Z, n₀, E, fun Φ h => max 1 (n₁ Φ h), hF, hκ, hZ, hn₀, fun S _ X => ?_⟩
  obtain ⟨hA₀, hs⟩ := hs S X
  refine ⟨hA₀, fun A hA D hD => ?_⟩
  obtain ⟨⟨lam, hl⟩, hs⟩ := hs A hA
  obtain ⟨U, hU, hw⟩ := hs lam hl D hD
  refine ⟨U, hU, fun n hn => few_missed X hU fun Ω _ P _ V h₁ h₂ h₃ =>
      hcount Ω P V h₁ h₂ h₃ Z n le_rfl hn,
    fun I i => shell_fails X hU I i hZ hshell, ?_⟩
  filter_upwards [hw] with w hw
  intro z Φ hΦ h hh hs n hn j hj good L hL i
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  obtain ⟨hj₁, hj₂⟩ := radius_mem hn1 (hξ.trans he).le hj
  exact hn₁ Φ h hΦ hh hs S X A hA lam hl _ n (radius j) ((le_max_right _ _).trans hn) hj₁
    (hj₂.trans (Real.rpow_le_rpow_of_exponent_le hn1 hP.le))
    (good_sides X hA hC hG hU hw good L i hL)

/-- D11: the supply of the shell tests. -/
theorem shellTestsSupply : ShellTestsSupply.{v} := shellTests

end TetrominoDeposition.Mix.ShellTests
