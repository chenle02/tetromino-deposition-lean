/-
Le Chen. The clause `Matching` over the list, from the matching of D10
at each radius. The exceptional null sets go into the tests `extra`. Book, Chapter 19. After
`Exchange/Radii/Extra` and `Exchange/Radii/Matched`.
-/
module

public import TetrominoDeposition.Mix.Realize.Interface
public import TetrominoDeposition.Mix.Realize.Guard
public import TetrominoDeposition.Mix.Realize.Holes
public import TetrominoDeposition.Mix.Realize.Answer
public import TetrominoDeposition.Exchange.Radii.Matched
public import TetrominoDeposition.Exchange.Radii.Pool

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Mix.Realize

open Ages (Diagram)
open Exchange
open Exchange.Radii hiding radius
open Shells
open Shells.Variables (Band radius)
open Cell (AxisZ RecordZ Copies Horizon Tag)
open Graphical (Counts)
open Exchange.Match (hole windows Bounds SameStrips Adds)

section Extra

variable {α : unitInterval} {μ : Measure Clock} [IsProbabilityMeasure μ] {N : Clock → Counts}
  {B : Clock → Cell.Bits} {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {τ : Measure Cut}

/-- The clause `extra`, for radii that need not be powers of 2. -/
theorem extra_rare (Rd : Reads α μ N B)
    (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2)) {m : ℕ}
    {s : Fin m → ℝ} (h0 : ∀ i, 0 < s i)
    (hl : ∀ i j : Fin m, i.val + 2 ≤ j.val → 4 * s j ≤ s i) {G : Fin m → Set (Clock × Clock)}
    (hG : ∀ i, MeasurableSet (G i))
    (hr : ∀ i X Y, SameStrips (s i) X Y → (X ∈ G i ↔ Y ∈ G i)) {ε : ℝ}
    (hε : ∀ i, 1 - ε^200 ≤ (μ.prod μ).real (G i)) {Z : Fin m → Set Pairs}
    (hZ : ∀ i, MeasurableSet (Z i)) (hZ' : ∀ i, ∀ᵐ z ∂Ordered.jointLaw τ μ, z ∈ Z i) :
    Ordered.CutTest (τ.prod τ) (μ.prod μ) ε fun i => missed hC A (G i) (Z i) := by
  have mE (i : Fin m) : MeasurableSet (missed hC A (G i) (Z i)) :=
    (((lens_meas hC hm (A := A)) (hG i)).inter (hZ i)).compl
  refine ⟨mE, ?_⟩
  filter_upwards [ae_all_iff.2 fun i => Measure.ae_ae_of_ae_prod (hZ' i)] with o ho
  have hv := lens_law (A := A) Rd hC hm o
  have key (i : Fin m) : ∀ᵐ X ∂μ.prod μ,
      X ∈ Prod.mk o ⁻¹' missed hC A (G i) (Z i) ↔ lens hC A o X ∈ (G i)ᶜ := by
    filter_upwards [ho i] with X hX
    exact not_congr ⟨fun h => h.1, fun h => ⟨h, hX⟩⟩
  refine ⟨fun i => ?_, fun e => ?_⟩
  · have h1 : (μ.prod μ) (Prod.mk o ⁻¹' missed hC A (G i) (Z i)) = (μ.prod μ) (G i)ᶜ := by
      rw [← hv.measure_preimage (hG i).compl.nullMeasurableSet]
      exact measure_congr ((key i).mono fun x hx => hx)
    rw [measureReal_def, h1, ← measureReal_def, probReal_compl_eq_one_sub (hG i)]
    linarith [hε i]
  · have hi := parity Rd h0 hl (E := fun i => (G i)ᶜ) (fun i => (hG i).compl)
      (fun i X Y hs => not_congr (hr i X Y hs)) e
    refine indep_carry hv (fun i => ?_) (fun i => ?_) (fun i => ?_) hi
    · split_ifs
      exacts [(hG i).compl, MeasurableSet.empty]
    · split_ifs
      exacts [measurable_prodMk_left (mE i), MeasurableSet.empty]
    · filter_upwards [key i] with X hX
      split_ifs
      · exact hX
      · exact Iff.rfl

end Extra

/-! ### The matching of D10 in the terms of the patch -/

section OneRadius

variable {X : Diagram Clock} {A : ℝ → ℝ} {D h w : ℝ} {j : ℕ}

/-- The test of the fields at the level j, with the paths of duration at most n^6/α. -/
def fieldTest (X : Diagram Clock) (A : ℝ → ℝ) (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (D h : ℝ)
    (n j : ℕ) (Z : Copies) : Prop :=
  CutAdmitted E Φ (cutUnits X (radius j) (A (radius j))) (rawSpeed X) D h
    ((n : ℝ) ^ (6 : ℝ) / X.α) ((n : ℝ) ^ (6 : ℝ)) Z

/-- The test of one original system at the level j. -/
def originTest (X : Diagram Clock) (A : ℝ → ℝ) (D₀ ξ ξ' w t : ℝ) (n j : ℕ) (s : System) : Prop :=
  CutOriginal (cutUnits X (radius j) (A (radius j))) D₀ ξ ξ' w t
    ((n : ℝ) ^ (6 : ℝ) / X.α) ((n : ℝ) ^ (6 : ℝ)) s

lemma fieldTest_less {E : Bounds} {Φ Φ' : Finset (ℝ × ℝ × ℝ)} (hΦ : Φ' ⊆ Φ) {n : ℕ} {Z : Copies}
    (H : fieldTest X A E Φ D h n j Z) : fieldTest X A E Φ' D h n j Z :=
  fun k l => ⟨(H k l).1, (H k l).2.1, fun o φ hφ => (H k l).2.2 o φ (hΦ hφ)⟩

lemma originTest_room {D₀ ξ ξ' t : ℝ} {n : ℕ} (s : System)
    (H : originTest X A D₀ ξ ξ' w t n j s) :
    8 * ageRadius X j ≤ s.cut.1 ∧ 8 * ageRadius X j ≤ s.rest := ⟨H.room.1, H.room.2.1⟩

/-- One level of the matching: the change c there, its law, the input test g and what it says. -/
structure LevelMatch (X : Diagram Clock) (A : ℝ → ℝ) (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ))
    (D₀ D ξ w ξ' h t ε q M L : ℝ) (n j : ℕ) {V : Type} [MeasurableSpace V] (θ : Measure V)
    (pts : Clock × Clock → V → Bool → Set (ℝ × Tag)) (c : Clock × Clock → V → Clock × Clock)
    (g : Set (Clock × Clock)) : Prop where
  adds : CutAdds (cutUnits X (radius j) (A (radius j))) D pts c
  law : ((X.law.prod X.law).prod θ).map (uncurry c) ≤ ENNReal.ofReal M • X.law.prod X.law
  meas : MeasurableSet g
  likely : 1 - ε ≤ (X.law.prod X.law).real g
  strips : ∀ Y Y', SameStrips (ageRadius X j) Y Y' → (Y ∈ g ↔ Y' ∈ g)
  answers : ∀ᵐ Y ∂X.law.prod X.law, Answers θ c g (fieldTest X A E Φ D h n j)
    (originTest X A D₀ ξ ξ' w t n j) (ageScales X A) (ageRadius X j) D h w q L Y

/-- The matching of D10 at the radius 2^j, for a slack L that is small there. -/
theorem level_match {E : Bounds} {Φ : Finset (ℝ × ℝ × ℝ)} {D₀ ξ ξ' t ε q M L : ℝ} {n : ℕ}
    (Rd : Reads X.α X.law X.N X.B) (hL : 0 < L) (hLt : 5 * L ≤ t * (A (radius j) / X.d))
    (H : CutMatch (filmLaw X) (rawSpeed X) (cutUnits X (radius j) (A (radius j))) E Φ D₀ D ξ w ξ'
      h t ε q M) :
    ∃ (V : Type) (_ : MeasurableSpace V) (θ : Measure V) (_ : IsProbabilityMeasure θ)
      (pts : Clock × Clock → V → Bool → Set (ℝ × Tag)) (c : Clock × Clock → V → Clock × Clock)
      (g : Set (Clock × Clock)), LevelMatch X A E Φ D₀ D ξ w ξ' h t ε q M L n j θ pts c g := by
  have := X.prob
  obtain ⟨σ, V, mV, θ, pθ, pts, c, h1, h2⟩ := H
  have hc : X.law.map Subtype.val = filmLaw X := by
    have hs := Cell.stored_meas X.clocks
    rw [Rd.law, filmLaw, film, Measure.map_prod_map _ _ hs hs]
  obtain ⟨h3, g, h4, h5, h6, h7⟩ := h2 X.law hc
  refine ⟨V, mV, θ, pθ, pts, c, g, h1, h3, h4, h5, h6, h7.mono fun Y hY hg s hs hP => ?_⟩
  obtain ⟨K, k1, k2, k3⟩ := hY hg L _ _ s hL hLt hs hP
  refine ⟨K, k1, k2, fun a ha f hf k i u u1 u2 u3 u4 u5 => ?_⟩
  have e1 : hole (ageScales X A) (ageRadius X j) D h =
      cutHole (cutUnits X (radius j) (A (radius j))) D h := hole_units A _ D h
  have e2 : hole (ageScales X A) (ageRadius X j) D 1 =
      cutHole (cutUnits X (radius j) (A (radius j))) D 1 := hole_units A _ D 1
  have e3 : windows (ageScales X A) (ageRadius X j) D h w =
      cutWindows (cutUnits X (radius j) (A (radius j))) D h w := windows_units A _ D h w
  rw [e1] at hf u5
  unfold Match.assigned at u5
  rw [e2] at u5
  rw [e3]
  exact (k3 a ha f hf k i u u1 u2 u3 u4 u5).1

/-- The same with the change read from another space of randomness. -/
lemma LevelMatch.drawn {E : Bounds} {Φ : Finset (ℝ × ℝ × ℝ)} {D₀ ξ ξ' t ε q M L : ℝ} {n : ℕ}
    {V V' : Type} [MeasurableSpace V] [MeasurableSpace V'] {θ : Measure V} {θ' : Measure V'}
    [SFinite θ] [SFinite θ'] {pts : Clock × Clock → V → Bool → Set (ℝ × Tag)}
    {c : Clock × Clock → V → Clock × Clock} {g : Set (Clock × Clock)} {f : V' → V}
    (hf : MeasurePreserving f θ' θ)
    (H : LevelMatch X A E Φ D₀ D ξ w ξ' h t ε q M L n j θ pts c g) :
    LevelMatch X A E Φ D₀ D ξ w ξ' h t ε q M L n j θ' (Exchange.Radii.drawn f pts)
      (Exchange.Radii.drawn f c) g := by
  have := X.prob
  refine
    { adds := ⟨H.adds.meas.comp (measurable_fst.prodMk (hf.measurable.comp measurable_snd)),
        fun Y Y' h a => H.adds.reads Y Y' h (f a), fun Y a k => H.adds.inside Y (f a) k,
        fun Y a k t z => H.adds.adds Y (f a) k t z⟩
      law := drawn_law hf H.adds.meas H.law
      meas := H.meas, likely := H.likely, strips := H.strips
      answers := H.answers.mono fun Y hY h1 s h2 h3 => ?_ }
  obtain ⟨K, m1, m2, m3⟩ := hY h1 s h2 h3
  exact ⟨f ⁻¹' K, hf.measurable m1, by rwa [hf.measure_preimage m1.nullMeasurableSet],
    fun a ha => m3 (f a) ha⟩

end OneRadius

/-! ### The list -/

/-- The clause `Matching` over the list. The exceptional null sets N₀ go into `extra`. -/
theorem age_matching {X : Diagram Clock} (Rd : Reads X.α X.law X.N X.B)
    {C : ℝ → ℤ → AxisZ → AxisZ} (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2)) {H : ℝ} {good : Set Clock}
    (hF : Fine X.N X.B H good) (hgood : ∀ᵐ Y ∂X.law, Y ∈ good) {G : Set Pairs}
    {swap : Horizon → Pairs → Pairs} {fill : Horizon → Pairs → Clock × Clock → Pairs}
    {τ : Measure Cut} [IsProbabilityMeasure τ] (op : Operations C H G swap fill)
    (law : OperationLaws C H G swap fill X.law τ) {A : ℝ → ℝ} {t₀ D F : ℝ}
    {U : Band → ℕ → RecordZ × RecordZ → ℝ} (hU : ShellReaders X A t₀ D F U) {κ Z h : ℝ}
    (h0 : 0 < h) (hh : h < 1/2) {ρ : ℝ} {n b : ℕ} {wt : Ordered.Weights Pairs}
    {l : Bool → Ordered.Offers} {R : Type} [MeasurableSpace R] {θ : Measure R}
    [IsProbabilityMeasure θ]
    {pts : Fin (Ordered.dyadicCount n ρ) → Clock × Clock → R → Bool → Set (ℝ × Tag)}
    {c : Fin (Ordered.dyadicCount n ρ) → Clock × Clock → R → Clock × Clock}
    {g : Fin (Ordered.dyadicCount n ρ) → Set (Clock × Clock)} {E : Bounds}
    {Φ Φ' : Finset (ℝ × ℝ × ℝ)} (hΦ : Φ' ⊆ Φ) {w D₀ ξ ξ' t q M L ε : ℝ} (hM : 0 ≤ M)
    (HL : ∀ i, LevelMatch X A E Φ' D₀ D ξ w ξ' h t (ε^200) (2*q) M L n (level ρ n i) θ
      (pts i) (c i) (g i))
    {K V : Set Pairs} (hK : MeasurableSet K) (hK' : ∀ᵐ z ∂Ordered.jointLaw τ X.law, z ∈ K)
    (hV : ∀ x ∈ V, ∀ k, 0 < (cutAt x k).1 ∧ (cutAt x k).1 < H)
    (HO : ∀ x ∈ V, ∀ i k, (systemAt C H X.N X.B l x k).Admissible →
      x ∉ unmetAt X C H l A D₀ ξ ξ' w k (level ρ n i) →
        originTest X A D₀ ξ ξ' w t n (level ρ n i) (systemAt C H X.N X.B l x k)) :
    ∃ N₀ : Fin (Ordered.dyadicCount n ρ) → Set Pairs,
      ∀ (ready : Fin (Ordered.dyadicCount n ρ) → Set Pairs)
        (T : Ordered.Tests Pairs (Ordered.dyadicCount n ρ)),
        (∀ i, T.extra i = missed hC H (g i) (N₀ i)) →
        (∀ i, T.left i = unmetAt X C H l A D₀ ξ ξ' w false (level ρ n i)) →
        (∀ i, T.right i = unmetAt X C H l A D₀ ξ ξ' w true (level ρ n i)) →
        (∀ i x, x ∈ ready i ↔ x ∉ T.extra i ∧ x ∉ T.left i ∧ x ∉ T.right i) →
        Ordered.Matching (τ.prod τ) (X.law.prod X.law) (X.law.prod X.law) θ T
          (agePatch X hC H l good G swap fill wt A D h w L U κ Z E Φ ρ n b c K V ready)
          (M+1) q ε := by
  have := X.prob
  have hr (i : Fin (Ordered.dyadicCount n ρ)) : 0 < ageRadius X (level ρ n i) := ageRadius_pos _
  have HA (i : Fin (Ordered.dyadicCount n ρ)) :
      Adds (ageScales X A) (ageRadius X (level ρ n i)) D (pts i) (c i) := adds_units (HL i).adds
  have hTm (i : Fin (Ordered.dyadicCount n ρ)) :
      MeasurableSet (view C H ⁻¹' ageInside X U κ Z h (level ρ n i) ∩ K) :=
    (Ops.view_meas hm H (inside_meas hU h _)).inter hK
  obtain ⟨C', -, hC', hl⟩ := axisShift.{0}
  have hsh (a : ℝ) (d : ℤ) :
      MeasurePreserving (C' a d) (X.law.map Subtype.val) (X.law.map Subtype.val) := by
    rw [Rd.law]; exact (hl X.α Clock X.law X.N X.B Rd.clocks a d).1
  have firm (i : Fin (Ordered.dyadicCount n ρ)) := firm_ae (l := l) (τ := τ)
    (V := windows (ageScales X A) (ageRadius X (level ρ n i)) D h w) Rd hF hgood hC hm op law
    (hole_small (S := ageScales X A) (D := D) (hr i).le (by linarith : h ≤ 1)) rfl
    (mul_pos h0 (hr i)).le (fun j => by
      unfold hole
      split_ifs
      · exact le_rfl
      · exact zero_le)
  have main (i : Fin (Ordered.dyadicCount n ρ)) := answer_ae (L := L) Rd hC hm hF op law (hr i)
    h0 hh (width_nonneg _) (HA i) (HL i).law (hTm i)
    (renews_ae hC (HA i) law (output_meas hC hm op (HA i).meas)
      (output_law hC hC' hm op (HA i).meas X.law τ θ hsh (HL i).law) hK'
      (inside_reads hC rfl (hr i) hh)) (firm i) originTest_room (HL i).answers
  choose N₀ n1 n2 n3 using fun i => conull_meas ((main i).and (firm i))
  refine ⟨N₀, fun ready T e1 e2 e3 e4 => ⟨?_, e4, ?_, ?_⟩⟩
  · have := extra_rare (A := H) (τ := τ) Rd hC hm (fun i => ageRadius_pos (X := X) (level ρ n i))
      (levels_fall (fun i j hij => by
        have := level_gap (ρ := ρ) (n := n) (b := 1) (Nat.succ_le_of_lt hij)
        omega)) (fun i => (HL i).meas) (fun i => (HL i).strips) (fun i => (HL i).likely) n1 n2
    rwa [show T.extra = _ from funext e1]
  · refine ae_of_all _ fun o i => ?_
    rw [ENNReal.ofReal_add hM zero_le_one, ENNReal.ofReal_one]
    exact density_clause Rd hC hm op (HA i).meas (HL i).law (hTm i) o
  · intro i x hp hx hd
    obtain ⟨d1, d2, d3⟩ := (e4 i x).1 hd
    rw [e1] at d1
    obtain ⟨a1, a2⟩ := not_not.1 d1
    obtain ⟨b1, b2⟩ := n3 i x a2
    have adm (k : Bool) : (systemAt C H X.N X.B l x k).Admissible := by
      have := b2.2.1 k k
      simp only [arrange, ite_true] at this
      exact ready_admissible hF hC op ⟨b2.1, this, hV x hx k⟩
    obtain ⟨J, h1, h2, h3⟩ := b1 a1 (fun k => HO x hx i k (adm k) (by
      cases k
      · rw [← e2]; exact d2
      · rw [← e3]; exact d3)) (fieldTest_less hΦ hp)
    exact ⟨J, h1, h2, fun a ha => ⟨(h3 a ha).1, (h3 a ha).2.mono fun f hf hq =>
      hf (fieldTest_less hΦ hq)⟩⟩

end TetrominoDeposition.Mix.Realize
