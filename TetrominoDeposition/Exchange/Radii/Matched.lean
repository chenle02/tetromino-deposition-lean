/-
Le Chen. The clause `Matching` over the list, for the family of patches, from the
conclusion of X10 at each radius and the tests of the two originals. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.ListTarget
public import TetrominoDeposition.Exchange.Radii.ChoiceTarget
public import TetrominoDeposition.Exchange.Radii.Served
import TetrominoDeposition.Exchange.Radii.Parity
import TetrominoDeposition.Exchange.OperationsLaws

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Shells.Variables (Scales Readers LocalTests)
open Cell (AxisZ Copies Horizon Tag)
open Graphical (Counts)
open Match (hole windows Adds Bounds Admitted Original SameStrips)

variable {α : unitInterval} {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {N : Clock → Counts}
  {B : Clock → Cell.Bits} {l : Bool → Ordered.Offers} {G : Set Pairs}
  {swap : Horizon → Pairs → Pairs} {fill : Horizon → Pairs → Clock × Clock → Pairs}
  {good : Set Clock} {μ : Measure Clock} [IsProbabilityMeasure μ] {τ : Measure Cut}
  [IsProbabilityMeasure τ] {R : Type} [MeasurableSpace R] {κ : Measure R}
  [IsProbabilityMeasure κ]

/-- The clause `Matching` over the list. The exceptional null sets Z go into `extra`. -/
theorem matching_list (Rd : Reads α μ N B) (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2)) (hF : Fine N B A good)
    (hgood : ∀ᵐ X ∂μ, X ∈ good)
    (op : Operations C A G swap fill) (law : OperationLaws C A G swap fill μ τ)
    {S : Scales} {vel : ℝ → ℝ} (phys : S.Physical vel) {U : Readers} {σ Z : ℝ} {P : Measure Copies}
    (hU : LocalTests S.B P U) {D h : ℝ} (hD : 1 ≤ D) (h0 : 0 < h) (hh : h < 1/2)
    {ρ : ℝ} {n b : ℕ} {wt : Ordered.Weights Pairs}
    {pts : Fin (Ordered.dyadicCount n ρ) → Clock × Clock → R → Bool → Set (ℝ × Tag)}
    {c : Fin (Ordered.dyadicCount n ρ) → Clock × Clock → R → Clock × Clock}
    (HA : ∀ i, Adds S (Variables.radius (level ρ n i)) D (pts i) (c i)) {M : ℝ} (hM : 0 ≤ M)
    (HM : ∀ i, ((μ.prod μ).prod κ).map (uncurry (c i)) ≤ ENNReal.ofReal M • μ.prod μ)
    {K V : Set Pairs} (hK : MeasurableSet K) (hK' : ∀ᵐ z ∂Ordered.jointLaw τ μ, z ∈ K)
    {g : Fin (Ordered.dyadicCount n ρ) → Set (Clock × Clock)} (hg : ∀ i, MeasurableSet (g i))
    (hs : ∀ i X Y, SameStrips (Variables.radius (level ρ n i)) X Y → (X ∈ g i ↔ Y ∈ g i))
    {ε : ℝ} (hε : ∀ i, 1 - ε^200 ≤ (μ.prod μ).real (g i))
    {E : Bounds} {Φ Φ' : Finset (ℝ × ℝ × ℝ)} (hΦ : Φ' ⊆ Φ) {v w D₀ ξ ξ' t q L : ℝ}
    {s : Fin (Ordered.dyadicCount n ρ) → ℝ} (hL : 0 < L)
    (hLt : ∀ i, 5*L ≤ t * S.B (Variables.radius (level ρ n i)))
    (HX : ∀ i, ∀ᵐ X ∂μ.prod μ, Rewards κ (c i) (g i) E Φ' S v (Variables.radius (level ρ n i))
      D h w D₀ ξ ξ' t (2*q) (s i) X)
    (hV : ∀ x ∈ V, ∀ k, 0 < (cutAt x k).1 ∧ (cutAt x k).1 < A)
    (HO : ∀ x ∈ V, ∀ i k, (systemAt C A N B l x k).Admissible →
      x ∉ unmet C A N B l S D₀ ξ ξ' w (Variables.radius (level ρ n i)) k →
        Original S (Variables.radius (level ρ n i)) D₀ ξ ξ' w t ((n : ℝ) ^ (6 : ℝ))
          (systemAt C A N B l x k)) :
    ∃ N₀ : Fin (Ordered.dyadicCount n ρ) → Set Pairs,
      ∀ (ready : Fin (Ordered.dyadicCount n ρ) → Set Pairs)
        (T : Ordered.Tests Pairs (Ordered.dyadicCount n ρ)),
        (∀ i, T.extra i = missed hC A (g i) (N₀ i)) →
        (∀ i, T.left i =
          unmet C A N B l S D₀ ξ ξ' w (Variables.radius (level ρ n i)) false) →
        (∀ i, T.right i =
          unmet C A N B l S D₀ ξ ξ' w (Variables.radius (level ρ n i)) true) →
        (∀ i x, x ∈ ready i ↔ x ∉ T.extra i ∧ x ∉ T.left i ∧ x ∉ T.right i) →
        Ordered.Matching (τ.prod τ) (μ.prod μ) (μ.prod μ) κ T
          (family hC A N B l good G μ swap fill wt S v D h w L U σ Z E Φ ρ n b c K V ready)
          (M+1) q ε := by
  have hr (i : Fin (Ordered.dyadicCount n ρ)) : 0 < Variables.radius (level ρ n i) := by
    unfold Variables.radius; positivity
  have hW (i : Fin (Ordered.dyadicCount n ρ)) : 0 ≤ S.W (Variables.radius (level ρ n i)) :=
    (pow_pos (phys.pos _ (hr i)) 2).le
  have hsm (i : Fin (Ordered.dyadicCount n ρ)) :
      hole S (Variables.radius (level ρ n i)) D h ≤ hole S (Variables.radius (level ρ n i)) D 1 :=
    hole_small (hr i).le (by linarith)
  have hTm (i : Fin (Ordered.dyadicCount n ρ)) :
      MeasurableSet (view C A ⁻¹' Variables.inside U σ Z D h (level ρ n i) ∩ K) :=
    (Ops.view_meas hm A (hU.split D hD σ Z h _).2.1).inter hK
  obtain ⟨C', -, hC', hl⟩ := axisShift.{0}
  have hsh (a : ℝ) (d : ℤ) :
      MeasurePreserving (C' a d) (μ.map Subtype.val) (μ.map Subtype.val) := by
    rw [Rd.law]; exact (hl α Clock μ N B Rd.clocks a d).1
  have main (i : Fin (Ordered.dyadicCount n ρ)) := success_ae (l := l) (good := good) (L := L)
    (K := (n : ℝ) ^ (6 : ℝ)) (w := w) Rd hC hm hF op law (hr i) h0 hh (hW i) (HA i) (HM i) (hTm i)
    (renews_ae hC (HA i) law (output_meas hC hm op (HA i).meas)
      (output_law hC hC' hm op (HA i).meas μ τ κ hsh (HM i)) hK' (inside_reads hC rfl (hr i) hh))
    (firm_ae Rd hF hgood hC hm op law (hsm i) rfl
      (mul_pos h0 (hr i)).le (fun j => by
        unfold hole
        split_ifs
        · exact le_rfl
        · exact zero_le)) hL (hLt i) (HX i)
  have firm (i : Fin (Ordered.dyadicCount n ρ)) := firm_ae (l := l) (τ := τ)
    (V := windows S (Variables.radius (level ρ n i)) D h w) Rd hF hgood hC hm op law
    (hsm i) rfl
      (mul_pos h0 (hr i)).le (fun j => by
        unfold hole
        split_ifs
        · exact le_rfl
        · exact zero_le)
  choose N₀ n1 n2 n3 using fun i => conull_meas ((main i).and (firm i))
  refine ⟨N₀, fun ready T e1 e2 e3 e4 => ⟨?_, e4, ?_, ?_⟩⟩
  · have := extra_clause paritySupply Rd hC hm (A := A) (l := level ρ n) (fun i j hij => by
      have := level_gap (ρ := ρ) (n := n) (b := 1) (Nat.succ_le_of_lt hij)
      omega) hg hs hε n1 n2
    rwa [show T.extra = _ from funext e1]
  · refine ae_of_all _ fun o i => ?_
    rw [ENNReal.ofReal_add hM zero_le_one, ENNReal.ofReal_one]
    exact density_clause Rd hC hm op (HA i).meas (HM i) (hTm i) o
  · intro i x hp hx hd
    obtain ⟨d1, d2, d3⟩ := (e4 i x).1 hd
    rw [e1] at d1
    obtain ⟨a1, a2⟩ := not_not.1 d1
    obtain ⟨b1, b2⟩ := n3 i x a2
    have adm (k : Bool) : (systemAt C A N B l x k).Admissible := by
      have := b2.2.1 k k
      simp only [arrange, ite_true] at this
      exact ready_admissible hF hC op ⟨b2.1, this, hV x hx k⟩
    have less {X : Copies}
        (hq : Admitted E Φ S v (Variables.radius (level ρ n i)) D h ((n : ℝ) ^ (6 : ℝ)) X) :
        Admitted E Φ' S v (Variables.radius (level ρ n i)) D h ((n : ℝ) ^ (6 : ℝ)) X :=
      fun k j => ⟨(hq k j).1, (hq k j).2.1, fun o φ hφ => (hq k j).2.2 o φ (hΦ hφ)⟩
    obtain ⟨H, h1, h2, h3⟩ := b1 a1 (fun k => HO x hx i k (adm k) (by
      cases k
      · rw [← e2]; exact d2
      · rw [← e3]; exact d3)) (less hp)
    exact ⟨H, h1, h2, fun a ha => ⟨(h3 a ha).1, (h3 a ha).2.mono fun f hf hq => hf (less hq)⟩⟩

end TetrominoDeposition.Exchange.Radii
