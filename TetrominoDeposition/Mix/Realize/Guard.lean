/-
Le Chen. The locality of the shell tests under the operations, and the
independence of the guards at radii of one parity. Book, Chapter 19. After
`Exchange/Radii/Guard`, `Trust` and `Patch`.
-/
module

public import TetrominoDeposition.Mix.Realize.Tests
public import TetrominoDeposition.Mix.Realize.Parity
public import TetrominoDeposition.Exchange.Radii.Trust

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Mix.Realize

open Ages (Diagram)
open Exchange Exchange.Radii
open Shells
open Shells.Variables (side Band)
open Cell (AxisZ RecordZ Copies Horizon Tag)
open Graphical (Counts)
open Match (hole Adds SameStrips)

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {H₀ : ℝ → ℝ}
  {U : Band → ℕ → RecordZ × RecordZ → ℝ} {κ Z t₀ D F : ℝ}

/-- The radii of levels that decrease strictly fall by the factor 4 in two steps. -/
lemma levels_fall {m : ℕ} {l : Fin m → ℕ} (hl : StrictAnti l) (i j : Fin m)
    (h : i.val + 2 ≤ j.val) : 4 * ageRadius X (l j) ≤ ageRadius X (l i) := by
  have hk : i.val + 1 < m := by omega
  have h1 : l ⟨i.val+1, hk⟩ < l i := hl (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  have h2 : l j < l ⟨i.val+1, hk⟩ := hl (show i.val + 1 < j.val by omega)
  have h3 : (2:ℝ) ^ (l j + 2) ≤ 2 ^ l i := pow_le_pow_right₀ one_le_two (by omega)
  unfold ageRadius Shells.Variables.radius
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ X.pos.le
  rw [pow_add] at h3
  linarith

section Change

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs} {r h : ℝ} {l : ℕ} {J : Set ℕ}
  {R : Type} [MeasurableSpace R] {pts : Clock × Clock → R → Bool → Set (ℝ × Tag)}
  {c : Clock × Clock → R → Clock × Clock} {b b' : Horizon}

/-- The guard of the Patch has the locality of the clause `outside`. -/
theorem guard_reads (hC : Translates C) (op : Operations C A G swap fill) (hl : 1 ≤ l)
    (hr : r = ageRadius X l) (hh : h < 1/2) (x y : Pairs)
    (hf : ∀ f, fill (hole (ageScales X H₀) r D h) x f = fill (hole (ageScales X H₀) r D h) y f) :
    x ∈ view C A ⁻¹' ageStrips X U κ Z l J ↔ y ∈ view C A ⁻¹' ageStrips X U κ Z l J := by
  have h0 : 0 < r := by rw [hr]; exact ageRadius_pos l
  refine same_test op (fun z _ z' _ _ hs => ?_) hf
  have hs' : SameStrips r (lens hC A z.1 z.2) (lens hC A z'.1 z'.2) := strips_same h0 hh hs
  refine strips_reads hl (view_regular hC A z) (view_regular hC A z') fun k t p h1 h2 => ?_
  rw [← hr] at h1 h2
  have := hs' k t h1.le h2 p
  cases k <;> exact this

/-- The clause `Locality.earlier` for one larger radius 2^j, whose hole b' contains the
launches of the change. The shell test there is `inside`, less a null set E. -/
theorem earlier_kept (hC : Translates C) (op : Operations C A G swap fill)
    (H : Adds (ageScales X H₀) r D pts c) (hW : 0 ≤ (ageScales X H₀).W r) (hl : 1 ≤ l)
    (hr : r = ageRadius X l)
    (hb : hole (ageScales X H₀) r D 2 ≤ b') {j : ℕ} (hj : j ∈ J)
    {ν : Measure (Clock × Clock)} {T : Set Pairs} {E : Set Pairs} {z : Pairs × R} (hE : z.1 ∈ E)
    (hE' : renewed ν (fill b) T (output hC A fill (hole (ageScales X H₀) r D 2) c) z ∈ E)
    (g : z.1 ∈ view C A ⁻¹' ageStrips X U κ Z l J)
    (g' : renewed ν (fill b) T (output hC A fill (hole (ageScales X H₀) r D 2) c) z ∈
      view C A ⁻¹' ageStrips X U κ Z l J) :
    let y := renewed ν (fill b) T (output hC A fill (hole (ageScales X H₀) r D 2) c) z
    (∀ f, fill b' z.1 f = fill b' y f) ∧
      (z.1 ∈ view C A ⁻¹' ageInside X U κ Z h j ∩ E ↔
        y ∈ view C A ⁻¹' ageInside X U κ Z h j ∩ E) := by
  intro y
  rcases renewed_or (ν := ν) (fill := fill b) (T := T)
    (out := output hC A fill (hole (ageScales X H₀) r D 2) c) z with e | e
  · have e' : y = z.1 := e
    rw [e']
    exact ⟨fun _ => rfl, Iff.rfl⟩
  · have e' : y = output hC A fill (hole (ageScales X H₀) r D 2) c z := e
    refine ⟨fun f => by rw [e']; exact output_fills hC op H hW hb z f, ?_⟩
    refine and_congr (inside_kept hl hj (view_regular hC A z.1) (view_regular hC A y)
      (fun k t p ht => ?_) g g') ⟨fun _ => hE', fun _ => hE⟩
    rw [e']
    rw [← hr] at ht
    exact (output_far hC H z k fun h => ht ⟨h.1, h.2.1⟩).symm

/-- The inner shell tests have the locality asked of T. -/
theorem inside_reads (hC : Translates C) {j : ℕ}
    (hj : r = ageRadius X j) (hr : 0 < r) (hh : h < 1/2) (x y : Pairs)
    (hs : ∀ k t e, |t| ≤ r/2 →
      (Launch (side k (view C A x)) t e ↔ Launch (side k (view C A y)) t e)) :
    view C A x ∈ ageInside X U κ Z h j → view C A y ∈ ageInside X U κ Z h j := by
  subst hj
  exact (inside_same (view_regular hC A x) (view_regular hC A y)
    fun k t p ht => hs k t p (by nlinarith)).1

/-- The outer shell tests have the locality asked of the outer event. -/
theorem outside_reads (op : Operations C A G swap fill) {j e : ℕ}
    (hj : r = ageRadius X j) (he : h * Shells.Variables.radius j = Shells.Variables.radius e)
    (x y : Pairs)
    (hf : ∀ f, fill (hole (ageScales X H₀) r D h) x f = fill (hole (ageScales X H₀) r D h) y f) :
    x ∈ view C A ⁻¹' ageOutside X U κ Z h j ↔ y ∈ view C A ⁻¹' ageOutside X U κ Z h j := by
  subst hj
  exact same_test op (fun _ _ _ _ _ h4 => outside_same he h4) hf

end Change

section Cuts

variable {R : Type} [MeasurableSpace R] {ρ : Measure R} {q : ℝ}
  {c : Clock × Clock → R → Clock × Clock}

/-- For the guard this reads the four strips only, at every point. -/
theorem trusted_reads {l : ℕ} {J : Set ℕ}
    {pts : Clock × Clock → R → Bool → Set (ℝ × Tag)}
    (hl : 1 ≤ l) (H : Adds (ageScales X H₀) (ageRadius X l) D pts c) {V V' : Clock × Clock}
    (hs : SameStrips (ageRadius X l) V V') :
    V ∈ trusted ρ c (ageStrips X U κ Z l J) q ↔ V' ∈ trusted ρ c (ageStrips X U κ Z l J) q := by
  have reg (V : Clock × Clock) (k : Bool) : RegularAxis (side k (values V)) := by
    cases k
    · exact V.2.2
    · exact V.1.2
  have key {P Q : Clock × Clock} (h : SameStrips (ageRadius X l) P Q) :
      values P ∈ ageStrips X U κ Z l J ↔ values Q ∈ ageStrips X U κ Z l J := by
    refine strips_reads hl (reg P) (reg Q) fun k t p h1 h2 => ?_
    have := h k t h1.le h2 p
    cases k <;> exact this
  have h2 (a : R) : SameStrips (ageRadius X l) (c V a) (c V' a) := fun k t h1 h2 p => by
    rw [H.adds, H.adds, hs k t h1 h2 p, H.reads V V' hs a]
  unfold trusted
  simp only [mem_ofPred_eq, key hs, key (h2 _)]

variable {α : unitInterval} {μ : Measure Clock} [IsProbabilityMeasure μ]
  {N : Clock → Counts} {B : Clock → Cell.Bits} {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ}
  {τ : Measure Cut} [IsProbabilityMeasure τ]

omit [IsProbabilityMeasure τ] in
/-- The clause `Locality.parity` from the parity statement. -/
theorem parity_clause (Rd : Reads α μ N B) (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2)) [SFinite ρ] {m : ℕ}
    {l : Fin m → ℕ} (hl : StrictAnti l) (h1 : ∀ i, 1 ≤ l i)
    (hU : ShellReaders X H₀ t₀ D F U) {J : Fin m → Set ℕ}
    {pts : Fin m → Clock × Clock → R → Bool → Set (ℝ × Tag)}
    {c : Fin m → Clock × Clock → R → Clock × Clock}
    (H : ∀ i, Adds (ageScales X H₀) (ageRadius X (l i)) D (pts i) (c i))
    {d : Fin m → Ordered.Attempt Pairs R}
    (hg : ∀ i, (d i).guard = view C A ⁻¹' ageStrips X U κ Z (l i) (J i))
    (ho : ∀ i, Measurable (d i).output)
    (h : ∀ i, ∀ᵐ o ∂τ.prod τ, ∀ᵐ Y ∂μ.prod μ, ∀ᵐ a ∂ρ,
      view C A ((d i).output ((o,Y),a)) = values (c i (lens hC A o Y) a)) :
    ∀ᵐ o ∂τ.prod τ, ∀ e : Fin 2, iIndepSet (fun i : Fin m => if i.val % 2 = e.val then
      Prod.mk o ⁻¹' ((d i).guardTest ρ q)ᶜ else ∅) (μ.prod μ) := by
  filter_upwards [ae_all_iff.2 h] with o ho' e
  let E (i : Fin m) : Set (Clock × Clock) := (trusted ρ (c i) (ageStrips X U κ Z (l i) (J i)) q)ᶜ
  have mE (i : Fin m) : MeasurableSet (E i) :=
    (trusted_meas (H i).meas (strips_meas hU _ _)).compl
  have mG (i : Fin m) : MeasurableSet (d i).guard := by
    rw [hg i]; exact Ops.view_meas hm A (strips_meas hU _ _)
  have mT (i : Fin m) : MeasurableSet ((d i).guardTest ρ q)ᶜ :=
    ((mG i).inter (measurable_measure_prodMk_left (ν := ρ) (ho i (mG i).compl)
      measurableSet_Iic)).compl
  have hi := parity Rd (fun i => ageRadius_pos (X := X) (l i)) (levels_fall hl) mE
    (fun i X Y hs => not_congr (trusted_reads (h1 i) (H i) hs)) e
  refine indep_carry (lens_law (A := A) Rd hC hm o) (fun i => ?_) (fun i => ?_) (fun i => ?_) hi
  · split_ifs
    exacts [mE i, MeasurableSet.empty]
  · split_ifs
    exacts [measurable_prodMk_left (mT i), MeasurableSet.empty]
  · filter_upwards [ho' i] with Y ha
    split_ifs
    · exact not_congr (guard_trusted hC (hg i) ha)
    · exact Iff.rfl

end Cuts

end TetrominoDeposition.Mix.Realize
