/-
Le Chen. Passage value on an open-right window Ioo s u and its maximum
hMaxB, built from DoubleRing.Before, with WbMeas measurability and equality
with hMax at cuts s in a ring-free gap below u.
-/

module
public import TetrominoDeposition.Exchange.PriceTable.DoubleMeas
public import TetrominoDeposition.Exchange.PriceIdentity.GBotConst

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

namespace PassBefore

lemma top_eq_of_cofinal {A B : Set ℤ} (hBA : B ⊆ A) (hAB : ∀ a ∈ A, ∃ b ∈ B, a ≤ b) :
    DoubleRing.top A = DoubleRing.top B := by
  have hne : A.Nonempty ↔ B.Nonempty :=
    ⟨fun ⟨q, hq⟩ => by obtain ⟨q', h, -⟩ := hAB q hq; exact ⟨q', h⟩,
     fun ⟨q, hq⟩ => ⟨q, hBA hq⟩⟩
  unfold DoubleRing.top
  rw [DoubleRing.sSup_cofinal hBA hAB]
  by_cases h : B.Nonempty
  · rw [ite_eq_left (hne.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hne.mp h), ite_eq_right h]

/-- Open-right window `Ioo s u` integer passage value from input `x` at `s` to output `y` at `u`. -/
def pO (n : Counts) (b : Bits) (s u : Time) (x y : ℤ) : WithBot ℤ :=
  DoubleRing.top {q : ℤ | ∃ cs, Route n (marks b) s y (Ioo s u) cs x q}

lemma pO_eq_top_before {n : Counts} {b : Bits} {s u : Time} (hn : good n) (hsu : s < u)
    (x y : ℤ) :
    pO n b s u x y = DoubleRing.top {v : ℤ | DoubleRing.Before n b s u y x v} := by
  unfold pO
  apply top_eq_of_cofinal
  · intro v hv
    obtain ⟨cs, hcs⟩ := DoubleRing.before_sound hn hv
    exact ⟨cs, hcs⟩
  · intro a ha
    obtain ⟨cs, hcs⟩ := ha
    obtain ⟨v, hv, hle⟩ := DoubleRing.before_dom hn hsu hcs
    exact ⟨v, hv, hle⟩

/-- Measurable level values of `pO` on good fields with positive moving upper clock cut. -/
lemma pO_level_meas {X : Type*} [MeasurableSpace X] {N : X → Counts} {B : X → Bits}
    (hN : Measurable N) (hB : Measurable B) (hg : ∀ ω, good (N ω))
    {f : X → ℝ} (hf : Measurable f) (hpos : ∀ ω, (0 : ℝ) < f ω) (x y : ℤ)
    (v : WithBot ℤ) :
    Measurable (fun ω : X => pO (N ω) (B ω) 0 (f ω).toNNReal x y = v) := by
  have htop := DoubleRing.top_value
    (Z := fun ω : X => {q : ℤ | DoubleRing.Before (N ω) (B ω) 0 (f ω).toNNReal y x q})
    (fun k => DoubleRing.before_value hN hB hg hf 0 y x k) v
  have hset : {ω : X | pO (N ω) (B ω) 0 (f ω).toNNReal x y = v} =
      {ω : X | DoubleRing.top {q : ℤ | DoubleRing.Before (N ω) (B ω) 0 (f ω).toNNReal y x q} = v} := by
    ext ω
    simp [pO_eq_top_before (hg ω) (Real.toNNReal_pos.mpr (hpos ω)) x y]
  exact measurableSet_setOfPred.mp (by rw [hset]; exact measurableSet_setOfPred.mpr htop)

/-- `WbMeas` on `univ` of the real reading of a discretely measurable `WithBot ℤ` field. -/
def wbOfDisc {X : Type*} [MeasurableSpace X] {f : X → WithBot ℤ}
    (hf : ∀ v : WithBot ℤ, Measurable (fun x => f x = v)) :
    WbMeas (Set.univ : Set X) (fun x => DoubleRing.real (f x)) where
  botS := {x : X | f x = ⊥}
  valR := fun x : X => ((WithBot.unbotD 0 (f x) : ℤ) : ℝ)
  bot_meas := measurableSet_setOfPred.mpr (hf ⊥)
  val_meas := by
    change Measurable (fun x : X => ((WithBot.unbotD 0 (f x) : ℤ) : ℝ))
    apply measurable_of_Iic
    intro c
    have hpre : (fun x : X => ((WithBot.unbotD 0 (f x) : ℤ) : ℝ)) ⁻¹' Set.Iic c =
        ({x : X | f x = ⊥} ∩ {x : X | (0 : ℝ) ≤ c}) ∪
          ⋃ k : ℤ, {x : X | f x = (k : WithBot ℤ) ∧ (k : ℝ) ≤ c} := by
      ext x
      cases h : f x with
      | bot => simp [h]
      | coe k' => simp [h]
    rw [hpre]
    apply MeasurableSet.union
    · apply MeasurableSet.inter (measurableSet_setOfPred.mpr (hf ⊥))
      exact measurableSet_setOfPred.mpr measurable_const
    · apply MeasurableSet.iUnion
      intro k
      apply measurableSet_setOfPred.mpr
      exact (hf (k : WithBot ℤ)).and measurable_const
  bot_iff := by
    intro x _
    change DoubleRing.real (f x) = ⊥ ↔ f x = ⊥
    cases h : f x with
    | bot => simp [DoubleRing.real, h]
    | coe k => simp [DoubleRing.real, h]
  val_eq := by
    intro x _
    change WithBot.unbotD 0 (DoubleRing.real (f x)) = ((WithBot.unbotD 0 (f x) : ℤ) : ℝ)
    cases h : f x with
    | bot => simp [DoubleRing.real, h]
    | coe k => simp [DoubleRing.real, h]

/-- Continuation maximum over open-right window `(0, u)`. -/
def hMaxB (n : Counts) (b : Bits) (u : Time) (y : ℤ) : WithBot ℝ :=
  sSup (Set.range (fun x : ℤ => DoubleRing.real (pO n b 0 u x y)))

def hMaxB_meas {X : Type*} [MeasurableSpace X] {N : X → Counts} {B : X → Bits}
    (hN : Measurable N) (hB : Measurable B) (hg : ∀ ω, good (N ω))
    {f : X → ℝ} (hf : Measurable f) (hpos : ∀ ω, (0 : ℝ) < f ω) (y : ℤ) :
    WbMeas (Set.univ : Set X) (fun ω => hMaxB (N ω) (B ω) (f ω).toNNReal y) := by
  have hbest : WbMeas (Set.univ : Set X) (fun ω => DoubleRing.real
      (DoubleRing.best (fun x : ℤ => pO (N ω) (B ω) 0 (f ω).toNNReal x y))) := by
    apply wbOfDisc
    intro v
    apply DoubleRing.best_value
    intro x0 v0
    exact pO_level_meas hN hB hg hf hpos x0 y v0
  apply hbest.congr
  intro ω _
  exact (DoubleRing.best_eq _).symm

lemma hMaxB_eq_hMax_of_quiet {n : Counts} {b : Bits} {u s : Time} (hn : good n)
    (hsu : s < u) (y : ℤ)
    (hno : ∀ v : Time, s < v → v < u → ¬ ring n y v) :
    hMaxB n b u y = PriceSample.hMax n b s y := by
  unfold hMaxB
  apply congrArg sSup
  apply congrArg Set.range
  funext x
  have hpo : pO n b 0 u x y = passage n (marks b) 0 s x y := by
    have hwin : ∀ v : Time, ring n y v → (v ∈ Ioc (0 : Time) s ↔ v ∈ Ioo (0 : Time) u) := by
      intro v hr
      constructor
      · rintro ⟨hv0, hvs⟩
        exact ⟨hv0, lt_of_le_of_lt hvs hsu⟩
      · rintro ⟨hv0, hvu⟩
        by_cases hvs : v ≤ s
        · exact ⟨hv0, hvs⟩
        · exact absurd hr (hno v (lt_of_not_ge hvs) hvu)
    have hset : {q : ℤ | ∃ cs, Route n (marks b) 0 y (Ioc (0 : Time) s) cs x q} =
        {q : ℤ | ∃ cs, Route n (marks b) 0 y (Ioo (0 : Time) u) cs x q} := by
      ext q
      exact exists_congr (fun cs => DoubleRing.route_window_site hwin)
    have htop : DoubleRing.top {q : ℤ | ∃ cs, Route n (marks b) 0 y (Ioc (0 : Time) s) cs x q} =
        passage n (marks b) 0 s x y := rfl
    unfold pO
    rw [← hset, htop]
  rw [hpo]
  rfl

end PassBefore

end TetrominoDeposition.Exchange.PriceIdentity
