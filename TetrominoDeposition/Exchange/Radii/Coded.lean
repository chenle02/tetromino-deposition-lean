/-
Le Chen. A function read from countably many discrete values satisfies every test
measurably. The two maxima and the three arrays of a system are of this kind, so the equality
and the presence of signatures are measurable. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Arrays
public import TetrominoDeposition.Exchange.PriceTable.DoubleMeas

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Graphical (Counts Time)
open PriceTable.DoubleRing (disc real best best_eq best_value sMax_eq pval_eq Values values_fixed
  values_from wb_value)

variable {Ω : Type*} [MeasurableSpace Ω] {α β : Type*}

/-- F is a function of one variable with countably many values, each an event. -/
def Coded (F : Ω → α) : Prop :=
  ∃ (γ : Type) (_ : Countable γ) (D : Ω → γ) (g : γ → α),
    (∀ v, Measurable fun ω => D ω = v) ∧ ∀ ω, F ω = g (D ω)

namespace Coded

variable {F : Ω → α} {H : Ω → β}

lemma test (h : Coded F) (p : α → Prop) : MeasurableSet {ω | p (F ω)} := by
  obtain ⟨γ, _, D, g, hD, he⟩ := h
  simp only [he]
  exact measurableSet_setOfPred.2 (disc hD fun v => p (g v))

lemma map (h : Coded F) (f : α → β) : Coded fun ω => f (F ω) := by
  obtain ⟨γ, i, D, g, hD, he⟩ := h
  exact ⟨γ, i, D, f ∘ g, hD, fun ω => congrArg f (he ω)⟩

lemma pair (h : Coded F) (h' : Coded H) : Coded fun ω => (F ω, H ω) := by
  obtain ⟨γ, _, D, g, hD, he⟩ := h
  obtain ⟨γ', _, D', g', hD', he'⟩ := h'
  refine ⟨γ × γ', inferInstance, fun ω => (D ω, D' ω), Prod.map g g', fun v => ?_, fun ω =>
    Prod.ext (he ω) (he' ω)⟩
  simp only [Prod.ext_iff]
  exact (hD v.1).and (hD' v.2)

lemma pi {n : ℕ} {F : Fin n → Ω → α} (h : ∀ k, Coded (F k)) : Coded fun ω k => F k ω := by
  choose γ i D g hD he using h
  refine ⟨∀ k, γ k, inferInstance, fun ω k => D k ω, fun v k => g k (v k), fun v => ?_, fun ω =>
    funext fun k => he k ω⟩
  simp only [funext_iff]
  exact Measurable.forall fun k => hD k (v k)

/-- A family of coded functions at a measurable site. -/
lemma at_site {F : Ω → ℤ → α} (h : ∀ y, Coded fun ω => F ω y) {k : Ω → ℤ} (hk : Measurable k) :
    Coded fun ω => F ω (k ω) := by
  choose γ i D g hD he using h
  refine ⟨Σ y, γ y, inferInstance, fun ω => ⟨k ω, D (k ω) ω⟩, fun v => g v.1 v.2, ?_, fun ω =>
    he _ ω⟩
  rintro ⟨y, v⟩
  have e : (fun ω => (⟨k ω, D (k ω) ω⟩ : Σ y, γ y) = ⟨y, v⟩) = fun ω => k ω = y ∧ D y ω = v := by
    funext ω
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
      generalize k ω = m at h1 h2
      subst h1
      exact ⟨rfl, eq_of_heq h2⟩
    · obtain ⟨h1, h2⟩ := h
      generalize k ω = m at h1
      subst h1
      rw [h2]
  rw [e]
  exact (measurableSet_setOfPred.1 (hk (measurableSet_singleton y))).and (hD y v)

lemma measurable [MeasurableSpace α] (h : Coded F) : Measurable F :=
  fun S _ => h.test (· ∈ S)

end Coded

lemma coded_real {F : Ω → WithBot ℤ} (h : ∀ v, Measurable fun ω => F ω = v) :
    Coded fun ω => real (F ω) := ⟨WithBot ℤ, inferInstance, F, real, h, fun _ => rfl⟩

/-! ### The arrays of a system -/

variable {N : Ω → Counts} {B : Ω → Cell.Bits} {f : Ω → ℝ}

lemma values_to (hN : Measurable N) (hB : Measurable B) (hg : ∀ x, Graphical.good (N x))
    (hf : Measurable f) : Values N B (fun _ => 0) fun x => (f x).toNNReal :=
  fun x y v => wb_value (PriceTable.pvalLWindowJ hN hB hf x y
    MeasurableSet.univ fun ω _ => hg ω) v

lemma sMax_coded (hN : Measurable N) (hB : Measurable B) (hg : ∀ x, Graphical.good (N x))
    (hor : Time) (i : ℤ) : Coded fun ω => PriceSample.sMax (N ω) (B ω) hor i := by
  simp only [sMax_eq]
  exact coded_real (best_value fun y v => values_fixed hN hB hg 0 hor y i v)

variable {s : Ω → System} {A : ℝ} {l : Ordered.Offers}

/-- A measurable family of systems with one horizon and one list, at good clocks. -/
structure Moving (s : Ω → System) (A : ℝ) (l : Ordered.Offers) : Prop where
  counts : Measurable fun ω => (s ω).counts
  bits : Measurable fun ω => (s ω).bits
  cut : Measurable fun ω => (s ω).cut
  hor : ∀ ω, (s ω).hor = A
  list : ∀ ω, (s ω).list = l
  good : ∀ ω, Graphical.good (s ω).counts

namespace Moving

variable (h : Moving s A l)

include h

lemma rest_meas : Measurable fun ω => (s ω).rest := by
  simp only [System.rest, h.hor]
  exact measurable_const.sub (measurable_fst.comp h.cut)

lemma best_coded (J : Bool) : Coded fun ω => (s ω).best J := by
  have hs (i : ℤ) := sMax_coded h.counts h.bits h.good A.toNNReal i
  cases J
  · simp only [System.best, h.hor, h.list]
    exact (hs l.j).map fun v => WithBot.unbotD 0 v
  · simp only [System.best, h.hor, h.list]
    exact (Coded.pi fun k => hs (l.site k)).map fun v => WithBot.unbotD 0
      (Finset.univ.sup fun k => ((l.offer k : ℝ) : WithBot ℝ) + v k)

lemma arrival_coded (u : ℝ) (J : Bool) (i : ℤ) : Coded fun ω => (s ω).arrival u J i := by
  have hv := values_from h.counts h.bits h.good (h.rest_meas.add_const u) A.toNNReal
  have hk : Measurable fun ω => i + (s ω).cut.2 :=
    measurable_const.add (measurable_snd.comp h.cut)
  have hp (j : ℤ) : Coded fun ω => PriceSample.pval (s ω).counts (s ω).bits
      ((s ω).rest + u).toNNReal A.toNNReal (i + (s ω).cut.2) j :=
    Coded.at_site (F := fun ω y => PriceSample.pval (s ω).counts (s ω).bits
      ((s ω).rest + u).toNNReal A.toNNReal y j) (fun y => coded_real fun v => hv y j v) hk
  cases J
  · simp only [System.arrival, h.hor, h.list]
    exact hp l.j
  · simp only [System.arrival, h.hor, h.list]
    exact (Coded.pi fun k => hp (l.site k)).map fun v =>
      Finset.univ.sup fun k => ((l.offer k : ℝ) : WithBot ℝ) + v k

lemma exit_coded (u : ℝ) (i : ℤ) : Coded fun ω => (s ω).exit u i := by
  have hv := values_to h.counts h.bits h.good (h.rest_meas.sub_const u)
  have hk : Measurable fun ω => i + (s ω).cut.2 :=
    measurable_const.add (measurable_snd.comp h.cut)
  refine Coded.at_site (F := fun ω y => PriceSample.hMax (s ω).counts (s ω).bits
    ((s ω).rest - u).toNNReal y) (fun y => ?_) hk
  have e (ω : Ω) : PriceSample.hMax (s ω).counts (s ω).bits ((s ω).rest - u).toNNReal y =
      real (best fun x => Cell.passage (s ω).counts (Cell.marks (s ω).bits) 0
        ((s ω).rest - u).toNNReal x y) := best_eq _
  simp only [e]
  exact coded_real (best_value fun x v => hv x y v)

end Moving

/-! ### Signatures -/

/-- One constant between two arrays, from pairs of entries. -/
lemma shift_iff {U : Set ℤ} {a b : ℤ → WithBot ℝ} :
    (∃ c : ℝ, ∀ i ∈ U, b i = a i + (c : WithBot ℝ)) ↔
      ∀ i ∈ U, ∀ j ∈ U, (a i = ⊥ ↔ b i = ⊥) ∧ a i + b j = a j + b i := by
  constructor
  · rintro ⟨c, hc⟩ i hi j hj
    rw [hc i hi, hc j hj]
    refine ⟨by simp [WithBot.add_eq_bot], ?_⟩
    rw [← add_assoc, ← add_assoc, add_comm (a i) (a j)]
  · intro h
    by_cases h0 : ∃ i ∈ U, a i ≠ ⊥
    · obtain ⟨i, hi, h1⟩ := h0
      have h2 : b i ≠ ⊥ := fun e => h1 ((h i hi i hi).1.2 e)
      obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.1 h1
      obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.1 h2
      refine ⟨y - x, fun j hj => ?_⟩
      have h3 := h j hj i hi
      cases ha : a j with
      | bot => rw [h3.1.1 ha, WithBot.bot_add]
      | coe z =>
        cases hb : b j with
        | bot => exact absurd (h3.1.2 hb) (by simp [ha])
        | coe w =>
          have h4 := h3.2
          rw [ha, hb, ← hx, ← hy, ← WithBot.coe_add, ← WithBot.coe_add] at h4
          have h5 : z + y = x + w := WithBot.coe_injective h4
          rw [← WithBot.coe_add]
          exact congrArg _ (by linarith)
    · push Not at h0
      exact ⟨0, fun i hi => by rw [(h i hi i hi).1.1 (h0 i hi), h0 i hi, WithBot.bot_add]⟩

lemma shift_test {U : Set ℤ} {a b : Ω → ℤ → WithBot ℝ} (ha : ∀ i, Coded fun ω => a ω i)
    (hb : ∀ i, Coded fun ω => b ω i) :
    MeasurableSet {ω | ∃ c : ℝ, ∀ i ∈ U, b ω i = a ω i + (c : WithBot ℝ)} := by
  simp only [shift_iff]
  refine Graphical.test_forall fun i => Graphical.test_imp (Graphical.test_const _)
    (Graphical.test_forall fun j => Graphical.test_imp (Graphical.test_const _) ?_)
  exact (((ha i).pair (hb i)).pair ((ha j).pair (hb j))).test fun v =>
    (v.1.1 = ⊥ ↔ v.1.2 = ⊥) ∧ v.1.1 + v.2.2 = v.2.1 + v.1.2

variable {t : Ω → System} {A' : ℝ} {l' : Ordered.Offers}

theorem signature_test (hs : Moving s A l) (ht : Moving t A' l') (V : WindowPair) :
    MeasurableSet {ω | signatureOf V (s ω) = signatureOf V (t ω)} := by
  simp only [signature_eq]
  exact (Graphical.test_forall fun J => shift_test (fun i => hs.arrival_coded V.u J i)
    fun i => ht.arrival_coded V.u J i).inter
      (shift_test (fun i => hs.exit_coded V.w i) fun i => ht.exit_coded V.w i)

theorem complete_test (hs : Moving s A l) (V : WindowPair) :
    MeasurableSet {ω | (signatureOf V (s ω)).Complete} := by
  simp only [signature_complete]
  exact (Graphical.test_forall fun J => Graphical.test_forall fun i =>
    Graphical.test_imp (Graphical.test_const (i ∈ V.first))
      ((hs.arrival_coded V.u J i).test (· ≠ ⊥))).inter
    (Graphical.test_forall fun i => Graphical.test_imp (Graphical.test_const (i ∈ V.second))
      ((hs.exit_coded V.w i).test (· ≠ ⊥)))

end TetrominoDeposition.Exchange.Radii
