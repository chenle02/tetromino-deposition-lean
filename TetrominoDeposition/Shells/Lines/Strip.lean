/-
Le Chen. The probabilistic part for one strip. The law of the changed systems, the input
event, and the set of successes with its conditional probability. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Built

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (Region)
open Insertion

universe v

theorem allowed_meas (D δ d : ℝ) (k₀ : ℕ) :
    MeasurableSet {l : Fin k₀ → Datum | Allowed D δ d l} := by
  have h₁ (i : Fin k₀) : Measurable fun l : Fin k₀ → Datum => (l i).1 :=
    (measurable_pi_apply i).fst
  have h₂ (i : Fin k₀) : Measurable fun l : Fin k₀ → Datum => (l i).2.1 :=
    (measurable_pi_apply i).snd.fst
  have h₃ (i : Fin k₀) : Measurable fun l : Fin k₀ → Datum => (l i).2.2 :=
    (measurable_pi_apply i).snd.snd
  have hab {x : (Fin k₀ → Datum) → ℝ} (h : Measurable x) : Measurable fun l => |x l| :=
    continuous_abs.measurable.comp h
  have a₁ (i : Fin k₀) : MeasurableSet {l : Fin k₀ → Datum |
      |(l i).1| ≤ D ∧ |(l i).2.1| ≤ D ∧ |(l i).2.1-(l i).1| ≤ D*d ∧ |(l i).2.2| ≤ D} :=
    (measurableSet_le (hab (h₁ i)) measurable_const).inter
      ((measurableSet_le (hab (h₂ i)) measurable_const).inter
        ((measurableSet_le (hab ((h₂ i).sub (h₁ i))) measurable_const).inter
          (measurableSet_le (hab (h₃ i)) measurable_const)))
  have a₂ (i j : Fin k₀) : MeasurableSet {l : Fin k₀ → Datum |
      (l i).1+δ ≤ (l j).1 ∧ (l i).2.1+δ ≤ (l j).2.1} :=
    (measurableSet_le ((h₁ i).add_const δ) (h₁ j)).inter
      (measurableSet_le ((h₂ i).add_const δ) (h₂ j))
  have : {l : Fin k₀ → Datum | Allowed D δ d l} =
      (⋂ i, {l | |(l i).1| ≤ D ∧ |(l i).2.1| ≤ D ∧ |(l i).2.1-(l i).1| ≤ D*d ∧ |(l i).2.2| ≤ D}) ∩
        ⋂ i, ⋂ j, ⋂ _ : i < j, {l | (l i).1+δ ≤ (l j).1 ∧ (l i).2.1+δ ≤ (l j).2.1} := by
    ext l
    simp only [Allowed,mem_ofPred_eq,mem_inter_iff,mem_iInter]
  rw [this]
  exact (MeasurableSet.iInter a₁).inter
    (.iInter fun i => .iInter fun j => .iInter fun _ => a₂ i j)

/-- A lower bound for the measure in ℝ, for at most 2^n collections. -/
theorem success_real {V : Type} [MeasurableSpace V] {ρ : Measure V} [IsProbabilityMeasure ρ]
    {E : Set V} {m n : ℕ} {C : ℝ} (hm : 0 < m) (hmn : m ≤ 2^n) (hC : 2*2^n ≤ C)
    (h : 2⁻¹*(m:ℝ≥0∞)⁻¹ ≤ ρ E) : 1/C ≤ ρ.real E := by
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have h₁ : (2:ℝ)*m ≤ C := (mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) zero_le_two).trans hC
  have h₂ : (2⁻¹*(m:ℝ≥0∞)⁻¹).toReal = 1/(2*m) := by
    rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_inv,ENNReal.toReal_natCast]
    simp [mul_comm]
  calc 1/C ≤ 1/(2*m) := one_div_le_one_div_of_le (by positivity) h₁
    _ = _ := h₂.symm
    _ ≤ _ := ENNReal.toReal_mono (by finiteness) h

variable {I : Type} [Fintype I] [DecidableEq I] {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {f : Ω → AxisZ} {read : Reader} {k : Request → Rule}
  {q : I → Request} {o : I → Origin} {Q : Region} {a s v w g d t D δ B C η : ℝ} {K : ℕ}
  {O : Set AxisZ} {T : Set (Clock × Seeds I)} {pick : Datum → ℕ → Bool → I} {y : Datum → ℕ → ℤ}
  {τ : Datum → ℕ → ℝ} {Post : ∀ k₀, (Fin k₀ → Datum) → Clock → Seeds I × Finset I → Prop}

/-- The conclusions for all coupled systems, from the facts for one system. -/
theorem on_strip (hf : Measurable f)
    (hq : ∀ b, ∀ᵐ ω ∂P, RegularAxis (f ω) ∧ ∀ z, ¬ Launch (f ω) b z) (he : Extraction read)
    (hc : FiniteChanges.{v} P f (P.map f) read k q) (hr : ∀ i, 0 < (q i).band.span)
    (hQ : ∀ i x z, Insertion.Inside (q i).band (o i) x z → x ∈ Ioo Q.lo Q.hi ∧ z ∈ Q.sites)
    (hs : 0 ≤ s) (hlo : Q.lo = a) (hhi : a+K*s = Q.hi) (hB : 1 ≤ B)
    (hm : ∀ i, (mass (P.map f) read (q i))⁻¹ ≤ ENNReal.ofReal B)
    (hO : MeasurableSet O) (hOl : (Region.mk Q.lo Q.hi univ).Local (fun X => X ∈ O))
    (hOp : P.real {ω | f ω ∉ O} ≤ η/8) (hT : MeasurableSet T)
    (hTl : ∀ X Y : Clock, Agree (Region.mk Q.lo Q.hi univ) X.1 Y.1 → ∀ x,
      ((X,x) ∈ T ↔ (Y,x) ∈ T))
    (hTp : ∀ θ : Measure Clock, θ.map Subtype.val = P.map f →
      (θ.prod (uniforms I)).real T ≤ η/16) (hη : 0 < η)
    (hC₁ : B^Fintype.card I ≤ C) (hC₂ : 2*2^Fintype.card I ≤ C)
    (hp : ∀ n e i, MeasurableSet {l | pick l n e = i}) (hy : ∀ n, Measurable fun l => y l n)
    (hτ : ∀ n, Measurable fun l => τ l n)
    (hl : ∀ (k₀ : ℕ) (l : Fin k₀ → Datum), Allowed D δ d l →
      Placed K pick a s w g d t q o l ∧ (∀ e, Compatible q o (picked (K := K) pick l e)) ∧
        ∀ i, ∀ n < K, tube w g d t (l i) n ⊆ Q.sites)
    (hpost : ∀ (k₀ : ℕ) (l : Fin k₀ → Datum) (X : Clock) (x : Seeds I) (J : Finset I),
      Allowed D δ d l → X ∈ calm read a s K O → (X,x) ∉ T →
      Right K pick (Test a s v w g d t y τ) read k q o X l x J →
      Applies read k q o J X.1 x → Post k₀ l X (x,J)) :
    ∃ L : Finset (Finset I), IsProbabilityMeasure ((uniforms I).prod (drawn L)) ∧
    ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 4 →
    ∀ (Θ : Measure (ι → Clock)) [IsProbabilityMeasure Θ], Coupled Θ (P.map f) Q →
      (∀ᵐ Z ∂Θ, ∀ i j, Agree Q (Z i).1 (Z j).1) →
      (∀ᵐ w ∂Θ.prod ((uniforms I).prod (drawn L)), ∀ i,
        Adds (points Q read k q o (w.1 i) w.2) (w.1 i) (act read k q o (w.1 i) w.2)) ∧
      (Θ.prod ((uniforms I).prod (drawn L))).map (fun w i => act read k q o (w.1 i) w.2) ≤
        ENNReal.ofReal C • Θ ∧
      ∃ G : Set (ι → Clock), MeasurableSet G ∧ 1-η ≤ Θ.real G ∧
        (∀ Z Z', (∀ i, Agree (Region.mk Q.lo Q.hi univ) (Z i).1 (Z' i).1) → (Z ∈ G ↔ Z' ∈ G)) ∧
        ∀ k₀ : ℕ, ∃ A : Set ((ι → Clock) × (Fin k₀ → Datum) × Seeds I × Finset I),
          MeasurableSet A ∧ (∀ w ∈ A, ∀ i, Post k₀ w.2.1 (w.1 i) w.2.2) ∧
            ∀ᵐ Z ∂Θ, Z ∈ G → ∀ l : Fin k₀ → Datum, Allowed D δ d l →
              1/C ≤ ((uniforms I).prod (drawn L)).real {x | (Z,l,x) ∈ A} := by
  classical
  let L : Finset (Finset I) := Finset.univ.filter fun J => Compatible q o J
  have hLm {J : Finset I} : J ∈ L ↔ Compatible q o J := by simp [L]
  have hL : L.Nonempty := ⟨∅,hLm.mpr fun i hi => absurd hi (Finset.notMem_empty i)⟩
  have hLc : L.card ≤ 2^Fintype.card I := by
    simpa using Finset.card_le_univ L
  have : IsProbabilityMeasure (uniforms I) := seeds_prob
  have : IsProbabilityMeasure (drawn L) := drawn_prob hL
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hpres : MeasurePreserving f P (P.map f) := hf.measurePreserving P
  refine ⟨L,inferInstance,fun ι _ hι Θ _ hΘ hag => ?_⟩
  have hchange : Change Q (points Q read k q o) (act read k q o) := act_change hc.1 he hr hQ
  have hden := hΘ.change (ρ := (uniforms I).prod (drawn L)) hchange
    (K := ENNReal.ofReal C) fun θ hθ => by
      refine act_density (L := {J | J ∈ L}) hc hpres hθ drawn_mem (fun J hJ => ⟨hLm.mp hJ,?_⟩) hQ
      exact (density_le hB hm J).trans (ENNReal.ofReal_le_ofReal hC₁)
  have hcalm := calm_meas (a := a) (s := s) (K := K) he hO
  have hOi (i : ι) : Θ.real {Z | Z i ∉ calm read a s K O} ≤ η/8 :=
    (calm_prob hf hq he hO (hΘ.marginal i)).trans hOp
  have hθi (i : ι) : (Θ.map fun Z => Z i).map Subtype.val = P.map f := by
    rw [Measure.map_map measurable_subtypeVal (measurable_pi_apply i)]
    exact hΘ.marginal i
  have hTi (i : ι) : (Θ.prod (uniforms I)).real {w | (w.1 i,w.2) ∈ T} ≤ η/16 := by
    have h₁ : (Θ.prod (uniforms I)).map (Prod.map (fun Z => Z i) id) =
        (Θ.map fun Z => Z i).prod (uniforms I) := by
      rw [← Measure.map_prod_map _ _ (measurable_pi_apply i) measurable_id,Measure.map_id]
    have h₂ := hTp _ (hθi i)
    rw [← h₁,Measure.real,Measure.map_apply ((measurable_pi_apply i).prodMap measurable_id) hT] at h₂
    exact h₂
  obtain ⟨hG,hGp⟩ := input_large (η := η) hT hcalm hι hOi hTi (by positivity) (by positivity)
    (by linarith)
  refine ⟨hden.1,hden.2,_,hG,hGp,fun Z Z' hZ => ?_,fun k₀ => ?_⟩
  · refine and_congr (forall_congr' fun i => ?_) (passing_congr fun x => ?_)
    · have := hZ i
      rw [hlo] at this hOl
      exact calm_agree he hs hhi hOl this
    · exact exists_congr fun i => hTl _ _ (hZ i) x
  · let R : Set (Clock × (Fin k₀ → Datum) × Seeds I × Finset I) :=
      {z | Right K pick (Test a s v w g d t y τ) read k q o z.1 z.2.1 z.2.2.1 z.2.2.2}
    have hR : MeasurableSet R := rightMeas.{v} I k₀ K pick a s v w g d t y τ read k q o hc.1 hp hy hτ
    refine ⟨successes ι read k q o L T (calm read a s K O) R {l | Allowed D δ d l},
      successes_meas hc.1 hT hcalm hR (allowed_meas D δ d k₀),?_,?_⟩
    · rintro ⟨Z,l,x,J⟩ ⟨h₁,-,h₂⟩ i
      obtain ⟨h₃,h₄,h₅,h₆⟩ := h₂ i
      exact hpost k₀ l (Z i) x J h₁ h₅ h₆ h₃ h₄
    · have hap : ∀ᵐ Z ∂Θ, ∀ᵐ x ∂uniforms I, ∀ i, ∀ J ∈ L, Applies read k q o J (Z i).1 x := by
        have h (i : ι) (J : Finset I) : ∀ᵐ w ∂Θ.prod (uniforms I),
            J ∈ L → Applies read k q o J (w.1 i).1 w.2 := ?_
        · exact Measure.ae_ae_of_ae_prod (ae_all_iff.mpr fun i => ae_all_iff.mpr (h i))
        by_cases hJ : J ∈ L
        · have h₁ : (Θ.prod (uniforms I)).map (Prod.map (fun Z => Z i) id) =
              (Θ.map fun Z => Z i).prod (uniforms I) := by
            rw [← Measure.map_prod_map _ _ (measurable_pi_apply i) measurable_id,Measure.map_id]
          have h₂ := applies_ae hc hpres (hθi i) (hLm.mp hJ)
          rw [← h₁] at h₂
          filter_upwards [ae_of_ae_map ((measurable_pi_apply i).prodMap
            measurable_id).aemeasurable h₂] with z hz _ using hz
        · exact .of_forall fun z h => absurd h hJ
      filter_upwards [hap,hag] with Z h₁ h₂ hZ l hA
      obtain ⟨g₁,g₂,g₃⟩ := hl k₀ l hA
      refine success_real hL.card_pos hLc hC₂ (success hc.1 hL hT hcalm hR
        (allowed_meas D δ d k₀) hZ.1 hZ.2 h₁ hA fun x hx => ?_)
      rcases isEmpty_or_nonempty ι with hι' | ⟨⟨i₀⟩⟩
      · obtain ⟨J,hJ⟩ := hL
        exact ⟨J,hJ,fun i => (hι'.false i).elim⟩
      · obtain ⟨J,hJ⟩ := rightExists I k₀ K pick a s v w g d t y τ read k q o (Z i₀) l x hs g₁
          fun e => hx i₀ _ (hLm.mpr (g₂ e))
        have hJL : J ∈ L := by
          obtain ⟨e,rfl,-⟩ := hJ
          exact hLm.mpr (g₂ e)
        exact ⟨J,hJL,fun i => (rightShared I k₀ K pick a s v w g d t y τ read k q o Q (Z i₀) (Z i)
          l x J hs he hr hQ hlo.le hhi.le g₃ (h₂ i₀ i) (hx i₀ J hJL) (hx i J hJL)).mp hJ⟩

end TetrominoDeposition.Shells.Lines
