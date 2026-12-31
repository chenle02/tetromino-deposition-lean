/-
Le Chen. The step comparison, second part: two independent steps of dyadic durations a and b act
on a Brownian profile as one step of duration a + b. `StepEvolution` has no joint law of steps, so
the middle maximum is taken on the product space. Compare `EqualCompose.lean`, for fields.
-/
module

public import TetrominoDeposition.Goe.StepEvolutionTarget
public import TetrominoDeposition.Goe.EqualCompose

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe.StepEqual

open Equal

/-! ### Dyadic durations -/

lemma dyadic_add {a b : ℝ} (ha : IsDyadic a) (hb : IsDyadic b) : IsDyadic (a + b) := by
  obtain ⟨m, j, rfl⟩ := ha
  obtain ⟨n, i, rfl⟩ := hb
  exact ⟨m * 2 ^ i + n * 2 ^ j, j + i, by push_cast; rw [pow_add]; field_simp⟩

lemma dyadic_mul (n : ℕ) {a : ℝ} (ha : IsDyadic a) : IsDyadic (n * a) := by
  obtain ⟨m, j, rfl⟩ := ha
  exact ⟨n * m, j, by push_cast; ring⟩

lemma dyadic_div (i : ℕ) {a : ℝ} (ha : IsDyadic a) : IsDyadic (a / 2 ^ i) := by
  obtain ⟨m, j, rfl⟩ := ha
  exact ⟨m, j + i, by rw [pow_add]; field_simp⟩

lemma dyadic_pow (q : ℕ) : IsDyadic (1 / 2 ^ q) := ⟨1, q, by simp⟩

lemma dyadic_sub_pow (q : ℕ) : IsDyadic (1 - 1 / 2 ^ q) :=
  ⟨2 ^ q - 1, q, by rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; field_simp⟩

/-! ### Two steps make one -/

/-- The output of the second step is the output of the combined kernel on the rational sites. -/
lemma out_compose {k₁ k₂ k₃ : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {y : ℝ} (ck : Continuous (uncurry k₁))
    (cH : Continuous H) (g : ∀ x, IsGreatest (range fun w => k₁ x w + k₂ w y) (k₃ x y))
    (b₁ : ∀ w, BddAbove (range fun x => H x + k₁ x w))
    (b₂ : BddAbove (range fun w => fullOutput k₁ H w + k₂ w y)) :
    fullOutput k₂ (fullOutput k₁ H) y = out k₃ H y := by
  have up (q : ℚ) : H q + k₃ q y ≤ fullOutput k₂ (fullOutput k₁ H) y := by
    obtain ⟨w, hw⟩ := (g q).1
    have h1 : H q + k₁ q w ≤ fullOutput k₁ H w := le_ciSup (b₁ w) (q : ℝ)
    have h2 : fullOutput k₁ H w + k₂ w y ≤ fullOutput k₂ (fullOutput k₁ H) y := le_ciSup b₂ w
    simp only at hw
    linarith
  refine le_antisymm (ciSup_le fun w => ?_) (ciSup_le up)
  rw [← le_sub_iff_add_le, full_eq_out ck cH]
  refine ciSup_le fun q => ?_
  have h1 := (g q).2 ⟨w, rfl⟩
  have h2 : H q + k₃ q y ≤ out k₃ H y :=
    le_ciSup (f := fun q : ℚ => H q + k₃ q y) ⟨_, by rintro _ ⟨q, rfl⟩; exact up q⟩ q
  simp only at h1
  linarith

/-- Two steps of durations a and b from any Brownian profile with a level have the law of the
step a + b, jointly with the input space. -/
def Joins {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ → Ω → ℝ → ℝ → ℝ) (a b : ℝ) :
    Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (R : X → ℝ → ℝ),
    Level μ R → Measurable R →
    IdentDistrib (fun q : Ω × (Ω × X) => (q.2.2, fullOutput (k b q.1)
        (fullOutput (k a q.2.1) (R q.2.2))))
      (fun p : Ω × X => (p.2, fullOutput (k (a + b) p.1) (R p.2)))
      (P.prod (P.prod μ)) (P.prod μ)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {k : ℝ → Ω → ℝ → ℝ → ℝ}

/-- **Two steps make one**, at dyadic durations. -/
theorem joins (e : StepEvolution P k 2) (sh : Steps P k) {a b : ℝ} (da : IsDyadic a)
    (db : IsDyadic b) (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ 1) : Joins P k a b := by
  intro X _ μ _ R h mR
  have a1 : a ≤ 1 := by linarith
  have b1 : b ≤ 1 := by linarith
  obtain ⟨att, law⟩ := e.composition a b da db ha hb hab
  obtain ⟨la, bda⟩ := h.step sh ha a1
  have bdb := (la.step sh hb b1).2
  let k₃ : Ω × Ω → ℝ → ℝ → ℝ := fun p x y => ⨆ w : ℝ, k a p.1 x w + k b p.2 w y
  let M : (ℝ → ℝ → ℝ) × X → X × (ℝ → ℝ) := fun z => (z.2, out z.1 (R z.2))
  have mM : Measurable M :=
    measurable_snd.prodMk (out_meas measurable_fst (mR.comp measurable_snd))
  have a₃ : AEMeasurable k₃ (P.prod P) := law.aemeasurable_fst
  have m₁ : AEMeasurable (k (a + b)) P := (e.measurable _ (add_pos ha hb)).aemeasurable
  -- the combined kernel beside the input
  have pair : IdentDistrib (Prod.map k₃ (id : X → X)) (Prod.map (k (a + b)) id)
      ((P.prod P).prod μ) (P.prod μ) := by
    refine ⟨a₃.comp_fst.prodMk measurable_snd.aemeasurable,
      m₁.comp_fst.prodMk measurable_snd.aemeasurable, ?_⟩
    have a := Measure.map_prod_map_of_aemeasurable (μa := P.prod P) (μc := μ) a₃ aemeasurable_id
    have b := Measure.map_prod_map_of_aemeasurable (μa := P) (μc := μ) m₁ aemeasurable_id
    rw [← a, ← b, law.map_eq]
  have sf := shuffle (P := P) (μ := μ)
  have mid := pair.comp mM
  have eL : (fun q : Ω × (Ω × X) => (q.2.2, fullOutput (k b q.1)
      (fullOutput (k a q.2.1) (R q.2.2)))) =ᵐ[P.prod (P.prod μ)]
      fun q => (M ∘ Prod.map k₃ id) ((q.2.1, q.1), q.2.2) := by
    filter_upwards [sf.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae att),
      ae_snd (P := P) bda, bdb, ae_snd (P := P) (ae_snd (P := P) h.cont)] with q h1 h2 h3 h4
    exact Prod.ext rfl (funext fun y => out_compose (e.continuous a ha q.2.1) h4
      (fun x => h1 x y) h2 (h3 y))
  have eR : (fun p : Ω × X => (p.2, fullOutput (k (a + b) p.1) (R p.2)))
      =ᵐ[P.prod μ] M ∘ Prod.map (k (a + b)) id := by
    filter_upwards [ae_snd (P := P) h.cont] with p hp
    exact Prod.ext rfl (funext fun y =>
      full_eq_out (e.continuous _ (add_pos ha hb) p.1) hp y)
  have aL : AEMeasurable (fun q : Ω × (Ω × X) => (M ∘ Prod.map k₃ id) ((q.2.1, q.1), q.2.2))
      (P.prod (P.prod μ)) :=
    mid.aemeasurable_fst.comp_quasiMeasurePreserving sf.quasiMeasurePreserving
  refine ⟨aL.congr eL.symm, mid.aemeasurable_snd.congr eR.symm, ?_⟩
  rw [Measure.map_congr eL, Measure.map_congr eR, ← mid.map_eq, ← sf.map_eq]
  rw [AEMeasurable.map_map_of_aemeasurable (by rw [sf.map_eq]; exact mid.aemeasurable_fst)
    sf.measurable.aemeasurable]
  rfl

end TetrominoDeposition.Goe.StepEqual
