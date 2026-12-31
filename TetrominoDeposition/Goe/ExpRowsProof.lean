/-
Le Chen. L:goe-adjoint, part 1, for the reference field of T:goe-flat. Joint laws of two rows
and further independent variables, and one layer acting on them (part C1). Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.ExpLayerProof

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Measure

namespace TetrominoDeposition.Goe.ExpLayer

/-! ### Product measures over sums of index sets -/

instance elim_probability {α β : Type} (a : α → Measure ℝ) (b : β → Measure ℝ)
    [∀ i, IsProbabilityMeasure (a i)] [∀ i, IsProbabilityMeasure (b i)] (s : α ⊕ β) :
    IsProbabilityMeasure (Sum.elim a b s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

lemma elim_measurable {α β : Type} :
    Measurable fun p : (α → ℝ) × (β → ℝ) => (Sum.elim p.1 p.2 : α ⊕ β → ℝ) :=
  measurable_pi_iff.2 fun s => by cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

/-- A product over a sum of index sets is the product of the two products. -/
lemma glue_preserving {α β : Type} (a : α → Measure ℝ) (b : β → Measure ℝ)
    [∀ i, IsProbabilityMeasure (a i)] [∀ i, IsProbabilityMeasure (b i)] :
    MeasurePreserving (fun p : (α → ℝ) × (β → ℝ) => (Sum.elim p.1 p.2 : α ⊕ β → ℝ))
      ((infinitePi a).prod (infinitePi b)) (infinitePi (Sum.elim a b)) := by
  refine ⟨elim_measurable, eq_infinitePi _ fun s t ht => ?_⟩
  have box : (fun p : (α → ℝ) × (β → ℝ) => (Sum.elim p.1 p.2 : α ⊕ β → ℝ)) ⁻¹' (Set.pi s t) =
      (Set.pi s.toLeft fun i => t (.inl i)) ×ˢ (Set.pi s.toRight fun i => t (.inr i)) := by
    ext p
    simp [Set.mem_pi, Sum.forall]
  rw [map_apply elim_measurable (MeasurableSet.pi s.countable_toSet ht), box,
    prod_prod, infinitePi_pi _ fun i hi => ht _ (Finset.mem_toLeft.1 hi),
    infinitePi_pi _ fun i hi => ht _ (Finset.mem_toRight.1 hi),
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  rfl

/-- The two coordinates of a row of pairs. -/
def unzip {ι : Type} (x : ι → ℝ × ℝ) : ι ⊕ ι → ℝ := Sum.elim (fun i => (x i).1) fun i => (x i).2

/-- The row of pairs of two rows. -/
def zip {ι : Type} (x : ι ⊕ ι → ℝ) (i : ι) : ℝ × ℝ := (x (.inl i), x (.inr i))

lemma unzip_measurable {ι : Type} : Measurable (unzip (ι := ι)) :=
  measurable_pi_iff.2 fun s => by
    cases s <;> simp only [unzip, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

lemma zip_measurable {ι : Type} : Measurable (zip (ι := ι)) := by unfold zip; fun_prop

/-- Independent pairs with independent coordinates are two independent rows. -/
lemma unzip_preserving {ι : Type} (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    MeasurePreserving (unzip (ι := ι)) (infinitePi fun _ => μ.prod ν)
      (infinitePi (Sum.elim (fun _ => μ) fun _ => ν)) := by
  refine ⟨unzip_measurable, ?_⟩
  rw [← infinitePi_prod_infinitePi, map_map unzip_measurable (by fun_prop)]
  exact (glue_preserving (fun _ : ι => μ) fun _ => ν).map_eq

lemma zip_preserving {ι : Type} (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    MeasurePreserving (zip (ι := ι)) (infinitePi (Sum.elim (fun _ => μ) fun _ => ν))
      (infinitePi fun _ => μ.prod ν) := by
  refine ⟨zip_measurable, ?_⟩
  rw [← (unzip_preserving μ ν).map_eq, map_map zip_measurable unzip_measurable]
  exact map_id

/-! ### Two rows and further variables -/

/-- X has entries of law μ, Y has entries of law ν, Z has entries of laws κ, and all entries
together are independent. -/
def Joint {Ω R : Type} [MeasurableSpace Ω] (P : Measure Ω) (μ ν : Measure ℝ) (κ : R → Measure ℝ)
    (X Y : Ω → ℤ → ℝ) (Z : Ω → R → ℝ) : Prop :=
  HasLaw (fun ω => (Sum.elim (Sum.elim (X ω) (Y ω)) (Z ω) : (ℤ ⊕ ℤ) ⊕ R → ℝ))
    (infinitePi (Sum.elim (Sum.elim (fun _ => μ) fun _ => ν) κ)) P

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A joint product law is the laws of the entries and their independence. -/
lemma joint_iff [IsProbabilityMeasure P] {S : Type} [Countable S] {m : S → Measure ℝ}
    [∀ s, IsProbabilityMeasure (m s)] {X : S → Ω → ℝ} :
    HasLaw (fun ω s => X s ω) (infinitePi m) P ↔ (∀ s, HasLaw (X s) (m s) P) ∧ iIndepFun X P := by
  constructor
  · intro h
    have l (s) : HasLaw (X s) (m s) P := HasLaw.comp (Y := fun f : S → ℝ => f s)
      ⟨(measurable_pi_apply s).aemeasurable, infinitePi_map_eval m s⟩ h
    exact ⟨l, (iIndepFun_iff_hasLaw_Pi_infinitePi l h.aemeasurable).2 h⟩
  · rintro ⟨l, i⟩
    exact i.hasLaw_infinitePi l (aemeasurable_pi_iff.2 fun s => (l s).aemeasurable)

/-- A product law restricted along an injective map of the indices. -/
lemma law_precomp {S S' : Type} {m : S → Measure ℝ} [∀ s, IsProbabilityMeasure (m s)]
    {X : Ω → S → ℝ} (h : HasLaw X (infinitePi m) P) {f : S' → S} (hf : Function.Injective f) :
    HasLaw (fun ω s => X ω (f s)) (infinitePi fun s => m (f s)) P :=
  HasLaw.comp (Y := fun (x : S → ℝ) (s : S') => x (f s))
    ⟨(measurable_pi_iff.2 fun _ => measurable_pi_apply _).aemeasurable,
      map_infinitePi_infinitePi_of_inj hf⟩ h

variable {R : Type} {μ ν μ' ν' : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] {κ : R → Measure ℝ}
  [∀ r, IsProbabilityMeasure (κ r)] {X Y : Ω → ℤ → ℝ} {Z : Ω → R → ℝ}

/-- A map of pairs acts on the two rows at every site and leaves the other variables. -/
lemma Joint.map (h : Joint P μ ν κ X Y Z) {φ : ℝ × ℝ → ℝ × ℝ}
    (hφ : MeasurePreserving φ (μ.prod ν) (μ'.prod ν')) :
    Joint P μ' ν' κ (fun ω i => (φ (X ω i, Y ω i)).1) (fun ω i => (φ (X ω i, Y ω i)).2) Z := by
  have pairs : MeasurePreserving (fun (x : ℤ → ℝ × ℝ) i => φ (x i))
      (infinitePi fun _ => μ.prod ν) (infinitePi fun _ => μ'.prod ν') := by
    refine ⟨measurable_pi_iff.2 fun i => hφ.measurable.comp (measurable_pi_apply i), ?_⟩
    rw [infinitePi_map_pi _ fun _ => hφ.measurable]
    simp only [hφ.map_eq]
  have two := (unzip_preserving μ' ν').comp (pairs.comp (zip_preserving μ ν))
  let cut (x : (ℤ ⊕ ℤ) ⊕ R → ℝ) : (ℤ ⊕ ℤ → ℝ) × (R → ℝ) := (fun i => x (.inl i), fun r => x (.inr r))
  have mcut : Measurable cut := by fun_prop
  have hcut : MeasurePreserving cut
      (infinitePi (Sum.elim (Sum.elim (fun _ => μ) fun _ => ν) κ))
      ((infinitePi (Sum.elim (fun _ => μ) fun _ => ν)).prod (infinitePi κ)) := by
    refine ⟨mcut, ?_⟩
    rw [← (glue_preserving _ κ).map_eq, map_map mcut elim_measurable]
    exact map_id
  exact ((glue_preserving _ κ).comp ((two.prod (MeasurePreserving.id _)).comp hcut)).hasLaw.comp h

/-- Shifts of the two rows keep the joint law. -/
lemma Joint.shift (h : Joint P μ ν κ X Y Z) (a b : ℤ) :
    Joint P μ ν κ (fun ω i => X ω (i + a)) (fun ω i => Y ω (i + b)) Z := by
  have := law_precomp h (f := Sum.map (Sum.map (· + a) (· + b)) id)
    (((add_left_injective a).sumMap (add_left_injective b)).sumMap Function.injective_id)
  unfold Joint
  convert this using 1
  · funext ω s; rcases s with (i | i) | r <;> rfl
  · congr 1; funext s; rcases s with (i | i) | r <;> rfl

end

/-! ### One layer -/

variable {Ω R : Type} [MeasurableSpace Ω] {P : Measure Ω} {κ : R → Measure ℝ}
  [∀ r, IsProbabilityMeasure (κ r)] {W E : Ω → ℤ → ℝ} {Z : Ω → R → ℝ}

/-- The edge differences of a layer on a stationary row. -/
lemma edges {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    (h : Joint P (stepLaw ρ) (expMeasure 1) κ (fun ω => diff (W ω)) E Z) :
    Joint P (expMeasure ρ) (expMeasure (1 - ρ)) κ (fun ω i => up (W ω) (E ω) i - W ω i)
      (fun ω i => up (W ω) (E ω) i - W ω (i + 1)) Z := by
  have := exp_probability h0
  have := exp_probability (sub_pos.2 h1)
  have := exp_probability one_pos
  have := stepLaw_probability h0 h1
  convert h.map (join_preserving h0 h1) using 1
  · funext ω i
    simp only [up, join, diff]
    rcases le_total (W ω i) (W ω (i + 1)) with g | g
    · rw [max_eq_right g, max_eq_right (sub_nonneg.2 g)]; ring
    · rw [max_eq_left g, max_eq_left (sub_nonpos.2 g)]; ring
  · funext ω i
    simp only [up, join, diff]
    rcases le_total (W ω i) (W ω (i + 1)) with g | g
    · rw [max_eq_right g, max_eq_right (by linarith)]; ring
    · rw [max_eq_left g, max_eq_left (by linarith)]; ring

/-- One layer keeps the joint law, with its reverse weights in place of its weights. -/
lemma layer {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    (h : Joint P (stepLaw ρ) (expMeasure 1) κ (fun ω => diff (W ω)) E Z) :
    Joint P (stepLaw ρ) (expMeasure 1) κ (fun ω => diff (up (W ω) (E ω)))
      (fun ω => back (W ω) (E ω)) Z := by
  have := exp_probability h0
  have := exp_probability (sub_pos.2 h1)
  have := exp_probability one_pos
  have := stepLaw_probability h0 h1
  convert (((edges h0 h1 h).shift 1 0).map (split_preserving h0 h1)).shift 0 (-1) using 1
  · funext ω i
    simp only [split, diff, add_zero]
    ring
  · funext ω i
    simp only [split, back, neg_add_cancel_right, add_zero]
    rw [show i + -1 = i - 1 by ring, min_sub_sub_right]

/-! ### The target -/

lemma joint_of_rows [IsProbabilityMeasure P] {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {X Y : Ω → ℤ → ℝ} (h : TwoRows P μ ν X Y) :
    Joint P μ ν (fun e : Empty => e.elim) X Y fun _ e => e.elim := by
  have (e : Empty) : IsProbabilityMeasure (e.elim : Measure ℝ) := e.elim
  refine (joint_iff (X := fun s ω => Sum.elim (Sum.elim (X ω) (Y ω)) (fun e : Empty => e.elim) s)).2
    ⟨?_, ?_⟩
  · rintro ((i | i) | e)
    exacts [h.first i, h.second i, e.elim]
  · have inj : Function.Injective (Sum.elim id Empty.elim : (ℤ ⊕ ℤ) ⊕ Empty → ℤ ⊕ ℤ) := by
      rintro (a | a) (b | b) hab
      exacts [congrArg _ hab, b.elim, a.elim, a.elim]
    convert h.independent.precomp inj using 1
    funext s
    rcases s with s | e
    exacts [rfl, e.elim]

lemma rows_of_joint [IsProbabilityMeasure P] {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {X Y : Ω → ℤ → ℝ} (h : Joint P μ ν κ X Y Z) : TwoRows P μ ν X Y := by
  have h' := law_precomp h Sum.inl_injective
  have (s : ℤ ⊕ ℤ) : IsProbabilityMeasure
      (Sum.elim (Sum.elim (fun _ : ℤ => μ) fun _ : ℤ => ν) κ (.inl s)) := by infer_instance
  obtain ⟨l, i⟩ := (joint_iff (X := fun (s : ℤ ⊕ ℤ) ω => Sum.elim (X ω) (Y ω) s)).1 h'
  exact ⟨fun j => l (.inl j), fun j => l (.inr j), i⟩

/-- **C1, second statement.** One layer on a stationary row. -/
theorem rowRegroup : RowRegroupTarget := by
  intro ρ h0 h1 Ω _ P _ W E h
  have := exp_probability h0
  have := exp_probability (sub_pos.2 h1)
  have := exp_probability one_pos
  have := stepLaw_probability h0 h1
  have (e : Empty) : IsProbabilityMeasure (e.elim : Measure ℝ) := e.elim
  exact ⟨rows_of_joint (edges h0 h1 (joint_of_rows h)),
    rows_of_joint (layer h0 h1 (joint_of_rows h))⟩

end TetrominoDeposition.Goe.ExpLayer
