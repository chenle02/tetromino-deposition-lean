/-
Le Chen. Where the null sets go. The clauses of `Realized` that hold at every point leave
room for them: the shell event can leave out a null set that is invariant under all exchanges,
and the change does nothing at the exceptional exteriors.
-/
module

public import TetrominoDeposition.Exchange.OperationsTarget

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

open Cell (AxisZ Horizon)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A set of full measure contains a measurable one of full measure that is invariant, at every
point, under finitely many commuting exchanges. So a shell event can leave out a null set and
still satisfy `Nested` and `invariant`. -/
theorem invariant_conull (l : List (Ω → Ω)) (hp : ∀ s ∈ l, MeasurePreserving s P P)
    (h2 : ∀ s ∈ l, Involutive s) (hc : ∀ s ∈ l, ∀ t ∈ l, ∀ x, s (t x) = t (s x))
    {c : Set Ω} (h : ∀ᵐ x ∂P, x ∈ c) :
    ∃ c' ⊆ c, MeasurableSet c' ∧ (∀ᵐ x ∂P, x ∈ c') ∧ ∀ s ∈ l, ∀ x, s x ∈ c' ↔ x ∈ c' := by
  induction l with
  | nil =>
    obtain ⟨t,ht,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
    refine ⟨tᶜ,fun x hx => ?_,hm.compl,measure_eq_zero_iff_ae_notMem.mp h0,by simp⟩
    by_contra hn
    exact hx (ht hn)
  | cons s l ih =>
    obtain ⟨c₁,h1,hm,ha,hi⟩ := ih (fun t ht => hp t (List.mem_cons_of_mem _ ht))
      (fun t ht => h2 t (List.mem_cons_of_mem _ ht))
      (fun t ht u hu => hc t (List.mem_cons_of_mem _ ht) u (List.mem_cons_of_mem _ hu))
    have hs : s ∈ s :: l := List.mem_cons_self
    refine ⟨c₁ ∩ s ⁻¹' c₁,fun x hx => h1 hx.1,hm.inter ((hp s hs).measurable hm),
      ha.and ((hp s hs).quasiMeasurePreserving.ae ha),fun t ht x => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht'
    · simp only [mem_inter_iff,mem_preimage,h2 t hs x]
      exact and_comm
    · simp only [mem_inter_iff,mem_preimage]
      rw [hc s hs t ht x,hi t ht' x,hi t ht' (s x)]

/-- The points at which almost every filling lies in c. This set reads a point through its
fillings only, as `outside` asks, and has full measure. A change that does nothing off it
satisfies `fresh` at every point. -/
theorem exterior_conull {F : Type*} [MeasurableSpace F] {ν : Measure F} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure P] {fill : Ω → F → Ω}
    (hf : MeasurePreserving (uncurry fill) (P.prod ν) P) {c : Set Ω} (hm : MeasurableSet c)
    (h : ∀ᵐ x ∂P, x ∈ c) :
    MeasurableSet {x | ∀ᵐ f ∂ν, fill x f ∈ c} ∧ (∀ᵐ x ∂P, ∀ᵐ f ∂ν, fill x f ∈ c) ∧
      ∀ x y, (∀ f, fill x f = fill y f) →
        ((∀ᵐ f ∂ν, fill x f ∈ c) ↔ ∀ᵐ f ∂ν, fill y f ∈ c) := by
  refine ⟨?_,Measure.ae_ae_of_ae_prod (hf.quasiMeasurePreserving.ae h),fun x y e => by simp only [e]⟩
  have hk : MeasurableSet (uncurry fill ⁻¹' cᶜ) := hf.measurable hm.compl
  have := measurable_measure_prodMk_left (ν := ν) hk (measurableSet_singleton (0:ENNReal))
  exact this

omit [MeasurableSpace Ω] in
/-- `fresh` for a shell event A ∩ c, when the plain test A satisfies it: use the change on the
good exteriors and nothing elsewhere. -/
theorem fresh_keeps {F A : Type*} [MeasurableSpace F] {ν : Measure F} {fill : Ω → F → Ω}
    {out : Ω × A → Ω} {T c : Set Ω}
    (h : ∀ x a, ∀ᵐ f ∂ν, fill (out (x,a)) f ∈ T → fill x f ∈ T) :
    letI := Classical.dec
    let out' : Ω × A → Ω := fun z => if ∀ᵐ f ∂ν, fill z.1 f ∈ c then out z else z.1
    ∀ x a, ∀ᵐ f ∂ν, fill (out' (x,a)) f ∈ T ∩ c → fill x f ∈ T ∩ c := by
  intro out' x a
  by_cases hx : ∀ᵐ f ∂ν, fill x f ∈ c
  · have e : out' (x,a) = out (x,a) := ite_eq_left hx
    rw [e]
    filter_upwards [h x a,hx] with f h1 h2 h3
    exact ⟨h1 h3.1,h2⟩
  · have e : out' (x,a) = x := ite_eq_right hx
    rw [e]
    exact .of_forall fun f hf => hf

/-- The null set to leave out of the shell events: one set for finitely many holes, inside
the good set of X06, and kept at every point by all their exchanges. -/
theorem shell_conull {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {G : Set Pairs}
    {swap : Horizon → Pairs → Pairs} {fill : Horizon → Pairs → Clock × Clock → Pairs}
    {μ : Measure Clock} {τ : Measure Cut} (op : Operations C A G swap fill)
    (law : OperationLaws C A G swap fill μ τ) {m : ℕ} (b : Fin m → Horizon) {c : Set Pairs}
    (h : ∀ᵐ z ∂Ordered.jointLaw τ μ, z ∈ c) :
    ∃ c' ⊆ c ∩ G, MeasurableSet c' ∧ (∀ᵐ z ∂Ordered.jointLaw τ μ, z ∈ c') ∧
      ∀ i z, swap (b i) z ∈ c' ↔ z ∈ c' := by
  obtain ⟨c', h1, h2, h3, h4⟩ := invariant_conull (c := c ∩ G) (List.ofFn fun i => swap (b i))
    (by simp only [List.forall_mem_ofFn_iff]; exact fun i => law.swap_law _)
    (by simp only [List.forall_mem_ofFn_iff]; exact fun i => op.twice _)
    (by simp only [List.forall_mem_ofFn_iff]; exact fun i j => op.swaps _ _) (h.and law.full)
  simp only [List.forall_mem_ofFn_iff] at h4
  exact ⟨c', h1, h2, h3, h4⟩

end TetrominoDeposition.Exchange.Radii
