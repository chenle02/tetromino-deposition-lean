/-
Le Chen. Lower bounds for the cover events: translation, transfer and association. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FourCover.Events
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring.FourCover

open Graphical Confined Box Lift Shortfall

/-- Read the observation of the site x + z at the site x. -/
def shiftData (z : ℤ) (D : Data) : Data := fun o => D ((o.1.1 + z, o.1.2), o.2.1, o.2.2)

lemma shiftData_local (z : ℤ) (J : Set ℤ) (s t : Time) (n : Counts) (m : Cell.Bits) :
    shiftData z (localData J s t id n m) =
      localData ((· + z) ⁻¹' J) s t id (reCounts (Equiv.addRight z) n)
        (reBits (Equiv.addRight z) m) := by
  funext o
  rcases o with ⟨⟨x,e⟩,u,w⟩
  rfl

lemma reqD_shift (z : ℤ) (D : Data) (s : Time) (cs : List ℤ) (t : Time) (x q : ℤ) :
    reqD (shiftData z D) s cs t x q ↔ reqD D s cs t (x + z) q := by
  induction cs generalizing t x q with
  | nil => exact Iff.rfl
  | cons c cs ih =>
    simp only [reqD]
    refine exists_congr fun e => exists_congr fun r => ?_
    rw [ih,add_right_comm x c z]
    exact Iff.rfl

lemma visits_shift (x z : ℤ) (cs : List ℤ) : visits (x + z) cs = (visits x cs).map (· + z) := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    simp only [visits,List.map_cons]
    rw [add_right_comm x z c,ih]

lemma seen_shift (J : Set ℤ) (x z : ℤ) (cs : List ℤ) :
    seen x (visits x cs) ⊆ (· + z) ⁻¹' J ↔ seen (x + z) (visits (x + z) cs) ⊆ J := by
  rw [visits_shift]
  simp only [seen,subset_def,mem_ofPred_eq,mem_preimage,List.mem_cons,List.mem_map]
  constructor
  · intro h l hl
    rcases hl with rfl | ⟨l',hl',rfl⟩
    · exact h x (Or.inl rfl)
    · exact h l' (Or.inr hl')
  · intro h l hl
    rcases hl with rfl | hl
    · exact h _ (Or.inl rfl)
    · exact h _ (Or.inr ⟨l,hl,rfl⟩)

lemma shortTest_shift (z : ℤ) (J : Set ℤ) (s t : Time) (W h : ℝ) (D : Data) :
    shiftData z D ∈ shortTest ((· + z) ⁻¹' J) s t 0 W h ↔ D ∈ shortTest J s t z W h := by
  unfold shortTest
  simp only [mem_ofPred_eq]
  apply not_congr
  constructor
  · rintro ⟨x,q,cs,hx,hJ,hq,hr⟩
    refine ⟨x+z,q,cs,?_,(seen_shift J x z cs).mp hJ,hq,(reqD_shift z D s cs t x q).mp hr⟩
    push_cast
    simpa using hx
  · rintro ⟨x,q,cs,hx,hJ,hq,hr⟩
    have e : x - z + z = x := sub_add_cancel x z
    refine ⟨x-z,q,cs,?_,(seen_shift J (x-z) z cs).mpr (by rwa [e]),hq,
      (reqD_shift z D s cs t (x-z) q).mpr (by rwa [e])⟩
    push_cast
    simpa using hx

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval}

/-- The shortfall of the line input, translated to (s,t] and to the centre z,
bounds the confined local shortfall from below. -/
lemma short_lower (hm : MarkedClocks α P N M) {v δ t₁ : ℝ} {B p : ℝ → ℝ}
    (hb : Box.lineShortfall P N M v B δ t₁ p) {s t : Time} (hst : s ≤ t)
    (ht : t₁ ≤ (t:ℝ) - s) (J : Set ℤ) (z : ℤ) :
    let b := B ((t:ℝ) - s)
    p 1 ≤ P.real {ω | localData J s t id (N ω) (M ω) ∈
      shortTest J s t z (b^2) (v * ((t:ℝ) - s) - δ * b)} := by
  intro b
  set σ := Equiv.addRight z
  set J' := (· + z) ⁻¹' J
  set T := shortTest J' s t 0 (b^2) (v * ((t:ℝ) - s) - δ * b)
  have hm' := relabel_inputs σ hm
  have e1 : {ω | localData J s t id (N ω) (M ω) ∈
      shortTest J s t z (b^2) (v * ((t:ℝ) - s) - δ * b)} =
      {ω | localData J' s t id (reCounts σ (N ω)) (reBits σ (M ω)) ∈ T} := by
    ext ω
    simp only [mem_ofPred_eq,T,J',σ]
    rw [← shiftData_local,shortTest_shift]
  have hid : IdentDistrib (fun ω => localData J' s t id (reCounts σ (N ω)) (reBits σ (M ω)))
      (fun ω => localData J' s t id (N ω) (M ω)) P P :=
    (Cell.input_law hm' hm).comp (localData_meas J' s t id)
  have e2 : P {ω | localData J' s t id (reCounts σ (N ω)) (reBits σ (M ω)) ∈ T} =
      P {ω | localData J' s t id (N ω) (M ω) ∈ T} :=
    hid.measure_mem_eq (shortTest_meas _ _ _ _ _ _)
  have hae : {ω | blocked s t (1*b^2) (v*((t:ℝ)-s)-δ*b) (N ω) (M ω)} ≤ᵐ[P]
      {ω | localData J' s t id (N ω) (M ω) ∈ T} := by
    filter_upwards [regular_ae hm.1] with ω hn
    intro hbl
    apply (shortTest_iff hst hn (M ω)).mpr
    intro x y q V hx _ path
    exact hbl x y q V (by simpa using hx) path
  have htr := translated hm hb (D := 1) le_rfl hst ht
  calc p 1 ≤ P.real {ω | blocked s t (1*b^2) (v*((t:ℝ)-s)-δ*b) (N ω) (M ω)} := htr
    _ ≤ P.real {ω | localData J' s t id (N ω) (M ω) ∈ T} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)
    _ = _ := by rw [e1,measureReal_def,measureReal_def,e2]

/-- The box test holds on the event of all subintervals. -/
lemma box_lower (hm : MarkedClocks α P N M) (J : Set ℤ) {s t : Time} (hst : s ≤ t)
    {v d E : ℝ} (hv : 0 ≤ v)
    (hf : P.real {ω | ¬ allSubintervals J s t v d E (N ω) (M ω)} ≤ 1/2) :
    (1/2:ℝ) ≤ P.real {ω | localData J s t id (N ω) (M ω) ∈ boxTest J s t v d E} := by
  refine (except_half hf).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [regular_ae hm.1] with ω hn
  intro h
  exact (boxTest_iff J hst hv hn (M ω)).mpr (not_not.mp h)

/-- On an injective interval the ring reading has the law of the line reading. -/
lemma ring_prob (hm : MarkedClocks α P N M) (L : ℕ) [NeZero L] {a d : ℤ}
    (hinj : InjOn (fun z : ℤ => (z : ZMod L)) (Icc a d)) (s t : Time)
    {E : Set Data} (hE : MeasurableSet E) :
    P.real {ω | Cell.fieldOf (N ω) (M ω) ∈ {Y | ringData L (Icc a d) s t Y ∈ E}} =
      P.real {ω | localData (Icc a d) s t id (N ω) (M ω) ∈ E} := by
  obtain ⟨_,_,hid⟩ := localData_law (L := L) hinj s t hm hm
  rw [measureReal_def,measureReal_def]
  exact congrArg ENNReal.toReal (hid.measure_mem_eq hE).symm

/-- Association of the two decreasing tests on one interval. -/
lemma pair_lower (hm : MarkedClocks α P N M) (L : ℕ) (J : Set ℤ) (s t : Time)
    {E₁ E₂ : Set Data} (h₁ : MeasurableSet E₁) (h₂ : MeasurableSet E₂)
    (l₁ : ∀ D D' : Data, D ≤ D' → D' ∈ E₁ → D ∈ E₁)
    (l₂ : ∀ D D' : Data, D ≤ D' → D' ∈ E₂ → D ∈ E₂) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁)
    (hp₁ : q₁ ≤ P.real {ω | Cell.fieldOf (N ω) (M ω) ∈ {Y | ringData L J s t Y ∈ E₁}})
    (hp₂ : q₂ ≤ P.real {ω | Cell.fieldOf (N ω) (M ω) ∈ {Y | ringData L J s t Y ∈ E₂}}) :
    q₁ * q₂ ≤ P.real {ω | Cell.fieldOf (N ω) (M ω) ∈ {Y | ringData L J s t Y ∈ E₁ ∩ E₂}} := by
  let X := fun ω => Cell.fieldOf (N ω) (M ω)
  let D : Bool → Set Cell.ClockField := fun i => _root_.cond i {Y | ringData L J s t Y ∈ E₁}
    {Y | ringData L J s t Y ∈ E₂}
  have hD : ∀ i, MeasurableSet (D i) := by
    intro i
    cases i
    · exact ringData_meas L J s t h₂
    · exact ringData_meas L J s t h₁
  have hM : ∀ i, Cell.MonotoneByInsertion P α X false (D i) := by
    intro i
    cases i
    · exact ring_decreasing P α X L J s t l₂
    · exact ring_decreasing P α X L J s t l₁
  have assoc := (Cell.association α Ω P N M hm).2 Bool false D hD hM
  change (∏ i, P.real {ω | X ω ∈ D i}) ≤ P.real {ω | ∀ i, X ω ∈ D i} at assoc
  rw [Fintype.prod_bool] at assoc
  have hset : {ω | ∀ i, X ω ∈ D i} =
      {ω | Cell.fieldOf (N ω) (M ω) ∈ {Y | ringData L J s t Y ∈ E₁ ∩ E₂}} := by
    ext ω
    simp only [mem_ofPred_eq,Bool.forall_bool,D,_root_.cond,mem_inter_iff,X]
    exact and_comm
  rw [hset] at assoc
  have hq₂ : 0 ≤ q₂ ∨ q₂ < 0 := le_or_gt 0 q₂
  rcases hq₂ with hq₂ | hq₂
  · exact (mul_le_mul hp₁ hp₂ hq₂ measureReal_nonneg).trans assoc
  · exact (mul_nonpos_of_nonneg_of_nonpos hq₁ hq₂.le).trans measureReal_nonneg

/-- Association over all the centres. -/
lemma all_lower (hm : MarkedClocks α P N M) (cs : Finset ℤ) (G : ℤ → Set Cell.ClockField)
    (hG : ∀ z ∈ cs, MeasurableSet (G z))
    (hD : ∀ z ∈ cs, Cell.MonotoneByInsertion P α (fun ω => Cell.fieldOf (N ω) (M ω)) false (G z))
    {q₀ : ℝ} (hq : 0 ≤ q₀)
    (hp : ∀ z ∈ cs, q₀ ≤ P.real {ω | Cell.fieldOf (N ω) (M ω) ∈ G z}) :
    q₀ ^ cs.card ≤ P.real {ω | ∀ z ∈ cs, Cell.fieldOf (N ω) (M ω) ∈ G z} := by
  let X := fun ω => Cell.fieldOf (N ω) (M ω)
  let D : cs → Set Cell.ClockField := fun i => G i.val
  have assoc := (Cell.association α Ω P N M hm).2 cs false D (fun i => hG i.val i.property)
    (fun i => hD i.val i.property)
  change (∏ i, P.real {ω | X ω ∈ D i}) ≤ P.real {ω | ∀ i, X ω ∈ D i} at assoc
  have hset : {ω | ∀ i, X ω ∈ D i} = {ω | ∀ z ∈ cs, Cell.fieldOf (N ω) (M ω) ∈ G z} := by
    ext ω
    simp only [mem_ofPred_eq,Subtype.forall,D,X]
  rw [hset] at assoc
  refine le_trans ?_ assoc
  have hc : (∏ _i : cs, q₀) = q₀ ^ cs.card := by
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_coe]
  rw [← hc]
  exact Finset.prod_le_prod₀ (fun _ _ => hq) fun i _ => hp i.val i.property

end TetrominoDeposition.Ring.FourCover
