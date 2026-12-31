/- Le Chen. R4. Nested tests. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.ExteriorWeights

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

namespace Watch
open AnchorTestCount

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {g : ℝ → ℝ} {s : Schedule} {d : Data}
  {ρ ζ τ K q σ γ t b₀ : ℝ} {i j k : ℕ} {z y : Cut}

abbrev Family := ℕ → Cut → Set Counts

structure CountsAt (P : Measure Ω) (N : Ω → Counts) (s : Schedule) (S : Scales)
    (d : Data) (ρ K : ℝ) (G E : Family) : Prop where
  mG : ∀ j z, MeasurableSet (G j z)
  mE : ∀ j z, MeasurableSet (E j z)
  data : ∀ j ∈ scales ρ d.n, ∀ z ∈ mesh S d ρ (radius j),
    Local (rect d S (radius j) z) (G j z) ∧ 9/10 ≤ P.real {ω | N ω ∈ G j z} ∧
      ∀ n, good n → (n ∈ E j z ↔ n ∈ G j z ∧ (Q s S d j z).Encounter S n s.v s.C)
  moment : ∀ j ∈ scales ρ d.n, ∀ (I : Finset Cut), I ⊆ mesh S d ρ (radius j) →
    ∀ f, Measurable f → Off N (fun i u => ∃ z ∈ I, rect d S (radius j) z i u) f →
      (∫⁻ ω, f ω * (∑ z ∈ I, hit N (E j z) ω)^2 ∂P) ≤ ENNReal.ofReal K * ∫⁻ ω, f ω ∂P

structure BadAt (P : Measure Ω) (N : Ω → Counts) (s : Schedule) (S : Scales)
    (d : Data) (ρ τ σ : ℝ) (F : Family) : Prop where
  meas : ∀ j z, MeasurableSet (F j z)
  data : ∀ j ∈ scales ρ d.n, ∀ z ∈ mesh S d ρ (radius j),
    (∀ n, good n → (n ∈ F j z ↔ AnchorCylinder.Fail (Q s S d j z) n σ (s.w/20))) ∧
      ∀ f, Measurable f → Off N (region (Q s S d j z)) f →
        (∫⁻ ω, f ω * hit N (F j z) ω ∂P) ≤ ENNReal.ofReal τ * ∫⁻ ω, f ω ∂P

lemma tests (hs : S.Physical g) (s : Schedule) (h : AnchorTestCount.Law.{u} S s.v) :
    ∃ K t : ℝ, 0 < K ∧ 1 ≤ t ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ d ρ, Room S d ρ t →
        ∃ G E, CountsAt P N s S d ρ K G E := by
  obtain ⟨K,t,hK,ht,hc⟩ := h s.C s.cost
  refine ⟨K,t,hK,ht,?_⟩
  intro Ω _ P _ N hN d ρ hr
  have h' := fun j (hj : j ∈ scales ρ d.n) => hc _ (hr j hj).1 d s.D s.margin
  choose! G E hm hp using h'
  let read := fun (G : Family) j z => if j ∈ scales ρ d.n then G j z else ∅
  refine ⟨read G,read E,?_,?_,?_,?_⟩
  · intro j z
    by_cases hj : j ∈ scales ρ d.n
    · simpa [read,hj] using (hm j hj z).1
    · simp [read,hj]
  · intro j z
    by_cases hj : j ∈ scales ρ d.n
    · simpa [read,hj] using (hm j hj z).2.2.1
    · simp [read,hj]
  · intro j hj z hz
    have ha := (hr j hj).2.2 z hz
    simp only [read,ite_eq_left hj]
    exact ⟨(hm j hj z).2.1,(hp j hj Ω P N hN).1 z ha,(hm j hj z).2.2.2 ha⟩
  · intro j hj I hi f hf ho
    have hw := hs.W_pos (Variables.radius_pos j)
    have ha : Packed d S (radius j) I :=
      ⟨fun z hz => (hr j hj).2.2 z (hi hz),fun _ hz _ hy =>
        mesh_sep (Variables.radius_pos j) hw (hi hz) (hi hy)⟩
    simp only [read,ite_eq_left hj]
    exact (hp j hj Ω P N hN).2 I ha f hf ho

end Watch

end TetrominoDeposition.Sh.Refill
