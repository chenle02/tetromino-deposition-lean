/-
Le Chen. Proof of SiteReturn, the chance: the return over the upper part of the slab and the
connection over the lower part read disjoint clocks, so both hold with at least half the
chance of the return. The exclusion of a large gain, from a wider set of starts. Book, Chapter
15.
-/
module

public import TetrominoDeposition.Cell.SiteReturnWinSet
public import TetrominoDeposition.Cell.CutIndependence

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical Competition SpatialTest BoxRedraw Return Slab

universe u

namespace SiteReturn

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- A test F of one region and the failure of a test G of a disjoint one. -/
lemma keep_chance (h : MarkedClocks α P N B) {A D : Tag → Set Time}
    (hd : ∀ p, Disjoint (A p) (D p)) {F G : Set ClockField} (hF : IsLocal A F) (hG : IsLocal D G)
    (hp : P.real {ω | fieldOf (N ω) (B ω) ∈ G} ≤ 1/2) :
    P.real {ω | fieldOf (N ω) (B ω) ∈ F} / 2 ≤ P.real {ω | fieldOf (N ω) (B ω) ∈ F \ G} := by
  obtain ⟨S₁,m₁,rfl⟩ := hF
  obtain ⟨S₂,m₂,rfl⟩ := hG
  have g := (region_pair h A D hd).measure_inter_preimage_eq_mul S₁ S₂ᶜ m₁ m₂.compl
  have e : P.real {ω | fieldOf (N ω) (B ω) ∈ region A ⁻¹' S₁ \ region D ⁻¹' S₂} =
      P.real {ω | fieldOf (N ω) (B ω) ∈ region A ⁻¹' S₁} *
        P.real ((region D ∘ clocksOf N B) ⁻¹' S₂)ᶜ := by
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal g
  have c : P.real ((region D ∘ clocksOf N B) ⁻¹' S₂)ᶜ =
      1 - P.real ((region D ∘ clocksOf N B) ⁻¹' S₂) :=
    probReal_compl_eq_one_sub (((region_meas D).comp (clocks_meas h)) m₂)
  have hp' : P.real ((region D ∘ clocksOf N B) ⁻¹' S₂) ≤ 1/2 := hp
  have p : 0 ≤ P.real {ω | fieldOf (N ω) (B ω) ∈ region A ⁻¹' S₁} := measureReal_nonneg
  rw [e, c]
  nlinarith

/-- One test G for all ends z within d of x. -/
theorem base_test {s₀ a c : Time} {x : ℤ} {w w' : ℕ} {b C₄ c₄ d p₁ : ℝ}
    (hup : ∃ F₁ : Set ClockField, IsLocal (box (s₀ + a + c) c x w) F₁ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        p₁ ≤ P.real {ω | fieldOf (N ω) (B ω) ∈ F₁} ∧
        ∀ᵐ ω ∂P, fieldOf (N ω) (B ω) ∈ F₁ →
          ∃ q : ℤ, Returns (N ω) (B ω) (s₀ + a) c x w q ∧
            (velocity P N (marks ∘ B) 0 + b) * c ≤ q)
    (hlow : ∃ F₂ : Set ClockField, IsLocal (box (s₀ + a) a x (C₄ * a)) F₂ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        P.real {ω | fieldOf (N ω) (B ω) ∈ F₂} ≤ 1/2 ∧
        ∀ᵐ ω ∂P, fieldOf (N ω) (B ω) ∉ F₂ →
          ConnectedSlab (N ω) (B ω) (velocity P N (marks ∘ B) 0) s₀ a x (c₄ * a) 1 C₄)
    (hc₄ : 0 ≤ c₄) (hw : w ≤ w') (hC : C₄ * a ≤ w') (hd : d ≤ c₄ * a)
    (hr : (1 + b) * a ≤ 0.03 * b * (a + c)) :
    ∃ G : Set ClockField, IsLocal (box (s₀ + (a + c)) (a + c) x w') G ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        p₁ / 2 ≤ P.real {ω | fieldOf (N ω) (B ω) ∈ G} ∧
        ∀ᵐ ω ∂P, fieldOf (N ω) (B ω) ∈ G → ∀ z : ℤ, |(z:ℝ) - x| ≤ d →
          ∃ q : ℤ, Reaches (N ω) (B ω) s₀ (a + c) x z w' q ∧
            (velocity P N (marks ∘ B) 0 + 0.97 * b) * ((a + c : Time) : ℝ) ≤ q := by
  obtain ⟨F₁,l₁,h₁⟩ := hup
  obtain ⟨F₂,l₂,h₂⟩ := hlow
  rw [box_strip] at l₁ l₂
  have hw' : (w:ℝ) ≤ w' := by exact_mod_cast hw
  refine ⟨F₁ \ F₂,?_,fun Ω _ P _ N B h => ⟨?_,?_⟩⟩
  · rw [box_strip]
    have g₁ := l₁.mono (A' := strip (near x w') s₀ (s₀ + (a + c))) fun p v hv =>
      ⟨le_trans (show |(p.1:ℝ) - x| ≤ w from hv.1) hw',
        lt_of_le_of_lt le_self_add hv.2.1,by rw [← add_assoc]; exact hv.2.2⟩
    have g₂ := l₂.mono (A' := strip (near x w') s₀ (s₀ + (a + c))) fun p v hv =>
      ⟨le_trans (show |(p.1:ℝ) - x| ≤ C₄ * a from hv.1) hC,hv.2.1,
        hv.2.2.trans (by rw [← add_assoc]; exact le_self_add)⟩
    obtain ⟨S₁,m₁,rfl⟩ := g₁
    obtain ⟨S₂,m₂,rfl⟩ := g₂
    exact ⟨S₁ \ S₂,m₁.diff m₂,rfl⟩
  · refine le_trans ?_ (keep_chance h (fun p => ?_) l₁ l₂ (h₂ Ω P N B h).1)
    · linarith [(h₁ Ω P N B h).1]
    · exact Set.disjoint_left.2 fun v hv hv' => absurd hv'.2.2 (not_le.2 hv.2.1)
  · filter_upwards [(h₁ Ω P N B h).2,(h₂ Ω P N B h).2] with ω g₁ g₂ hω z hz
    obtain ⟨q₁,r₁,hq₁⟩ := g₁ hω.1
    obtain ⟨q,hq,hq'⟩ := reaches_join r₁ (g₂ hω.2) (mul_nonneg hc₄ a.coe_nonneg) (hz.trans hd) hw' hC
    refine ⟨q,hq,le_trans ?_ hq'⟩
    push_cast
    linarith

omit [IsProbabilityMeasure P] in
/-- A large gain from a start within w' of x is one from a start within w of some centre. -/
lemma exceeds_wide {v g : ℝ} {s₀ ℓ : Time} {x : ℤ} {w w' : ℕ} {e : ℝ≥0∞}
    (h : ∀ i : ℤ, P {ω | Exceeds (N ω) (B ω) v s₀ ℓ i w g} ≤ e) :
    P {ω | Exceeds (N ω) (B ω) v s₀ ℓ x w' g} ≤ ((2*w'+1 : ℕ) : ℝ≥0∞) * e := by
  have hs : {ω | Exceeds (N ω) (B ω) v s₀ ℓ x w' g} ⊆
      ⋃ i ∈ Finset.Icc (x - w') (x + w'), {ω | Exceeds (N ω) (B ω) v s₀ ℓ i w g} := by
    rintro ω ⟨y,σ,τ,W,x',q,V,hy,hr⟩
    have hy' : |y - x| ≤ (w':ℤ) := near_of hy
    have := abs_le.1 hy'
    refine mem_iUnion₂.2 ⟨y,Finset.mem_Icc.2 (by omega),y,σ,τ,W,x',q,V,?_,hr⟩
    rw [sub_self, abs_zero]; exact w.cast_nonneg
  refine (measure_mono hs).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
  congr 2
  omega

end SiteReturn

end TetrominoDeposition.Cell
