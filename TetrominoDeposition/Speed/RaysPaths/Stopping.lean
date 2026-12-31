/-
Le Chen. First high prefix on a deterministic grid. Physical units. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysPaths.Boxes
public import TetrominoDeposition.Speed.AffineTails.LTGridFirst

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace TetrominoDeposition.Speed.RaysPaths
open Graphical Cell Ages AffineTails

universe v
variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

lemma missed_reads (a : Time) (m : ℕ) (b : ℤ) (L : ℕ) :
    X.Reads (X.future ((X.α:ℝ)*a)) (missed X.N X.B a m b L) := by
  have hk := kernelInput_of_model X lineInput.{v}
  have ha : 0 ≤ (X.α:ℝ)*a := mul_nonneg X.pos.le a.coe_nonneg
  have ht : a ≤ a + (m:Time) := le_add_right le_rfl
  have hp : 0 ≤ (X.α:ℝ) * (((a + (m:Time):Time):ℝ) - a) :=
    mul_nonneg X.pos.le (sub_nonneg.mpr ht)
  have hs := X.future_sees lineInput.{v} hk ha le_rfl ((X.α:ℝ) * (((a + (m:Time):Time):ℝ) - a))
  have he : missed X.N X.B a m b L = ⋃ x : ↥(band b L), ⋃ y : ↥(band b L),
      {ω | passage (X.N ω) (marks (X.B ω)) a (a+m) x y < (0 : WithBot ℤ)} := by
    ext ω
    simp [missed]
  rw [he]
  refine Diagram.reads_iUnion fun x => Diagram.reads_iUnion fun y => ?_
  have hpass := fun q : ℤ => passage_const_reads (X := X) ht
    (slab_eq_phys X X.pos ht) hs hk ha hp x y q (0 ≤ q)
  refine (Diagram.reads_iUnion hpass).compl.congr ?_
  filter_upwards [search_event X.clocks.1] with ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  constructor
  · intro h q he
    have hh : (0:WithBot ℤ) ≤ (q : WithBot ℤ) := by exact_mod_cast he.2
    exact h.not_ge (he.1.symm ▸ hh)
  · intro h
    by_contra! he
    obtain ⟨q,hq,eq⟩ := passage_int_of_nonneg hω.1 ht he
    exact h q ⟨eq,by exact_mod_cast hq⟩

/-- Inspect only the prefix at the first crossing. There is no selection
of a path or a site in the past/future independence assertion. -/
lemma first_high {G : Finset ℝ} (A F : G → Set Ω) (D : Set Ω)
    (hp : ∀ p : G, ∀ q ≤ p, X.Reads (X.past ((X.α:ℝ)*p)) (A q))
    (hf : ∀ p : G, X.Reads (X.future ((X.α:ℝ)*p)) (F p))
    (prob : ∀ p : G, X.law.real (F p) ≤ 1/2)
    (link : ∀ p, ∀ᵐ ω ∂X.law, ω ∈ A p → ω ∉ F p → ω ∈ D) :
    X.law.real (⋃ p, A p) ≤ 2 * X.law.real D := by
  have hm := fun p : G => gFirst_reads (A := A) p (hp p)
  have he : ∀ p, X.law.real (gFirst A p ∩ Dᶜ) ≤ (1/2) * X.law.real (gFirst A p) := by
    intro p
    have hs : gFirst A p ∩ Dᶜ ≤ᵐ[X.law] gFirst A p ∩ F p := by
      filter_upwards [link p] with ω hω h
      exact ⟨h.1, Classical.byContradiction fun h' => h.2 (hω h.1.1 h')⟩
    refine (real_le_of_ae_subset X.law (F := gFirst A p ∩ F p) hs).trans ?_
    rw [(hm p).indep (hf p) (X.clock_cut lineInput.{v} ((X.α:ℝ)*p)).2.2, mul_comm]
    exact mul_le_mul_of_nonneg_right (prob p) measureReal_nonneg
  have hu := gStop_compare (P := X.law) (fun p =>
    (hm p).nullSet (X.clock_cut lineInput.{v} ((X.α:ℝ)*p)).1) he
  linarith

end TetrominoDeposition.Speed.RaysPaths
