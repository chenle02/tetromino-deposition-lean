/-
Le Chen. A common successful block erases every relative initial condition. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.StationaryStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ] {g : Mark}

def noReset (L : ℕ) (g : Mark) (n : ℕ) :=
  {z : Stream L | ∀ i < n/(2*L), ¬Success g z i}

lemma noReset_meas (L : ℕ) [NeZero L] (g : Mark) (n : ℕ) :
    MeasurableSet (noReset L g n) := by
  refine test_forall fun i => test_imp (test_const _) ?_
  change MeasurableSet {z : Stream L | Success g z i}ᶜ
  apply MeasurableSet.compl
  have hm : Measurable (fun z : Stream L => trials z i) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  exact hm (to_countable {v | List.ofFn v = resetWord L g}).measurableSet

lemma noReset_mass (ha : Admissible L μ) (hg : Cell.interacting g)
    (hm : 0 < μ.real {g}) (n : ℕ) :
    (streamLaw L μ).real (noReset L g n) = (1-resetChance L μ g)^(n/(2*L)) := by
  obtain ⟨p,hp,_,_,h⟩ := regeneration L μ ha g hg hm
  rw [← hp]
  exact (h _ _ id (stream_iid L μ)).1 _

lemma forget (ha : Admissible L μ) (hg : Cell.interacting g)
    (hm : 0 < μ.real {g}) (n : ℕ) :
    ∀ᵐ z ∂streamLaw L μ, z ∉ noReset L g n → ∀ f k : Surface L,
      evolve n (f,z) = evolve n (k,z) := by
  have hi := stream_iid L μ
  obtain ⟨p,_,_,_,h⟩ := regeneration L μ ha g hg hm
  obtain ⟨_,_,hr⟩ := (h _ _ id hi).2
  filter_upwards [hr,hi.fits_ae ha] with z hs hf hz f k
  change ¬ ∀ i < n/(2*L), ¬Success g z i at hz
  push Not at hz
  obtain ⟨i,hi',he⟩ := hz
  have hb : (i+1)*(2*L) ≤ n := (Nat.le_div_iff_mul_le (show 0 < 2*L by have := NeZero.pos L; omega)).mp hi'
  have eq := prefix_cut z hb
  have hw := hf n
  change Fits ((List.range n).map z) at hw
  rw [eq] at hw
  change relative (run ((List.range n).map z) f) = relative (run ((List.range n).map z) k)
  rw [eq,run_append,run_append]
  exact same_relative (fun a ha' => hw a (List.mem_append_right _ ha'))
    (((hs.2 i).2 he f).trans ((hs.2 i).2 he k).symm)

end TetrominoDeposition.Ring
