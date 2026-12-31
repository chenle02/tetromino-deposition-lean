/-
Le Chen. A common terminal for the final steering interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.TransferSelect
public import TetrominoDeposition.Ages.SteerPass
public import TetrominoDeposition.Ages.SlabCut
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {w u p τ B : ℝ} {i : ℤ}

/-- Any reference site in the box can be moved to the steering centre. -/
lemma transfer_terminal (i : ℤ) (F : Finset ℤ)
    (hF : ∀ x ∈ F, ∀ y ∈ F, (x:ℝ)-y ≤ w) :
    ∃ y : ℤ, ∀ x ∈ F, |((x-y:ℤ):ℝ)-i| ≤ w := by
  by_cases hn : F.Nonempty
  · obtain ⟨b,hb⟩ := hn
    refine ⟨b-i, fun x hx => ?_⟩
    rw [Int.cast_sub, Int.cast_sub, abs_le]
    constructor <;> linarith only [hF x hx b hb, hF b hb x hx]
  exact ⟨0, fun x hx => (hn ⟨x,hx⟩).elim⟩

lemma transfer_success (hk : X.KernelInput) (hp : 0 ≤ p) (ht : 0 ≤ τ)
    (hs : ∀ x : ℤ, |(x:ℝ)-i| ≤ w → 3/4 ≤ X.law.real (X.success 0 τ u B x 0))
    {x y : ℤ} (hx : |((x-y:ℤ):ℝ)-i| ≤ w) :
    3/4 ≤ X.law.real (X.success p τ u B x y) := by
  have he := slab_test_law hk hp ht u (x-y) y (fun q => τ*X.speed u-B ≤ q)
  rw [sub_add_cancel] at he
  exact (hs _ hx).trans_eq he.symm

/-- Tail comparison before applying Markov's inequality. The terminal
is deterministic and is the same for every threshold z. -/
lemma transfer_endpoint (h : LineInput.{v}) (hk : X.KernelInput)
    (hp : 0 ≤ p) (ht : 0 ≤ τ)
    (hs : ∀ x : ℤ, |(x:ℝ)-i| ≤ w → 3/4 ≤ X.law.real (X.success 0 τ u B x 0))
    (F : Finset ℤ) (hF : ∀ x ∈ F, ∀ y ∈ F, (x:ℝ)-y ≤ w) :
    ∃ y : ℤ, ∀ z : ℝ,
      X.law.real {ω | ∃ x ∈ F, z < X.score 0 p u x ω + τ*X.speed u - X.mean (p+τ) u - B} *
        (3/4) ≤ X.law.real {ω | z < |X.score 0 (p+τ) u y ω - X.mean (p+τ) u|} := by
  obtain ⟨y,hy⟩ := transfer_terminal i F hF
  refine ⟨y,fun z => ?_⟩
  let P := fun b => z < b + τ*X.speed u - X.mean (p+τ) u - B
  let R := fun x => {ω | P (X.score 0 p u x ω)}
  have hr (x : ℤ) : X.Reads (X.past p) (R x) := by
    refine (X.past_sees h le_rfl hp (zero_add p).le).score hk le_rfl hp u x P ?_
    exact fun _ _ hb he => he.trans_le
      (sub_le_sub (sub_le_sub (add_le_add hb le_rfl) le_rfl) le_rfl)
  have hs' (x : ℤ) : X.Reads (X.future p) (X.success p τ u B x y) :=
    (X.future_sees h hk hp le_rfl τ).test hk hp ht u x y _
  refine transfer_select h p F hr hs' (fun x hx => transfer_success hk hp ht hs (hy x hx)) ?_
  filter_upwards [hk.1] with ω hω x hx hsx
  obtain ⟨b,hb⟩ := score_winner (X := X) hω.1 hω.2 0 p u x
  obtain ⟨q,hq,hq'⟩ := hsx
  have hq₁ : X.HasScore (0+p) τ u x y ω q := by rwa [zero_add]
  obtain ⟨Q,hQ,hle⟩ := hb.join hq₁ hω.1 le_rfl hp ht
  change z < X.score 0 p u x ω + τ*X.speed u - X.mean (p+τ) u - B at hx
  change z < |X.score 0 (p+τ) u y ω - X.mean (p+τ) u|
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  linarith only [hx, hq', hle, hQ.le_score hω.1 hω.2]

end TetrominoDeposition.Ages.Diagram
