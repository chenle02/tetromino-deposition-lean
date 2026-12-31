/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.SquareExit
public import TetrominoDeposition.Sh.AnchorCylinder.Twelve

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

namespace Exit
open LocalPrice

variable {S : Scales} {v : ℝ → ℝ} {D δ : ℝ}

lemma last_eq (Q : Box) (k : ℕ) (i : Fin k) :
    exitFace Q k i = after (start Q k i + step Q k) := by
  unfold exitFace start
  congr 1
  ring

/-- The cost comparison is applied just twelve times. Each of these
events controls an arbitrary number of short intervals inside it. -/
theorem grid (hc : AnchorSlabCosts.{u}) (hv : Cuts.Speed.{u} v) (hs : S.Physical v)
    (hd : 1 < D) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ r : ℝ in atTop, ∀ (d : Data) (z : Cut), Active d r z →
      let Q := AnchorTestCount.box d S D r z
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
          P.real {ω | ∃ i : Fin (12*m), ¬ NoExit Q (N ω)
            (entrance Q (12*m) i) (exitFace Q (12*m) i)} ≤ δ := by
  filter_upwards [clear_slab hc hv hs hd (show 0 < δ/12 by positivity),
    eventually_gt_atTop 0] with m hm hm'
  filter_upwards [hm,eventually_gt_atTop 0] with r hr hr'
  intro d z hz Q Ω _ P _ N hN
  have hq : 0 < Q.r := hr'
  have ht : high Q ≤ 0 := by
    change z.1 + 6*r - d.T ≤ 0
    linarith only [hz.2,hr']
  let t := start Q (12*m)
  let E := fun j : Fin 12 => {ω | ∃ i, origin Q j ≤ t i ∧ t i + r/m ≤ origin Q j + r ∧
    ¬ Clear (N ω) (t i) (r/m) z.2 (D*S.W r) ((D-1)*S.W r)}
  have he (j : Fin 12) : P.real (E j) ≤ δ/12 :=
    hr _ _ ((contained hq j).2.trans ht) _ t Ω P N hN
  refine le_trans (measureReal_mono (s₂ := ⋃ j, E j) ?_) ((measureReal_iUnion_fintype_le E).trans
    ((Finset.sum_le_sum fun j _ => he j).trans_eq ?_))
  · rintro ω ⟨i,hi⟩
    obtain ⟨h₁,h₂⟩ := placement hq hm' i
    refine mem_iUnion.mpr ⟨group m i,i,h₁,h₂,fun h => hi ?_⟩
    rw [last_eq,length]
    intro q hq hx hy
    obtain ⟨p,hp,hroom,hs',hf,hw⟩ := h q hq hx hy
    exact ⟨p,hp,hs',hf,hroom,hw⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Exit

end TetrominoDeposition.Sh.AnchorCylinder
