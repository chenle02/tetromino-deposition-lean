/- Le Chen. R4. Nested tests. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.ReadTests
public import TetrominoDeposition.Sh.Refill.FreshSection
public import TetrominoDeposition.Sh.Refill.Kernel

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

variable {G E : Family} {m : Counts} {o : Cut} {p : Bool → History}

lemma section_hit (hs : S.Physical g) (hN : Clocks P N) (hr : Room S d ρ t)
    (hd : Regime S ρ ζ d) (hE : CountsAt P N s S d ρ K G E)
    (ho : o ∈ bulk d.n d.T ρ) (hj : j ∈ scales ρ d.n) (h : s.live S P N d o m p j) :
    let z := centre S o (radius j)
    let A := Q s S d j z
    ∃ H, MeasurableSet H ∧ 4/5 ≤ P.real H ∧
      ∀ y ∈ H, ∃ n ∈ E j z, A.Filled m (N y) n ∧ A.Keep m n s.C₆ s.C₇ p := by
  let z := centre S o (radius j)
  obtain ⟨hl,hp,he⟩ := hE.data j hj z (in_mesh hd ho)
  obtain ⟨H,hH,hH',hgood⟩ := h.section_good hN (hN.1 (hE.mG j z)) hp
  refine ⟨H,hH,hH',fun y hy => ?_⟩
  obtain ⟨hg,hy',n,hf,hc,hk⟩ := hgood y hy
  refine ⟨n,(he n hf.1).mpr ⟨?_,hc⟩,hf,hk⟩
  apply (hl (N y) n hy' hf.1 ?_).mp hg
  intro x u hu
  have hx := inside hs (hr j hj).2.1 s x u hu
  have hr := hf.2 x u
  split at hr
  · exact hr.symm
  · next hno => exact (hno hx).elim

def Lower (a : Kernel P N) (A : Box) (U : Set Counts) (ω : Ω) : Prop :=
  ∀ H, MeasurableSet H → 4/5 ≤ P.real H →
    (∀ y ∈ H, ∃ n ∈ U, A.Filled (N ω) (N y) n) → 1 ≤ a.weight A U ω

omit [IsProbabilityMeasure P] in
lemma simultaneous (a : Kernel P N) {F : Family}
    (hF : BadAt P N s S d ρ τ σ F) (hE : CountsAt P N s S d ρ K G E) :
    ∀ᵐ ω ∂P, ∀ j ∈ scales ρ d.n, ∀ z ∈ mesh S d ρ (radius j),
      Lower a (Q s S d j z) (E j z) ω ∧
      ∀ i ∈ scales ρ d.n, ∀ y ∈ mesh S d ρ (radius i),
        Lower a (Q s S d i y) (F j z ∩ E i y) ω := by
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun _ =>
    (ae_ball_iff (Finset.countable_toSet (mesh S d ρ (radius j)))).mpr fun z _ => ?_
  refine (a.lower _ _ (hE.mE j z)).and ?_
  exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun _ =>
    (ae_ball_iff (Finset.countable_toSet (mesh S d ρ (radius i)))).mpr fun y _ =>
      a.lower _ _ ((hF.meas j z).inter (hE.mE i y))

end Watch

end TetrominoDeposition.Sh.Refill
