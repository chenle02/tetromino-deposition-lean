/-
Le Chen. One good change of the clocks in a good slab makes the cut one
of the last contacts, for some whole allowance. Book, Chapter 19, proof of L:mix-a19, the
paragraph on the last contact.
-/
module

public import TetrominoDeposition.Mix.SlabStepProof
public import TetrominoDeposition.Mix.SlabSwap
public import TetrominoDeposition.Mix.CutSwapLaw
public import TetrominoDeposition.Mix.GoodChangeTarget
public import TetrominoDeposition.Mix.PriceCount
public import TetrominoDeposition.Mix.BridgeNoise

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The sticky clocks and the noise of almost every point are regular. -/
lemma fields_good : ∀ᵐ ω ∂X.law, good (eClocks X ω) ∧ ∀ i, IsCadlag (sNoise X ω i) := by
  have k := (Bridge.noise_law X).toStickyNoise
  filter_upwards [Cell.search_event k.clocks, k.cadlag] with ω h₁ h₂
  exact ⟨h₁.1,h₂⟩

/-- So are those with a redrawn box, for almost every second point. -/
lemma swaps_good (Z : Set ℤ) {A B : Time} (h : A ≤ B) : ∀ᵐ ω ∂X.law, ∀ᵐ ω' ∂X.law,
    good (swapCounts Z A B (eClocks X ω) (eClocks X ω')) ∧
      ∀ i, IsCadlag (swapNoise Z A B (sNoise X ω) (sNoise X ω') i) := by
  refine Measure.ae_ae_of_ae_prod (p := fun p : S × S =>
    good (swapCounts Z A B (eClocks X p.1) (eClocks X p.2)) ∧
      ∀ i, IsCadlag (swapNoise Z A B (sNoise X p.1) (sNoise X p.2) i)) ?_
  have g : ∀ᵐ p ∂(X.law.prod X.law), good (eClocks (swapDiagram X Z h) p) ∧
      ∀ i, IsCadlag (sNoise (swapDiagram X Z h) p i) := fields_good (swapDiagram X Z h)
  filter_upwards [g, swap_reads X Z h] with p hp hq
  rwa [hq.1, hq.2] at hp

lemma speed_zero_nonneg : 0 ≤ X.speed 0 := by
  obtain ⟨-,-,h1,-⟩ := sticky_speed X
  simpa using (h1 0).2

/-- The numbers of L:mix-a19 fit `SlabStep` at θ = 0.996 β, where β is the gain. -/
lemma touch_room {h β W g : ℝ} (hh : 1 ≤ h) (hβ : 10^10 * h ≤ β) (hW : W + 1 ≤ h) (hg : 0 ≤ g) :
    let κ := β / (10^5 * (g + 500))
    slabLoss W h 100 g κ < 0.001 * β ∧
      0.996 * β + 1 + h + 300 * h + 2 * (β / 10^5) + h ≤ β := by
  intro κ
  have h0 : 0 ≤ β := by linarith
  have hκ : (100 + g + 1) * κ ≤ β / 10^5 := by
    simp only [κ]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  constructor
  · simp only [slabLoss]; linarith
  · linarith

variable {X}

/-- **One change wins.** At a contact with the allowance h, a good slab below the cut with the old
continuation, and a good change there with the gain β, make r one of the last cuts for a whole
allowance j < J, as soon as J is at least 3 β and the slab lies above r - R. -/
theorem change_wins {T r r₀ a b : Time} {m : ℕ} {p : ℤ} {J : ℕ} {R h β W ρ : ℝ} {x₀ : ℤ}
    {ω ω' : S} (hab : a ≤ b) (hb : b ≤ r₀) (hr : r₀ ≤ r) (hrT : r ≤ T) (hh : 1 ≤ h)
    (hβ : 10^10 * h ≤ β) (hW0 : 0 ≤ W) (hW : W + 1 ≤ h) (hhρ : h ≤ ρ) (hβρ : β / 10^5 ≤ ρ)
    (hg : 0 ≤ X.speed 0) (hJ : 3 * β ≤ J) (hR : (r:ℝ) - R ≤ a)
    (old : good (eClocks X ω) ∧ ∀ i, IsCadlag (sNoise X ω i))
    (new : good (swapCounts (closeSites x₀ W) a b (eClocks X ω) (eClocks X ω')) ∧
      ∀ i, IsCadlag (swapNoise (closeSites x₀ W) a b (sNoise X ω) (sNoise X ω') i))
    (slab : GoodSlab X.d (eClocks X ω) (sNoise X ω) a b x₀ ρ W h 100 (X.speed 0)
      (β / (10^5 * (X.speed 0 + 500))))
    (path : OldPath X.d (eClocks X ω) (sNoise X ω) a b r₀ r x₀
      (pathCut X.d (eClocks X ω) (sNoise X ω) T r m (X.d * p)) (X.speed 0) (300 * h) (β / 10^5))
    (contact : PathContact X.d (eClocks X ω) (sNoise X ω) T r m (X.d * p) h)
    (change : ChangeWorks X a b x₀ W β ω ω') :
    SlabWins X T r m p J R
      ⟨a,b,x₀ - pathCut X.d (eClocks X ω) (sNoise X ω) T r m (X.d * p),W⟩ ω ω' := by
  obtain ⟨n1,n2⟩ := touch_room hh hβ hW hg
  have hβ0 : 0 < β := by linarith
  have step := slabStep X.d (unit_pos X).le (mesh_le_one X) _ _ _ _ old.1 new.1 old.2 new.2
    a b r₀ r T hab hb hr hrT x₀ ρ W h 100 (X.speed 0) (β / (10^5 * (X.speed 0 + 500))) β (3*β)
    (0.995*β) (300*h) (β/10^5) h (0.996*β) hW0 (hW.trans hhρ) hβρ (by linarith) (by norm_num) hg
    (by positivity) (by linarith) n2 (swap_outside hab old.1.1 new.1.1 _ _) slab change m _ path
    contact
  obtain ⟨s1,s2,s3,s4⟩ := step
  obtain ⟨j,hj,k1,k2⟩ := last_whole s1 (by rw [add_assoc] at s2; exact s2) s3 s4
  have hjJ : j < J := by
    have : (j:ℝ) < J := by linarith
    exact_mod_cast this
  let k := pathCut X.d (eClocks X ω) (sNoise X ω) T r m (X.d * p)
  have e : SlabChoice.sites ⟨a,b,x₀ - k,W⟩ k = closeSites x₀ W := by
    simp only [SlabChoice.sites, closeSites, add_sub_cancel]
  change ∃ j < J, LastPath X.d (swapCounts (SlabChoice.sites ⟨a,b,x₀ - k,W⟩ k) a b _ _)
    (swapNoise (SlabChoice.sites ⟨a,b,x₀ - k,W⟩ k) a b _ _) T r m (X.d * p) j R
  rw [e]
  exact ⟨j,hjJ,k1,fun u _ hu => k2 u (NNReal.coe_le_coe.1 (hu.le.trans hR))⟩

end TetrominoDeposition.Mix
