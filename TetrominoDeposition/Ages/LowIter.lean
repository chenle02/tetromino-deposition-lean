/-
Le Chen. Geometric iteration of the one-quarter shortfall bound. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.LowIterPrefix
public import TetrominoDeposition.Ages.StopSum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {u r K M ε : ℝ}

lemma low_iter_step (h : LineInput.{v}) (hk : X.KernelInput)
    (ht : X.LowBound u r K) (hK : 0 < K) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hi : ∀ e s : ℝ, s ∈ Icc 0 r → s ≤ e → ∀ y : ℤ, X.law.real (X.lowAt e u M y s) ≤ ε)
    (e s : ℝ) (hs : s ∈ Icc 0 r) (he : s ≤ e) (y : ℤ) :
    X.law.real (X.lowAt e u (M+2*K) y s) ≤ ε * (1/4) := by
  obtain ⟨G,h₀,hsG,hg,hf⟩ := X.low_fine_grid hs.1 hK u
  let A := fun p : G => X.lowAt e u K y p
  let D := X.lowAt e u (M+2*K) y s
  have hG (p : ℝ) (hp : p ∈ G) : p ∈ Icc 0 e :=
    ⟨(hg _ hp).1,(hg _ hp).2.trans he⟩
  have ha (p : G) : X.Reads (X.future (e-p)) (firstOn A p) :=
    firstLow_reads h hk hG u K y p
  have hm (p : G) := (ha p).nullSet (X.clock_cut h _).2.1
  have hd : ∀ᵐ ω ∂X.law, ω ∈ D → ∃ p, ω ∈ firstOn A p := by
    refine Eventually.of_forall fun ω hω => mem_iUnion.mp ?_
    rw [firstOn_cover]
    refine mem_iUnion.mpr ⟨⟨s,hsG⟩,?_⟩
    change X.score (e-s) s u y ω - s*X.speed u < -(M+2*K) at hω
    change X.score (e-s) s u y ω - s*X.speed u < -K
    linarith only [hω,hM,hK]
  have hp (p : G) : X.law.real (firstOn A p ∩ D) ≤ ε * X.law.real (firstOn A p) := by
    have hb := hg p p.property
    have hsr : s-(p : ℝ) ∈ Icc 0 r :=
      ⟨sub_nonneg.mpr hb.2,(sub_le_self _ hb.1).trans hs.2⟩
    refine low_iter_prefix h hk hb he (ha p) ?_ (hi _ _ hsr (sub_le_sub he le_rfl))
    filter_upwards [hk.1] with ω hω hstop
    exact low_first_lower hω.1 hω.2 hK h₀ hG hf p hstop
  exact (stop_sum hm hd hp).trans (mul_le_mul_of_nonneg_left (ht e s hs he G hg y) hε)

lemma low_iter (h : LineInput.{v}) (hk : X.KernelInput)
    (ht : X.LowBound u r K) (hK : 0 < K) :
    ∀ n : ℕ, ∀ e s : ℝ, s ∈ Icc 0 r → s ≤ e → ∀ y : ℤ,
      X.law.real (X.lowAt e u (n*(2*K)) y s) ≤ (1/4 : ℝ)^n := by
  intro n
  induction n with
  | zero =>
    intro e s _ _ y
    rw [pow_zero]
    exact measureReal_le_one
  | succ n ih =>
    intro e s hs he y
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact low_iter_step h hk ht hK (by positivity) (by positivity) ih e s hs he y

end TetrominoDeposition.Ages.Diagram
