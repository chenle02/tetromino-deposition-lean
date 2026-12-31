/-
Le Chen. L:mix-a46, the loss: the cheap paths stay near their start. The bound of E:mix-41 is
stated for the cut positions of a path. Every visited site is one, after the path is cut
there. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RepeatTarget
public import TetrominoDeposition.Mix.LossPanels
public import TetrominoDeposition.Ring.ConditionalExit.Cut
public import TetrominoDeposition.Cell.JoinRoute
public import TetrominoDeposition.Ages.NoiseProof

public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Graphical (Counts Time regular ring)
open Ages (Diagram)
open Ring.Confined (traceLine)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {ω : S}

/-- Each site that a path visits is a cut position, at some age, of a path with the same ends and
the same reward. -/
lemma visit_age {e t : ℝ} {x y q p : ℤ} {V : Set ℤ} (he : 0 ≤ e) (ht : 0 ≤ t)
    (h : traceLine (X.N ω) (X.B ω) (X.physical e)
      (Ioc (X.physical e) (X.physical (e + t))) x y q V) (hp : p ∈ V) :
    ∃ cs, pathOn X e t ω cs y x q ∧ ∃ l ∈ Icc 0 t, siteOn X e t ω cs y x q l false p := by
  obtain ⟨a, ha, r, k, U, W, ⟨ls, hl, -⟩, ⟨es, hs, -⟩, rfl, -⟩ :=
    Ring.Escape.cut_visit (X.physical_mono (by linarith)) h hp
  have hα : (0:ℝ) < X.α := X.pos
  have h₁ : e ≤ (a:ℝ) * X.α := by
    have := NNReal.coe_le_coe.2 ha.1
    rwa [X.physical_coe he, div_le_iff₀ hα] at this
  have h₂ : (a:ℝ) * X.α ≤ e + t := by
    have := NNReal.coe_le_coe.2 ha.2
    rwa [X.physical_coe (add_nonneg he ht), le_div_iff₀ hα] at this
  have hage : X.physical (e + t - (e + t - (a:ℝ) * X.α)) = a := by
    apply NNReal.coe_injective
    rw [sub_sub_cancel, X.physical_coe (he.trans h₁), mul_div_cancel_right₀ _ hα.ne']
  refine ⟨ls ++ es, ?_, e + t - (a:ℝ) * X.α, ⟨by linarith, by linarith⟩, ?_⟩
  · have := Cell.join_window ha.1 hl (fun _ hv => hv.1) hs
    rw [Ioc_union_Ioc_eq_Ioc ha.1 ha.2] at this
    rw [pathOn, add_comm r k]
    exact this
  · rw [siteOn, hage]
    exact ⟨ls, es, r, k, hl, hs, rfl, add_comm r k⟩

/-- A path of cost at most K from an output where E:mix-41 holds with Z ≤ h stays within
((h + K / A) / c) A² of that output. -/
lemma cheap_confined {e t A c h K : ℝ} {x y q p : ℤ} {V : Set ℤ} {w : Set Time}
    (hn : regular (X.N ω)) (hq : ∀ i, ¬ ring (X.N ω) i (X.physical e)) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hA : 0 < A) (hc : 0 < c)
    (hm : ∀ (cs : List ℤ) (y q : ℤ), pathOn X e t ω cs y x q → ∀ l ∈ Icc 0 t, ∀ p : ℤ,
      siteOn X e t ω cs y x q l false p → pathValue X t A q + c * (|(p:ℝ) - x| / A ^ 2) ≤ h)
    (hw : Between X e (e + t) w) (hr : pieceOn X e w x y q V ω) (hK : pathCost X t q ≤ K)
    (hp : p ∈ V) : |(p:ℝ) - x| ≤ (h + K / A) / c * A ^ 2 := by
  obtain ⟨q', hqq, hr'⟩ := piece_close X hn hq hw hr
  obtain ⟨cs, hcs, l, hl, hsite⟩ := visit_age X he ht hr' hp
  have h₁ := hm cs y q' hcs l hl p hsite
  have hd : X.d * q ≤ X.d * q' :=
    mul_le_mul_of_nonneg_left (Int.cast_le.2 hqq) (Real.sqrt_nonneg _)
  have h₂ : -(K / A) ≤ pathValue X t A q' := by
    rw [pathValue, ← neg_div]
    simp only [pathCost] at hK
    exact div_le_div_of_nonneg_right (by linarith) hA.le
  have h₃ : |(p:ℝ) - x| / A ^ 2 ≤ (h + K / A) / c := by
    rw [le_div_iff₀ hc]
    linarith
  exact (div_le_iff₀ (by positivity)).1 h₃

end TetrominoDeposition.Mix
