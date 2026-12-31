/-
Le Chen. The clocks of one assignment (k,k') before and after the additions, with the
filling: where they are those of the two originals, and which additions they see. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.MatchJoinTarget
public import TetrominoDeposition.Exchange.MatchRebuilt
public import TetrominoDeposition.Exchange.MatchHole
public import TetrominoDeposition.Exchange.MatchFilled
public import TetrominoDeposition.Exchange.MatchOuterPieces
public import TetrominoDeposition.Exchange.MatchTrim
import TetrominoDeposition.Exchange.WindowsCut
import TetrominoDeposition.Shells.Variables.PathMatch

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Cell (AxisZ Copies Tag fillAt)
open Shells Shells.Variables

variable {S : Scales} {r D h : ℝ} {Z Z' f : Copies} {pts : Bool → Set (ℝ × Tag)} {k k' : Bool}

/-- An addition lies off the filled region. -/
lemma Added.far (hA : Added S r D pts Z Z') (hr : 0 < r) (h0 : 0 ≤ h) (h1 : h ≤ 1/16) :
    ∀ k, ∀ q ∈ pts k, (hole S r D h q.2:ℝ) < |q.1| := by
  intro k q hq
  obtain ⟨i,i1,i2⟩ := hA.strip k q hq
  have a1 := strip_far hr i i1.le i2.le
  have a2 := hole_le (S := S) (D := D) q.2 (mul_nonneg h0 hr.le)
  have a3 := mul_le_mul_of_nonneg_right h1 hr.le
  linarith

lemma seen_or {q : ℝ × Tag} (h : q ∈ seen S r D pts k k') : ∃ l, q ∈ pts l := by
  simp only [seen,mem_ofPred_eq] at h
  split_ifs at h
  exacts [⟨_,h⟩,⟨_,h⟩]

lemma Added.seen_in (hA : Added S r D pts Z Z') : ∀ q ∈ seen S r D pts k k',
    ∃ i, q.1 ∈ strips r i := fun q hq => (seen_or hq).elim fun l h => hA.strip l q h

lemma Added.seen_finite (hA : Added S r D pts Z Z') : (seen S r D pts k k').Finite :=
  ((hA.finite true).union (hA.finite false)).subset fun q hq => by
    obtain ⟨l,h⟩ := seen_or hq
    cases l
    exacts [.inr h,.inl h]

lemma strip_near {t : ℝ} {i : Fin 4} (h : t ∈ strips r i) : |t| ≤ 2*r := by
  obtain ⟨h1,h2⟩ := h
  fin_cases i <;> simp [stripStart,stripSpan] at h1 h2 <;>
    exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma Added.seen_box (hA : Added S r D pts Z Z') (hW : 0 ≤ S.W r) :
    ∀ q ∈ seen S r D pts k k', |q.1| ≤ 2*r ∧ |(q.2.1:ℝ)| ≤ D*S.W r := by
  intro q hq
  obtain ⟨i,hi⟩ := hA.seen_in q hq
  obtain ⟨l,h⟩ := seen_or hq
  exact ⟨strip_near hi,(hA.box l q h).le.trans (mul_le_mul_of_nonneg_right (by linarith) hW)⟩

/-- The changed and filled clocks are the filled ones and the additions seen. -/
theorem Added.launch (hA : Added S r D pts Z Z') (hZ : ∀ k, RegularAxis (side k Z))
    (hf : ∀ k, RegularAxis (side k (fillAt (hole S r D h) Z f))) (hr : 0 < r) (h0 : 0 ≤ h)
    (h1 : h ≤ 1/16) (t : ℝ) (z : Tag) :
    Launch (assigned S r D (fillAt (hole S r D h) Z' f) k k') t z ↔
      Launch (assigned S r D (fillAt (hole S r D h) Z f) k k') t z ∨
        (t,z) ∈ seen S r D pts k k' :=
  assigned_adds hZ hA.regular hf hA.adds (hA.far hr h0 h1) k k' t z

/-- Off the box the filled clocks of (k,k') are those of the original k. -/
theorem filled_outside (hZ : ∀ k, RegularAxis (side k Z))
    (hf : ∀ k, RegularAxis (side k (fillAt (hole S r D h) Z f))) (hr : 0 < r) (h0 : 0 ≤ h)
    (h1 : h ≤ 1/16) (t : ℝ) (z : Tag) (hb : ¬ (|t| ≤ r ∧ |(z.1:ℝ)| ≤ D*S.W r)) :
    Launch (assigned S r D (fillAt (hole S r D h) Z f) k k') t z ↔ Launch (side k Z) t z := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact iff_of_false (Windows.cut_silent _ _) (Windows.cut_silent _ _)
  have ht := abs_pos.mpr ht
  have b1 : ¬ |t| ≤ (hole S r D 1 z : ℝ) := fun g => hb ((hole_iff hr ht z).mp g)
  have b2 : ¬ |t| ≤ (hole S r D h z : ℝ) := by
    intro g
    by_cases hz : |(z.1:ℝ)| ≤ D*S.W r
    · have a2 := hole_le (S := S) (D := D) z (mul_nonneg h0 hr.le)
      have a3 := mul_le_mul_of_nonneg_right h1 hr.le
      exact hb ⟨by linarith,hz⟩
    · unfold hole at g
      rw [ite_eq_right hz] at g
      exact ht.not_ge (by simpa using g)
  have e : side k (fillAt (hole S r D h) Z f) = Cell.refill (hole S r D h) (side k Z)
      (side k (fillAt (hole S r D h) Z f)) := by
    rw [side_fill,refill_refill]
  rw [assigned_launch fun k => counted (hf k),ite_eq_right b1,e,
    refill_launch (counted (hZ k)) (counted (hf k)),ite_eq_right b2]

/-- `Returns` reads the launches at |t| ≤ hr only. -/
theorem returns_congr {X Y : AxisZ} {v W B K η : ℝ}
    (he : ∀ t, |t| ≤ h*r → ∀ z, (Launch X t z ↔ Launch Y t z))
    (hX : Returns X none v r W B K h η) : Returns Y none v r W B K h η := by
  intro i hi a c ha hc ta tc
  obtain ⟨p,hp,cp⟩ := hX i hi a c ha hc ta tc
  refine ⟨p,persist_ends hp fun t g1 g2 e => he t (abs_le.mpr ⟨?_,?_⟩) _,cp⟩
  · exact ta ▸ time_mono g1
  · exact tc ▸ time_mono g2

end TetrominoDeposition.Exchange.Match
