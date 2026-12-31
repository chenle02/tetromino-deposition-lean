/-
Le Chen. Separate requests for used launches in two overlapping bands. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Transfers.Trim
public import TetrominoDeposition.Shells.Interior.CertGap
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Transfers

open Cell (AxisZ)
open Interior

variable {v a b r x y z : ℝ} {X : AxisZ} {p q : History} {n : ℕ}

def goodCert (v a b r x y : ℝ) (n : ℕ) (c : BandCert n (certBox n)) : Prop :=
  ∀ Y, RegularAxis Y → GridExact a b n (certBox n) Y →
    Cell.Accepts true c (grid a b n (certBox n) Y) → ∃ p, Success v a b r x y Y p

def freeCert (v a b r x y z : ℝ) (n : ℕ) : Set (Fin 2 → BandCert n (certBox n)) :=
  {c | Cell.Separate c ∧ goodCert v a b r x y n (c 0) ∧ goodCert v a b r x z n (c 1)}

lemma free_accept (hp : p.Valid X none) (he : GridExact a b n (certBox n) X) :
    Cell.Accepts true (pathCert a b n (certBox n) p) (grid a b n (certBox n) X) := by
  classical
  intro c x h
  by_cases hf : flagged a b p c
  · rw [pathCert,ite_eq_left hf] at h
    obtain rfl := Option.some.inj h
    obtain ⟨t,ht,d,hd,rfl,hz⟩ := hf
    obtain ⟨_,_,_,_,hr⟩ := hp.2.2.2.2.1 d hd
    obtain ⟨t,e,hl,rfl,hd',hz'⟩ := Diameter.splice_required.mp hr
    have heq := Option.some.inj (hz.symm.trans hz')
    have hg : grid a b n (certBox n) X c = true := by
      refine (he c).mpr ⟨_,ht,?_⟩
      change Launch X (time d.post) (gridTag c)
      rw [heq,hd']
      exact hl
    simp [hg]
  · simp [pathCert,hf] at h

/-- Two positions may coincide. Only requests for the same launch
are forbidden, whether the decision stays or moves. -/
lemma free_separate (hs : p.SeparateUses q) (hab : a < b)
    (hg : CertGap (certTimes p ∪ certTimes q) ((b-a)/n)) :
    Cell.Separate (fun i : Fin 2 =>
      if i = 0 then pathCert a b n (certBox n) p else pathCert a b n (certBox n) q) := by
  intro c i j hi hj
  have hd (hp : pathCert a b n (certBox n) p c ≠ none)
      (hq : pathCert a b n (certBox n) q c ≠ none) : False := by
    obtain ⟨t,ht,hpt⟩ := pathCert_flagged hp
    obtain ⟨s,hu,hqu⟩ := pathCert_flagged hq
    have hm {u : ℝ} {p : History} (h : p.Uses u (gridTag c)) : u ∈ certTimes p := by
      obtain ⟨d,hd,he,_⟩ := h
      exact ⟨d,hd,he⟩
    have e := hg.same hab c.1 (.inl (hm hpt)) (.inr (hm hqu)) ht hu
    exact hs t _ hpt (e.symm ▸ hqu)
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hd hi hj).elim
  · exact (hd hj hi).elim
  · rfl

end TetrominoDeposition.Shells.Transfers
