/-
Le Chen. T:sh-order, I12e. Finite ranges and gain above a floor. Adapted from
Exchange.WindowsPrice. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofLaunch

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Exchange.Windows (entry label own_le sup_near)
open Bar (launchLab launchArr)

variable {a j a' j' : ℤ → WithBot ℝ} {h h' : ℤ → ℝ} {t fl : ℝ} {l : ℤ}

lemma updated_finite (ha : {i | a i ≠ ⊥}.Finite) (hj : {i | j i ≠ ⊥}.Finite) :
    (range fun y => updated l a j y + (h y:WithBot ℝ)).Finite := by
  have hS : ({i | a i ≠ ⊥} ∪ {i | j i ≠ ⊥} ∪ {l}).Finite := (ha.union hj).union (finite_singleton l)
  have key (y : ℤ) (hy : updated l a j y ≠ ⊥) :
      ∃ i ∈ {i | a i ≠ ⊥} ∪ {i | j i ≠ ⊥} ∪ {l}, i-2 ≤ y ∧ y ≤ i+2 := by
    by_contra hc
    push Not at hc
    refine hy ?_
    have hb (x : ℤ) (h1 : y ≤ x) (h2 : x ≤ y+1) (e : Bool) : part e l a j x = ⊥ := by
      have hxl : x ≠ l := by
        rintro rfl
        have := hc x (.inr rfl) (by omega)
        omega
      have hnx : ¬ (x = l-1 ∨ x = l+1) := by
        intro hn
        have := hc l (.inr rfl) (by omega)
        omega
      have b1 : a x = ⊥ := by
        by_contra hh
        have := hc x (.inl (.inl hh)) (by omega)
        omega
      have b2 : j x = ⊥ := by
        by_contra hh
        have := hc x (.inl (.inr hh)) (by omega)
        omega
      rw [part_far e hxl hnx,b1,b2]
      exact le_bot_iff.mp ((own_le ..).trans (by simp))
    rw [updated_part,hb y le_rfl (by omega),hb (y+1) (by omega) le_rfl,max_self]
  have hT : {y | updated l a j y ≠ ⊥}.Finite :=
    (hS.biUnion fun i _ => finite_Icc (i-2) (i+2)).subset fun y hy => by
      obtain ⟨i,hi,h1,h2⟩ := key y hy
      exact mem_biUnion hi ⟨h1,h2⟩
  refine ((hT.image fun y => updated l a j y + (h y:WithBot ℝ)).insert ⊥).subset ?_
  rintro _ ⟨y,rfl⟩
  by_cases hy : updated l a j y = ⊥
  · exact .inl (by simp [hy])
  · exact .inr ⟨y,hy,rfl⟩

lemma updated_present (h0 : a 0 ≠ ⊥) : ∃ y, updated l a j y ≠ ⊥ := by
  have h1 : launchArr 1 (3/4) l (entry a j) 0 ≠ ⊥ := by
    have : entry a j 0 ≠ ⊥ := fun e => h0 (max_eq_bot.mp e).1
    unfold launchArr
    split_ifs with k1 k2
    · rw [← k1]
      exact WithBot.add_ne_bot.mpr ⟨this,WithBot.coe_ne_bot⟩
    · exact fun e => this (max_eq_bot.mp e).1
    · exact this
  by_cases k : launchLab (3/4) l (entry a j) (label a j) 0 = some true
  · refine ⟨-1,fun e => h1 ?_⟩
    have := (max_eq_bot.mp e).2
    simpa [k] using this
  · refine ⟨0,fun e => h1 ?_⟩
    have := (max_eq_bot.mp e).1
    simpa [k] using this

theorem gain_near (hl : l = 0 ∨ l = 1) (ha : Near t a a' h h') (hj : Near t j j' h h')
    (fa : {i | a i ≠ ⊥}.Finite) (fj : {i | j i ≠ ⊥}.Finite)
    (fa' : {i | a' i ≠ ⊥}.Finite) (fj' : {i | j' i ≠ ⊥}.Finite)
    (h0 : a 0 ≠ ⊥) (h0' : a' 0 ≠ ⊥) (ht : t ≤ fl) :
    max (gain l a j h) fl = max (gain l a' j' h') fl := by
  have p {a j : ℤ → WithBot ℝ} {h : ℤ → ℝ} (h0 : a 0 ≠ ⊥) :
      ∃ y, updated l a j y + (h y:WithBot ℝ) ≠ ⊥ := by
    obtain ⟨y,hy⟩ := updated_present (l := l) (j := j) h0
    exact ⟨y,WithBot.add_ne_bot.mpr ⟨hy,WithBot.coe_ne_bot⟩⟩
  exact sup_near (updated_finite fa fj) (updated_finite fa' fj') (p h0) (p h0') ht
    (updated_near hl ha hj)

end TetrominoDeposition.Sh.Upright.Windows
