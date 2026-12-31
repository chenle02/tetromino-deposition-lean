/-
Le Chen. A route on a sufficiently short grid step uses at most one launch. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GridStepRings
public import TetrominoDeposition.Cell.RouteSize

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Ages

open Graphical Cell

namespace Diagram

variable {m : Counts} {b : Bits} {s t u : Time} {x y k : ℤ} {cs : List ℤ}

lemma gridStep_neighbour {i c : ℤ} {g : Mark} (hf : fires m (marks b) i u g)
    (hj : y-i ∈ footprint g) (hc : c ∈ readers g) :
    i+c ∈ Finset.Icc (y-1) (y+1) := by
  obtain ⟨hh,hr⟩ := fits_launch (cell_fit b) hf hj hc
  simp only [Finset.mem_singleton,Finset.mem_insert,Finset.mem_Icc] at hh hr ⊢
  omega

lemma gridStep_route (h : Route m (marks b) s y (Ioc s t) cs x k)
    (hs : ∀ z ∈ Finset.Icc (y-1) (y+1), ∀ u ∈ Ioc s t, ring m y u →
      ∀ v ∈ Ioo s u, ¬ring m z v) : cs.length ≤ 1 := by
  cases h with
  | stop => simp
  | step hu hf hit _ read tail =>
    have hno := hs _ (gridStep_neighbour hf hit read) _ hu
      ((cover_iff (b := b)).mp ⟨_,_,hf,hit⟩)
    cases tail with
    | stop => simp
    | step hv hf' hit' =>
      exact (hno _ hv ((cover_iff (b := b)).mp ⟨_,_,hf',hit'⟩)).elim

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω} {r e : ℝ}

/-- One grid refinement works simultaneously for all sites, steps and
reachable starting columns. In backward duration the step runs from p to q. -/
lemma gridStep_weight (hn : good (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e) (F : Finset ℤ) :
    ∀ᶠ n in atTop, ∀ p q, GridStep (suffixGrid r n) p q →
      ∀ y ∈ F, ∀ x k : ℤ, X.slabWeight (e-q) (q-p) x y ω = ↑k →
        |x-y| ≤ 1 ∧ 0 ≤ k ∧ k ≤ 1 := by
  filter_upwards [gridStep_rings hn.1 hr hre F] with n h p q hpq y hy x k hk
  obtain ⟨cs,hcs⟩ := ((passage_coe hn (X.slab (e-q) (q-p)).property).mp hk).1
  have hs := gridStep_route hcs (fun z hz => h y hy z hz p q hpq)
  obtain ⟨hd,hk₀,hk₁⟩ := cell_size hcs
  have hl : (cs.length : ℤ) ≤ 1 := by exact_mod_cast hs
  exact ⟨hd.trans hl,hk₀,hk₁.trans hl⟩

lemma gridStep_hasScore (hn : good (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e) (F : Finset ℤ) :
    ∀ᶠ n in atTop, ∀ p q, GridStep (suffixGrid r n) p q →
      ∀ y ∈ F, ∀ x w b, X.HasScore (e-q) (q-p) w x y ω b →
        |x-y| ≤ 1 ∧ ∃ k : ℤ, 0 ≤ k ∧ k ≤ 1 ∧ X.slabWeight (e-q) (q-p) x y ω = ↑k ∧
          b = X.d * k - X.drift * (q-p) + w * ((x : ℝ) - y) := by
  filter_upwards [gridStep_weight hn hr hre F] with n h p q hpq y hy x w b hb
  obtain ⟨k,hk,he⟩ := hb
  obtain ⟨hd,h₀,h₁⟩ := h p q hpq y hy x k hk
  exact ⟨hd,k,h₀,h₁,hk,he⟩

end Diagram

end TetrominoDeposition.Ages
