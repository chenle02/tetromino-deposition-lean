/-
Le Chen. One test list with a simultaneous guarantee on a full slab. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.GridTests
public import TetrominoDeposition.Sh.Contacts.GreedyList

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Contacts

open Graphical
open Cell (ClockField fieldOf)
open Cell.Redraw (TestList failed)

universe u

/-- Choose the skip length and the test constants before the space, the slab
count and the deterministic cut. The good slab can depend on the record. -/
lemma grid_list {p om K c : ℝ} (ho : 0 < om) (ho' : om < 1/4)
    (hp : 16/om < p) (hc : 0 < c) (hK : 1 ≤ K) :
    ∃ K' c' H : ℝ, 1 ≤ K' ∧ 0 < c' ∧ 1 ≤ H ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Ω → Counts} {h w v b r C : ℝ} {m : ℕ} {s₀ s ℓ : Time} {i : ℤ},
        MarkedClocks 1 P N (fun _ => full) → 1 ≤ h → H ≤ h → h ≤ ℓ → (ℓ:ℝ) ≤ h^3 →
        h^p ≤ m → (m:ℝ) ≤ 2*h^p →
        (∀ q < m, ∀ e : ℤ, SiteTests P N (blockEnd s₀ ℓ (q+1)) ℓ e h w v b r C om K c) →
        (m:Time)*ℓ ≤ s₀ → s₀ ≤ s →
        ∃ (lev : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField),
          TestList P N (fun _ => full) s i om 1 K' c' h lev u z (fun _ => univ) F ∧
          ∀ᵐ x ∂P, fieldOf (N x) full ∉ failed s (fun _ => univ) F →
            ∃ q < m, ∀ e : ℤ, |(e:ℝ)-i| ≤ 300*(h + (m:ℝ)*ℓ) →
              Ready P N x (blockEnd s₀ ℓ (q+1)) ℓ e w v b r C := by
  let L := ⌈K+300⌉₊
  have hL : K+300 ≤ (L:ℝ) := Nat.le_ceil _
  have hL₁ : 1 ≤ L := by
    exact_mod_cast (show 1 ≤ (L:ℝ) by linarith only [hL,hK])
  obtain ⟨K',c',hK',hc',hg⟩ := greedy_list.{u} hL₁ ho (by linarith only [ho'])
  refine ⟨K',c',GridRates.cutoff p (700*K) L c,hK',hc',GridRates.cutoff_one _ _ _ _,?_⟩
  intro Ω _ P _ N h w v b r C m s₀ s ℓ i hcl hh hx hl hu hm hm' ht hs hs'
  have hp₀ : 0 ≤ p := (show 0 ≤ 16/om by positivity).trans hp.le
  have hm₁ : 1 ≤ m := by exact_mod_cast (Real.one_le_rpow hh hp₀).trans hm
  obtain ⟨E,hE,hready⟩ := grid_tests (i := i) ho ho' hp hc hK hL hx hl hu hm hm' hs ht
  obtain ⟨lev,u,z,F,hT,hF⟩ := hg (i := i) (E := E) hcl hm₁ hh hl hs'
    (fun q hq j => (hE q hq j).1) (fun q hq j => (hE q hq j).2.1)
    (fun q hq j => (hE q hq j).2.2)
  refine ⟨lev,u,z,F,hT,?_⟩
  filter_upwards [hready] with x hgood hsafe
  obtain ⟨q,hq,havoid⟩ := hF _ hsafe
  exact ⟨q,hq,hgood q hq havoid⟩

end TetrominoDeposition.Sh.Contacts
