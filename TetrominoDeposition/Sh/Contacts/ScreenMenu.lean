/-
Le Chen. T:sh-order. From a successful local test at each switch to the menu of
redraws for the entire cut (Chapter 20).
-/
module

public import TetrominoDeposition.Sh.Contacts.ReadyMenu
public import TetrominoDeposition.Sh.Contacts.Screen
public import TetrominoDeposition.Sh.Contacts.BadStep

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

open Graphical
open Cell (ClockField fieldOf)
open Cell.Competition (countsOf)
open Cell.BoxRedraw (redraw)
open Cell.Redraw (TestList failed gate)
open AnchorTest (band)

/-- The menu is independent of the sample. The selected entry need not be
measurable. There are countably many possible switch locations. -/
lemma screen_menu {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hc : MarkedClocks 1 P N (fun _ => full))
    (hp : PathMaxima) (hs : ScoreMaxima) (hcut : CutLaw)
    {I : ℝ → ℝ} {ρ lam C₀ x b : ℝ} {w ℓ m : ℕ} {v C om d K₀ c : ℝ}
    {t s R : Time} {A B : Sources} (hAB : Separated A B)
    (hl : Cell.Slab.Lengths I ρ lam (10^7) C₀ x b w ℓ)
    (hv : 0 ≤ v) (hh : 296 ≤ x) (hℓ : x ≤ (ℓ:ℝ))
    (hR : R = x.toNNReal + (m:Time) * ℓ) (hRs : R < s) (hst : s ≤ t)
    (hsc : ∀ i : ℤ, Screen P N m s R ℓ i x w v b (I b) C om d K₀ c)
    (a : ℤ) (k : ℕ) :
      ∃ l v : Fin m → Time, (∀ j, l j ≤ v j) ∧ (∀ j, v j ≤ s) ∧
      ∃ (lev : ℤ → ℕ → ℕ) (u : ℤ → ℕ → Time) (z : ℤ → ℕ → ℤ)
        (F : ℤ → ℕ → Set ClockField),
        (∀ i, TestList P N (fun _ => full) s i om d K₀ c x
          (lev i) (u i) (z i) (fun _ => univ) (F i)) ∧
        ∀ᵐ q ∂P, ∀ i : ℤ,
          opposite (priced (N q) t s A B a i) (priced (N q) t s A B a (i+1)) →
          (∀ y : ℤ, total (N q) t s A B a y ≤ total (N q) t s A B a i + (x : WithBot ℝ) ∧
            total (N q) t s A B a y ≤ total (N q) t s A B a (i+1) + (x : WithBot ℝ)) →
          fieldOf (N q) full ∉ failed s (fun _ => univ) (F i) →
          ∃ (j : Fin m) (e : ℤ), |e-i| ≤ (⌈300 * (R:ℝ)⌉₊ : ℤ) ∧
            ENNReal.ofReal (Real.exp (-(1.2 * ℓ * I b))) ≤
              P {y | weight (N q) t A B a x k s ≤
                charge (countsOf (redraw (band e w) (l j) (v j) (fieldOf (N q) full)
                  (fieldOf (N y) full))) t A B a ⌈4*b*ℓ⌉₊ R k (1000 * ℓ) (s : ℝ)} := by
  let s₀ := s - x.toNNReal
  refine ⟨fun j => blockEnd s₀ ℓ (j.val+1),fun j => blockEnd s₀ ℓ j.val,
    fun j => blockEnd_anti _ _ (Nat.le_succ _),
    fun j => (show blockEnd s₀ ℓ j.val ≤ s₀ from tsub_le_self).trans tsub_le_self,?_⟩
  unfold Screen at hsc
  choose l u z F hT hg using hsc
  refine ⟨l,u,z,F,hT,?_⟩
  filter_upwards [(depth_and_good hc.1).2,ae_all_iff.mpr hg] with q hn hsq
  intro i hop tests hF
  obtain ⟨hm,H,hready⟩ := hsq i hF
  have hbig : 10^7*x ≤ b*((ℓ:Time):ℝ) := by simpa using hl.2.2.2.2.2.2.1
  have hwin := ready_menu hp hs hcut hn hAB hst rfl hR hRs hh
    (by simpa using hℓ) hl.2.2.2.2.1 hv hl.1 hl.2.1 hbig H hm hop tests hready k
  simpa only [NNReal.coe_natCast] using hwin

end TetrominoDeposition.Sh.Contacts
