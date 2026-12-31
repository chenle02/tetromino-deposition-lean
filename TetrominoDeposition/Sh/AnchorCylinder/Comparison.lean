/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Cut

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

open Shells.CuttingPlanarity

namespace LocalPrice

variable {Q : Box} {n : Counts} {J : Bool} {a b : Layer} {x y : ℤ}
  {p q : History} {v h : ℝ}

def inner (Q : Box) : Set ℤ := {x | |(x:ℝ)-Q.b.2| ≤ (Q.D-1)*Q.W}

lemma inner_finite (Q : Box) : (inner Q).Finite := by
  let R := (Q.D-1)*Q.W
  refine (Set.finite_Icc (⌈(Q.b.2:ℝ)-R⌉ : ℤ) ⌊(Q.b.2:ℝ)+R⌋).subset ?_
  intro i hi
  change |(i:ℝ)-Q.b.2| ≤ R at hi
  obtain ⟨hl,hu⟩ := abs_le.mp hi
  exact ⟨Int.ceil_le.mpr (by linarith),Int.le_floor.mpr (by linarith)⟩

/-- The only use of exit control is the availability of a confined
competitor with the same two endpoints and at least the same reward. -/
def NoExit (Q : Box) (n : Counts) (a b : Layer) : Prop :=
  ∀ u, path n a b u → u.start ∈ inner Q → u.finish ∈ inner Q →
    ∃ t, path n a b t ∧ t.start = u.start ∧ t.finish = u.finish ∧ room Q t ∧ pay u ≤ pay t

def choices (Q : Box) (n : Counts) (J : Bool) (a b : Layer) : Set ℝ :=
  {s | ∃ u z, path n a b u ∧ u.start ∈ inner Q ∧ u.finish ∈ inner Q ∧
    IsGreatest (outside Q n J a b u.start u.finish) z ∧ s = z + pay u}

lemma choices_finite (hn : good n) : (choices Q n J a b).Finite := by
  have ht := (inner_finite Q).biUnion (fun x _ => paths_finite hn a b x)
  refine (ht.image (fun u => sSup (outside Q n J a b u.start u.finish) + pay u)).subset ?_
  rintro _ ⟨u,z,hu,hx,_,hz,rfl⟩
  exact ⟨u,mem_iUnion.mpr ⟨u.start,mem_iUnion.mpr ⟨hx,hu,rfl⟩⟩,congrArg (· + pay u) hz.csSup_eq⟩

lemma compare (he : NoExit Q n a b) (hv : v ∈ choices Q n J a b) :
    ∃ p s, Scored Q n J p s ∧ v ≤ s := by
  obtain ⟨u,z,hu,hx,hy,hz,rfl⟩ := hv
  obtain ⟨t,ht,hs,hf,hr,hw⟩ := he u hu hx hy
  obtain ⟨p,hp⟩ := extend hz.1 ht hs hf hr
  exact ⟨p,_,hp,add_le_add le_rfl hw⟩

/-- Step 2 of P:tt-inside. A full retained path gives an unrestricted
near maximizer with its own endpoints and one joint exterior price. -/
theorem retained_slice (hr : 0 < Q.r) (hz : Active Q.d Q.r Q.b)
    (ha : band Q.d Q.b.1 (6*Q.r) a) (hb : band Q.d Q.b.1 (6*Q.r) b) (hab : a ≤ b)
    (hn : good n) (he : NoExit Q n a b) (hp : Retained Q n J h p) :
    ∃ u z M, path n a b u ∧ u.start ∈ inner Q ∧ u.finish ∈ inner Q ∧
      (∀ c ∈ Icc a b, u.site c = p.site c) ∧
      IsGreatest (outside Q n J a b u.start u.finish) z ∧
      IsGreatest (choices Q n J a b) M ∧ M - (z + pay u) ≤ h := by
  obtain ⟨⟨s,hs,hm⟩,hc⟩ := hp
  obtain ⟨u,v,hu,h₁,h₂,hsite,hv,hs'⟩ := slice hr hz ha hb hab hs
  rw [← h₁,← h₂] at hv
  obtain ⟨z,hz',hvz⟩ := attain hn hv
  have hx : u.start ∈ inner Q := h₁.symm ▸ (show p.site a ∈ inner Q from hc a ha)
  have hy : u.finish ∈ inner Q := h₂.symm ▸ (show p.site b ∈ inner Q from hc b hb)
  have hm₀ : z + pay u ∈ choices Q n J a b := ⟨u,z,hu,hx,hy,hz',rfl⟩
  obtain ⟨M,hM,hmax⟩ := Set.exists_max_image _ id (choices_finite hn) ⟨_,hm₀⟩
  refine ⟨u,z,M,hu,hx,hy,hsite,hz',⟨hM,fun _ ht => hmax _ ht⟩,?_⟩
  obtain ⟨q,t,hq,ht⟩ := compare he hM
  linarith [hm q t hq]

end LocalPrice

end TetrominoDeposition.Sh.AnchorCylinder
