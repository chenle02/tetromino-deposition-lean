/-
Le Chen. T:line-variance C10, Chapter 13. Local score inequalities for one step. All sites are
absolute. The enlarged board B need only have the stated lower bound at one site.
-/
module

public import TetrominoDeposition.LineVariance.LastChange.Optimal

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.LineVariance.LastChange.Path

open Graphical Landing EveryJar

variable {g : Mark} {P B : JarBoard} {k a x y u v : ℤ}

/-- Enlarged board after the copy of an ordinary letter. -/
def copyScore (P : JarBoard) (k a : ℤ) (g : Mark) (B : JarBoard) : JarBoard :=
  jarSpread g B (jarAssign (jarThreshold g P k) (some a))

/-- Enlarged board after one extra launch at its vacant anchor. -/
def insertScore (P : JarBoard) (k : ℤ) (g : Mark) (B : JarBoard) : JarBoard :=
  jarSpread g B (jarThreshold g P k)

theorem accepted_colour (hn : JarNextCut) (ha : JarAccepts g P a y) :
    y ≤ jarNextCut g P k a ↔ a < jarThreshold g P k := by
  rw [← hn g P k a y]
  simp [JarLeftAfter, ha]

theorem outside_colour (hn : JarNextCut) (hy : y - a ∉ readers g) :
    y ≤ jarNextCut g P k a ↔ y ≤ k := by
  rw [← hn g P k a y]
  simp [JarLeftAfter, JarAccepts, jarOffer, hy]

/-- Use the same two offsets after the shift selected by the threshold. -/
theorem copy_earns (hn : JarNextCut) (hx : x - a ∈ footprint g) (hy : y - a ∈ readers g)
    (hv : v = u + weight g (x-a) (y-a)) (ha : JarAccepts g P a y)
    (hb : ((u+1 : ℤ) : WithBot ℤ) ≤ B (x + if jarThreshold g P k ≤ a then 1 else 0)) :
    ((v+1 : ℤ) : WithBot ℤ) ≤ copyScore P k a g B (jarImage (jarNextCut g P k a) y) := by
  let i : ℤ := if jarThreshold g P k ≤ a then 1 else 0
  have hy' : jarImage (jarNextCut g P k a) y = y+i := by
    have := accepted_colour (k := k) hn ha
    unfold jarImage i
    split_ifs <;> omega
  rw [hy']
  change _ ≤ jarSpread g B (a+i) (y+i)
  have ex : x+i-(a+i) = x-a := by omega
  have ey : y+i-(a+i) = y-a := by omega
  apply earn (x := x+i) (u := u+1) _ _ hb
  · rw [ex, ey]; omega
  · rwa [ex]
  · rwa [ey]

/-- Step 1. A unit persists when the optimal step keeps its colour. -/
theorem carry (hn : JarNextCut) (hs : Step P g a x u y v)
    (same : x ≤ k ↔ y ≤ jarNextCut g P k a)
    (hb : ((u+1 : ℤ) : WithBot ℤ) ≤ B (jarImage k x)) :
    ((v+1 : ℤ) : WithBot ℤ) ≤ copyScore P k a g B (jarImage (jarNextCut g P k a) y) := by
  cases hs with
  | wait _ =>
    have he : jarImage (jarNextCut g P k a) x = jarImage k x := by
      unfold jarImage
      split_ifs <;> omega
    rw [he]
    exact hb.trans (spread_keeps _ _ _ _)
  | use hx hy hv ha =>
    apply copy_earns hn hx hy hv ha
    have hcol := same.trans (accepted_colour hn ha)
    have he : jarImage k x = x + if jarThreshold g P k ≤ a then 1 else 0 := by
      unfold jarImage
      split_ifs <;> omega
    rwa [← he]

/-- Step 2. At a change using a launch, both neighbouring images
belong to the footprint placed at the threshold. -/
theorem departure (ho : JarOffsets) (hr : JarReward) (hc : CutChoice) (hn : JarNextCut)
    (hx : x - a ∈ footprint g) (hy : y - a ∈ readers g)
    (hv : v = u + weight g (x-a) (y-a)) (ha : JarAccepts g P a y)
    (turn : ¬ (x ≤ k ↔ y ≤ jarNextCut g P k a))
    (hb : (u : WithBot ℤ) ≤ B (jarImage k x)) :
    |x-a| ≤ 4 ∧ SelectedGain.nearCut a k ∧
    ((v+1 : ℤ) : WithBot ℤ) ≤
      copyScore P k a g (insertScore P k g B) (jarImage (jarNextCut g P k a) y) := by
  have hw := (ho g).2.1
  have hxf := (footprint_iff ho g _).mp hx
  have hcol := accepted_colour (k := k) hn ha
  have hcut := (hc g k).1 P
  refine ⟨abs_le.mpr (by omega), ?_, ?_⟩
  · unfold SelectedGain.nearCut
    omega
  apply copy_earns hn hx hy hv ha
  let r := jarThreshold g P k
  let t : ℤ := x + if r ≤ a then 1 else 0
  have hboth : jarImage k x - r ∈ footprint g ∧ t - r ∈ footprint g ∧
      |(t-r) - (jarImage k x-r)| ≤ 1 := by
    rw [footprint_iff ho, footprint_iff ho, abs_le]
    unfold jarImage t r
    split_ifs <;> omega
  obtain ⟨hread, hwgt⟩ := (hr g).1 _ hboth.1 _ hboth.2.1 hboth.2.2
  exact earn hboth.1 hread hb (add_le_add_right hwgt u)

/-- A change on a wait must come from acceptance of an exterior offer.
The neighbour on the far side of the waiting site keeps its colour. -/
theorem wait_geometry (ho : JarOffsets) (hc : CutChoice) (hn : JarNextCut)
    (hx : x - a ∉ footprint g) (turn : ¬ (x ≤ k ↔ x ≤ jarNextCut g P k a)) :
    let k' := jarNextCut g P k a
    g.2 = true ∧ |x-a| ≤ 4 ∧ SelectedGain.nearCut a k' ∧
      jarImage k x = k'+1 ∧ |jarImage k' x - (k'+1)| = 1 := by
  have ha : JarAccepts g P a x := by
    by_contra he
    apply turn
    rw [← hn g P k a x]
    simp [JarLeftAfter, he]
  have hm : x-a ∈ readers g := by
    by_contra h
    exact turn (outside_colour hn h).symm
  obtain ⟨hw,hw',hf,hplain,hE,_⟩ := ho g
  have hg : g.2 = true := by
    cases e : g.2 with
    | true => rfl
    | false => exact False.elim (hx (by rwa [hf, ← hplain e]))
  have hr := (hE hg).1
  rw [hr, Finset.mem_Icc] at hm
  rw [hf, Finset.mem_Icc] at hx
  have hcol := accepted_colour (k := k) hn ha
  have hcut := (hc g k).1 P
  have hl := outside_colour (P := P) (k := k) (g := g) (a := a) (y := a-2) hn
    (by rw [hr, Finset.mem_Icc]; omega)
  have hr' := outside_colour (P := P) (k := k) (g := g) (a := a)
    (y := a+(width g : ℤ)+1) hn (by rw [hr, Finset.mem_Icc]; omega)
  refine ⟨hg, abs_le.mpr (by omega), ?_, ?_, ?_⟩
  · unfold SelectedGain.nearCut
    omega
  · unfold jarImage
    split <;> omega
  · unfold jarImage
    rw [abs_eq (by decide : (0:ℤ) ≤ 1)]
    split_ifs <;> omega

/-- Under E a move by one from any covered column earns at least zero,
including a move to the exterior reader on either side. -/
theorem adjacent_E (ho : JarOffsets) (hr : JarReward) (he : g.2 = true)
    {j c : ℤ} (hj : j ∈ footprint g) (h : |c-j| ≤ 1) :
    c ∈ readers g ∧ 0 ≤ weight g j c := by
  by_cases h' : c ∈ footprint g
  · obtain ⟨hc, hw⟩ := (hr g).1 j hj c h' h
    exact ⟨hc, by omega⟩
  rw [footprint_iff ho] at hj h'
  rw [abs_le] at h
  obtain ⟨hl, hr'⟩ := (hr g).2.1 he
  rcases (show (c = -1 ∧ j = 0) ∨ (c = (width g : ℤ) ∧ j = (width g : ℤ)-1) by
    omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hl
  · exact hr'

theorem hole_covered (ho : JarOffsets) (hc : CutChoice) (P : JarBoard) (k : ℤ) (g : Mark) :
    k+1 - jarThreshold g P k ∈ footprint g := by
  rw [footprint_iff ho]
  have := (hc g k).1 P
  omega

/-- Step 3. The first mark raises the score at the missing image.
The second transfers that score to its neighbour. -/
theorem after_wait (ho : JarOffsets) (hr : JarReward) (hc : CutChoice)
    (he : g.2 = true) (e : Mark) (hxy : |y - (k+1)| = 1)
    (hb : (u : WithBot ℤ) ≤ B (k+1)) :
    ((u+1 : ℤ) : WithBot ℤ) ≤ insertScore P k g (insertScore P k e B) y := by
  have h₁ := hole_covered ho hc P k e
  obtain ⟨hc₁, hw₁⟩ := (hr e).1 _ h₁ _ h₁ (by simp)
  have hin : ((u+1 : ℤ) : WithBot ℤ) ≤ insertScore P k e B (k+1) :=
    earn h₁ hc₁ hb (by omega)
  have h₂ := hole_covered ho hc P k g
  obtain ⟨hc₂, hw₂⟩ := adjacent_E ho hr he (c := y - jarThreshold g P k) h₂ (by
    rw [show y - jarThreshold g P k - (k+1 - jarThreshold g P k) = y - (k+1) by omega, hxy])
  exact earn h₂ hc₂ hin (by omega)

end TetrominoDeposition.LineVariance.LastChange.Path
