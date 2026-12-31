/-
Le Chen. Spatial independence of the low test and the confined return. Book L:rc-apart,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Apart.Geometry
public import TetrominoDeposition.Ring.Apart.Regions
public import TetrominoDeposition.Ring.ConfinedLaw.Closure
public import TetrominoDeposition.Ring.ConditionalReturn.Concatenate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Ring.Separation

open Graphical Lift Confined Intervals Returns

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {L : ℕ}

private lemma return_joins (w : List (Letter L)) (z : ℤ) (g : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    g ≤ ((sSup (confinedWeights w z d) : ℤ) : ℝ) ↔
      joins (Icc z z) {i : ℤ | |(i:ℝ)-z| ≤ d} g (traceRing w) := by
  have htop := confined_greatest w z hd
  rw [Icc_self]
  constructor
  · intro h x hx y hy
    obtain rfl := mem_singleton_iff.mp hx
    obtain rfl := mem_singleton_iff.mp hy
    obtain ⟨V,hp,hv⟩ := htop.1
    exact ⟨_,V,fun i hi => hv i hi,h,hp⟩
  · intro h
    obtain ⟨q,V,hv,hq,hp⟩ := h z rfl z rfl
    exact hq.trans (Int.cast_le.mpr (htop.2 ⟨V,hp,fun _ hi => hv hi⟩))

variable [NeZero L]

/-- A threshold for a return to the same lift is a singleton connection test. -/
lemma return_reader (hm : MarkedClocks α P N M) (ha : 0 < (α:ℝ)) (hL : 3 ≤ L)
    (z : ℤ) {d : ℝ} (hd : 0 ≤ d) (hl : 2*d < (L:ℝ)) (r : Time) (g : ℝ) :
    let W := fun ω => sliceWord L (N ω) (M ω) 0 r
    let G := {ω | g ≤ ((sSup (confinedWeights (W ω) z d) : ℤ) : ℝ)}
    let K := {i : ℤ | |(i:ℝ)-z| ≤ d}
    ∃ D : Set (Cell.Observation → ℕ), MeasurableSet D ∧
      G =ᵐ[P] (fun ω => localData K 0 r (rep L) (N ω) (M ω)) ⁻¹' D := by
  intro W G K
  let lo := ⌈(z:ℝ)-d⌉
  let hi := ⌊(z:ℝ)+d⌋
  have hK : K = Icc lo hi := by
    ext i
    simp only [K,mem_ofPred_eq,lo,hi,mem_Icc,Int.ceil_le,Int.le_floor,abs_le]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hj : InjOn (fun i : ℤ => (i : ZMod L)) (Icc lo hi) := by
    rw [← hK]
    exact inject_band (z := (z:ℝ)) hl
  have hg : G = {ω | joins (Icc z z) K g (traceRing (W ω))} := by
    ext ω
    exact return_joins (W ω) z g hd
  rw [hg,hK]
  obtain ⟨D,md,_,ht⟩ := confinedLaw.{u} lo hi z z g 0 r bot_le
  obtain ⟨_,_,_,_,_,_,_,he,_⟩ := ((ht L hL hj).2 α ha).2 Ω Ω P P N M N M hm hm
  exact ⟨D,md,he⟩

lemma spatial (hm : MarkedClocks α P N M) (ha : 0 < (α:ℝ)) (hL : 6 ≤ L)
    {b : ℝ} (hb : b^2 ≤ (L:ℝ)) {x y : ZMod L} (far : L ≤ 3 * min (y-x).val (x-y).val)
    (r : Time) (g : ℝ) {E : Set (Cell.Observation → ℕ)} (me : MeasurableSet E) :
    let X := fun ω => Cell.fieldOf (N ω) (M ω)
    let J := {z : ℤ | |(z:ℝ) - (x.val:ℤ)| ≤ (L:ℝ)/8}
    let F := X ⁻¹' (Cell.region (projected L J 0 r) ⁻¹' E)
    let W := fun ω => sliceWord L (N ω) (M ω) 0 r
    let G := {ω | g ≤ ((sSup (confinedWeights (W ω) (y.val:ℤ) (b^2/16)) : ℤ) : ℝ)}
    P.real (F ∩ G) = P.real F * P.real G := by
  intro X J F W G
  have hp : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  have hl : 2 * (b^2/16) < (L:ℝ) := by linarith
  obtain ⟨D,md,he⟩ := return_reader hm ha (show 3 ≤ L by omega) y.val (by positivity) hl r g
  have hf : F =ᵐ[P] F := EventuallyEqSet.rfl
  rw [measureReal_congr (hf.inter he),measureReal_congr he]
  exact region_product hm (far_disjoint hb far) 0 r me md

end TetrominoDeposition.Ring.Separation
