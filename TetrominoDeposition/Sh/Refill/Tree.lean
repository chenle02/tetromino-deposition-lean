/- Le Chen. R4. Nested tests. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.ReadTests
public import TetrominoDeposition.Sh.Refill.Kernel
public import TetrominoDeposition.Sh.Refill.Weights

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

namespace Watch
open AnchorTestCount

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {g : ℝ → ℝ} {s : Schedule} {d : Data}
  {ρ ζ τ K q σ γ t b₀ : ℝ} {i j k : ℕ} {z y : Cut}

variable (a : Kernel P N) (s : Schedule) (S : Scales) (d : Data) (E F : Family)

def first (j : ℕ) (z : Cut) := a.weight (Q s S d j z) (E j z)

def child (j : ℕ) (z : Cut) (i : ℕ) (y : Cut) : Ω → ℝ≥0∞ :=
  if sub (Q s S d j z) (Q s S d i y) then a.weight (Q s S d i y) (F j z ∩ E i y)
  else fun _ => 0

variable {s S d E F} {G : Family}

omit [IsProbabilityMeasure P] in
lemma child_out (hF : BadAt P N s S d ρ τ σ F) (hE : CountsAt P N s S d ρ K G E)
    {f : Ω → ℝ≥0∞} (hf : Off N (region (Q s S d j z)) f) :
    Off N (region (Q s S d i y)) (f * child a s S d E F j z i y) := by
  unfold child
  split
  · rename_i h
    exact product (smaller hf h)
      (a.out _ _ ((hF.meas _ _).inter (hE.mE _ _)))
  · rw [show (fun _ : Ω => (0:ℝ≥0∞)) = 0 from rfl,mul_zero]
    exact constant _ _ 0

lemma first_sum (hN : Clocks P N) (hK : 0 < K) (hE : CountsAt P N s S d ρ K G E)
    (hj : j ∈ scales ρ d.n) :
    ∑ z ∈ mesh S d ρ (radius j), ∫⁻ ω, first a s S d E j z ω ∂P ≤
      ENNReal.ofReal (2*(1+K)) := by
  simp_rw [first,a.mean _ (hE.mE _ _)]
  refine Weights.initial (s := fun z => hit N (E j z)) (fun z _ => hit_meas hN (hE.mE j z)) hK ?_
  simpa using hE.moment j hj _ (Finset.Subset.refl _) (fun _ => 1) measurable_const (constant _ _ _)

omit [IsProbabilityMeasure P] in
lemma child_sum (hs : S.Physical g) (hN : Clocks P N) (ht : S.t₀ ≤ radius i)
    (hF : BadAt P N s S d ρ τ σ F) (hE : CountsAt P N s S d ρ K G E)
    (hτ : 0 < τ) (hq : 0 < q) (h : 4*(τ*K) ≤ q^2)
    (hj : j ∈ scales ρ d.n) (hi : i ∈ scales ρ d.n) (hz : z ∈ mesh S d ρ (radius j))
    {f : Ω → ℝ≥0∞} (hf : Measurable f) (hout : Off N (region (Q s S d j z)) f) :
    ∑ y ∈ mesh S d ρ (radius i), ∫⁻ ω, f ω * child a s S d E F j z i y ω ∂P ≤
      ENNReal.ofReal q * ∫⁻ ω, f ω ∂P := by
  let I := mesh S d ρ (radius i)
  let T := I.filter (fun y => sub (Q s S d j z) (Q s S d i y))
  have hT := Finset.filter_subset (fun y => sub (Q s S d j z) (Q s S d i y)) I
  have hoff : Off N (fun x u => ∃ y ∈ T, rect d S (radius i) y x u) f := by
    apply smaller hout
    rintro x u ⟨y,hy,hr⟩
    exact (Finset.mem_filter.mp hy).2 x u (inside hs ht s x u hr)
  refine le_trans (b := ∑ y ∈ T, (2 * ∫⁻ ω, f ω * (hit N (F j z) ω * hit N (E i y) ω) ∂P))
    ?_ (Weights.step (s := fun y => hit N (E i y)) (fun y _ => hit_meas hN (hE.mE i y))
      hf (hit_meas hN (hF.meas j z)) (hit_sq N _) hτ.le hq h
      ((hF.data j hj z hz).2 f hf hout) (hE.moment i hi T hT f hf hoff))
  unfold T
  rw [Finset.sum_filter]
  apply le_of_eq
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hsub : sub (Q s S d j z) (Q s S d i y)
  · rw [ite_eq_left hsub,child,ite_eq_left hsub,a.integrate _ _ ((hF.meas _ _).inter (hE.mE _ _))
      f hf (smaller hout hsub)]
    simp_rw [hit_inter]
  · simp [child,hsub]

lemma nested (hs : S.Physical g) (hN : Clocks P N) (hr : Room S d ρ t)
    (hF : BadAt P N s S d ρ τ σ F) (hE : CountsAt P N s S d ρ K G E)
    (hK : 0 < K) (hτ : 0 < τ) (hq : 0 < q) (h : 4*(τ*K) ≤ q^2) (k : ℕ) :
    Nested P (scales ρ d.n) k (2*(1+K)) q (fun j => mesh S d ρ (radius j))
      (first a s S d E) (child a s S d E F) (fun j z => Off N (region (Q s S d j z))) := by
  constructor
  · exact fun j z => a.meas _ _ (hE.mE j z)
  · intro j z i y
    unfold child
    split
    · exact a.meas _ _ ((hF.meas j z).inter (hE.mE i y))
    · exact measurable_const
  · exact fun j _ z _ => a.out _ _ (hE.mE j z)
  · exact fun _ _ _ _ _ _ _ _ _ _ _ hf => child_out a hF hE hf
  · exact fun _ hj => first_sum a hN hK hE hj
  · exact fun _ hj i hi _ _ hz _ hf ho =>
      child_sum a hs hN (hr i hi).2.1 hF hE hτ hq h hj hi hz hf ho

end Watch

end TetrominoDeposition.Sh.Refill
