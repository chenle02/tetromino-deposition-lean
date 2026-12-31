/-
Le Chen. Pay for every subinterval on the event that the finite tests pass. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalBox.Probability
public import TetrominoDeposition.Ring.DyadicBox.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Box

open Graphical Lift Confined

lemma tests_suffice {B : ℝ → ℝ} {s t : Time} {n : Counts} {m : Cell.Bits}
    {z D v H U K : ℝ} {k : ℕ} (hn : regular n) (hst : s ≤ t)
    (hv : 0 ≤ v) (hH : 1 ≤ H) (hU : 1 ≤ U) (hb : 0 < B ((t:ℝ)-s))
    (hpos : ∀ j ≤ k, 0 < B (((t:ℝ)-s) / 2^j))
    (hsum : 2 * (∑ j ∈ Finset.range (k+1), H * (U + (j:ℝ)) * B (((t:ℝ)-s) / 2^j)) +
      2 * v * (((t:ℝ)-s) / 2^k) ≤ K * B ((t:ℝ)-s) * U)
    (htest : ∀ j ≤ k, ∀ i < 2^j, tested B s t z D v H U j i n m) :
    let b := B ((t:ℝ)-s)
    allSubintervals {x | |(x:ℝ)-z| ≤ D*b^2} s t v (1/(2*b)) (K*b*U) n m := by
  intro b a r ha har hr w hi ho hw x y q V hV path
  let E := fun j : ℕ => H * (U + (j:ℝ)) * B (((t:ℝ)-s) / 2^j)
  have he : ∀ j ≤ k, 0 ≤ E j := fun j hj =>
    mul_nonneg (zero_le_one.trans (test_parameter hU hH j)) (hpos j hj).le
  have result := (dyadicBox n m hn).2 s t hst {x | |(x:ℝ)-z| ≤ D*b^2} k v (1/(2*b)) E
    hv (by unfold b; positivity) he htest a r ha har hr w hi ho hw x y q V hV path
  rw [mesh_real hst] at result
  exact result.trans (sub_le_sub hsum le_rfl)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {v : ℝ} {B : ℝ → ℝ}
  {t₀ a R A c : ℝ} {s t : Time}

lemma box_failure (hm : MarkedClocks α P N M) (hp : fullPenalty P N M v B t₀ A c)
    (hr : firstRatios B t₀ a R) (hA : 0 < A) {H K : ℝ} (hH : 1 ≤ H) (hc : 8 ≤ c*H)
    (hv : 0 ≤ v) (hst : s ≤ t) (ht : t₀ ≤ (t:ℝ)-s)
    (k : ℕ) (hk : ∀ j ≤ k, t₀ ≤ ((t:ℝ)-s) / 2^j)
    (z D u : ℝ) (hd : 1 ≤ D) (hu : 1 ≤ u)
    (hsum : let U := u + Real.log (2+D)
            let T := (t:ℝ)-s
            2 * (∑ j ∈ Finset.range (k+1), H * (U + (j:ℝ)) * B (T / 2^j)) +
              2 * v * (T / 2^k) ≤ K * B T * U) :
    let b := B ((t:ℝ)-s)
    P.real {ω | ¬ allSubintervals {x | |(x:ℝ)-z| ≤ D*b^2} s t v (1/(2*b))
      (K*b*(u + Real.log (2+D))) (N ω) (M ω)} ≤ 4*A * Real.exp (-u) := by
  intro b
  apply le_trans _ (tests_failure hm hp hr hA hH hc hst ht k hk z D u hd hu)
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [regular_ae hm.1] with ω hn
  intro hf
  by_contra h
  apply hf
  apply tests_suffice (k:=k) hn hst hv hH (log_parameter hu hd) (hr.2.2.2.1 _ ht)
    (fun j hj => hr.2.2.2.1 _ (hk j hj)) hsum
  intro j hj i hi
  exact of_not_not fun bad =>
    h (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
      mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,bad⟩⟩)

end TetrominoDeposition.Ring.Box
