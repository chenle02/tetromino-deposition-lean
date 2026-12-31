/-
Le Chen. Unit (iii) AffineTails: on exact-depth clocks, `passage`
and `weightsAt` on `(a, s]` are unchanged when `a` varies within an interval free
of rings at anchors within a bounded spatial cone. Budget `cs.length` is bounded
by `scoreDepth` on the fixed window `(0, s]`, independent of `a`.
-/
module

public import TetrominoDeposition.Speed.AffineTails.PassageLocal
public import TetrominoDeposition.Cell.PassageValue
public import TetrominoDeposition.Cell.RouteSize

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

lemma series_start_mono {n : Counts} {J C : Finset ℤ} :
    ∀ {k : ℕ} {x : ℤ} {a a' : Time} {w w' : Set Time}, series n a J C k x w →
      a' ≤ a → w ⊆ w' → series n a' J C k x w' := by
  intro k
  induction k with
  | zero => intro x a a' w w' h ha hw; trivial
  | succ k ih =>
      intro x a a' w w' h ha hw
      obtain ⟨u, hu, j, hj, hr, c, hc, tail⟩ := h
      refine ⟨u, hw hu, j, hj, hr, c, hc, ?_⟩
      apply ih tail ha
      intro v hv
      exact ⟨lt_of_le_of_lt ha hv.1, hv.2⟩

/-- Any route on `(a, s]` has `cs.length` at most `scoreDepth` on `(0, s]`. -/
lemma route_len_le_scoreDepth {n : Counts} {b : Marks} {a s : Time} {y x : ℤ} {cs : List ℤ} {q : ℤ}
    (he : exactDepth n) (hcs : Route n b a y (Ioc a s) cs x q) :
    cs.length ≤ scoreDepth n y (initialWindow s) .output := by
  obtain ⟨-, -, hfe⟩ := route_bounds _ _ _ _ _ _ _ _ hcs
  have hser : series n a outputs inputs cs.length y (Ioc a s) := by
    exact (hfe .output).1
  have ha0 : (0 : Time) ≤ a := bot_le
  have hs0 : (0 : Time) ≤ s := bot_le
  have hser0 : series n (0 : Time) outputs inputs cs.length y (Ioc (0 : Time) s) :=
    series_start_mono hser ha0 (fun v hv => ⟨lt_of_le_of_lt ha0 hv.1, hv.2⟩)
  have hiff := he .output outputs inputs (0 : Time) s hs0 y cs.length
  exact hiff.mp hser0

lemma weightsAt_eq_of_ring_free {n : Counts} {b : Marks} {a1 a2 s : Time} {x y : ℤ}
    (he : exactDepth n) (h12 : a1 ≤ a2) (_hs : a2 ≤ s)
    (hfree : ∀ v : Time, a1 < v → v ≤ a2 → ∀ a₀ : ℤ,
      |a₀ - y| ≤ 4 * (scoreDepth n y (initialWindow s) .output : ℤ) + 4 → ¬ ring n a₀ v) :
    weightsAt n b a1 s x y = weightsAt n b a2 s x y := by
  set m : ℕ := scoreDepth n y (initialWindow s) .output with hm_def
  have hrel : RouteWinRel n b a1 a2 (Ioc a1 s) (Ioc a2 s) (4 * (m : ℤ)) y := by
    refine ⟨by positivity, h12, (fun v hv => hv.1), (fun v hv => hv.1), ?_, ?_, ?_⟩
    · intro v hav
      constructor
      · intro hv
        exact ⟨hav, hv.2⟩
      · intro hv
        exact ⟨h12.trans_lt hv.1, hv.2⟩
    · intro v hv z hz
      exact ⟨hz.1, (lt_of_lt_of_le hz.2 hv.2).le⟩
    · intro x' hx' v hv hva2 hcov
      obtain ⟨a₀, g, fire, hit⟩ := hcov
      have hfp := Finset.mem_Icc.mp (footprint_range g (x' - a₀) hit)
      have hring : ring n a₀ v := fire.1
      have hx'm : |x' - y| ≤ 4 * (m : ℤ) := hx'
      have ha₀_bound : |a₀ - y| ≤ 4 * (m : ℤ) + 4 := by
        rw [abs_le] at hx'm ⊢
        omega
      exact hfree v hv.1 hva2 a₀ ha₀_bound hring
  ext q'
  simp only [weightsAt, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨cs, hcs⟩
    have hlen : cs.length ≤ m := route_len_le_scoreDepth he hcs
    exact ⟨cs, (route_iff_of_rel a1 a2 (Ioc a1 s) (Ioc a2 s) (Nat.zero_le m) cs y x q' hlen hrel).mp hcs⟩
  · rintro ⟨cs, hcs⟩
    have hlen : cs.length ≤ m := route_len_le_scoreDepth he hcs
    exact ⟨cs, (route_iff_of_rel a1 a2 (Ioc a1 s) (Ioc a2 s) (Nat.zero_le m) cs y x q' hlen hrel).mpr hcs⟩

lemma passage_eq_of_ring_free {n : Counts} {b : Marks} {a1 a2 s : Time} {x y : ℤ}
    (he : exactDepth n) (h12 : a1 ≤ a2) (hs : a2 ≤ s)
    (hfree : ∀ v : Time, a1 < v → v ≤ a2 → ∀ a₀ : ℤ,
      |a₀ - y| ≤ 4 * (scoreDepth n y (initialWindow s) .output : ℤ) + 4 → ¬ ring n a₀ v) :
    passage n b a1 s x y = passage n b a2 s x y := by
  unfold passage
  rw [weightsAt_eq_of_ring_free he h12 hs hfree]

end AffineTails
end TetrominoDeposition.Speed
