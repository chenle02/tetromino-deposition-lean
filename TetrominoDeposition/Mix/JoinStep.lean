/-
Le Chen. One piece of the path in L:power-follow, in sticky units. The site at which the last
piece starts is read from the clocks of that piece alone, so the earlier part is independent.
-/
module

public import TetrominoDeposition.Mix.ManySites
public import TetrominoDeposition.Cell.PrescribedSites

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

universe v

variable {S : Type v} [MeasurableSpace S] {X : Diagram S}

lemma physical_zero (X : Diagram S) : X.physical 0 = 0 := by simp [Diagram.physical]

lemma unjoined_start (X : Diagram S) (s : ℝ) (x y : ℤ) (c : ℝ) :
    unjoined X 0 s x y c =ᵐ[X.law]
      missedLink X.N X.B (X.physical s) x y ((c + X.drift*s)/X.d) := by
  have h := unjoined_physical X 0 s x y c
  rw [physical_zero] at h
  simpa only [joinFailure,missedLink,zero_add] using h

lemma unjoined_shift (X : Diagram S) (t s : ℝ) (x y : ℤ) (c : ℝ) :
    NullMeasurableSet (unjoined X t s x y c) X.law ∧
      X.law.real (unjoined X t s x y c) = X.law.real (unjoined X 0 s x y c) := by
  have h := prescribed_shift X.clocks (X.physical t) (X.physical s) x y ((c + X.drift*s)/X.d)
  refine ⟨h.1.congr (unjoined_physical X t s x y c).symm,?_⟩
  rw [measureReal_congr (unjoined_physical X t s x y c),h.2,
    measureReal_congr (unjoined_start X s x y c)]

lemma unjoined_mono (X : Diagram S) (t s : ℝ) (x y : ℤ) {c C : ℝ} (h : c ≤ C) :
    unjoined X t s x y c ⊆ unjoined X t s x y C := by
  rintro ω hn ⟨k,hk,hk'⟩
  exact hn ⟨k,hk,h.trans hk'⟩

/-- Scores of the last piece that are far from their speed line, for some test slope. -/
def offLine (X : Diagram S) (u d h : ℝ) (y : ℤ) (U : Finset ℝ) : Set S :=
  ⋃ p ∈ U, {ω | h < |X.score u d p y ω - d*X.speed p|}

lemma off_line_bound {u d h R : ℝ} {U : Finset ℝ} {y : ℤ} (hU : U.card ≤ 4) (hR : 0 ≤ R)
    (hb : ∀ p ∈ U, X.law.real {ω | h < |X.score 0 d p y ω - d*X.speed p|} ≤ R) :
    X.law.real (offLine X u d h y U) ≤ 4*R := by
  unfold offLine
  have each : ∀ p ∈ U, X.law.real {ω | h < |X.score u d p y ω - d*X.speed p|} ≤ R := by
    intro p hp
    have hm : MeasurableSet {z : ℝ | h < |z - d*X.speed p|} :=
      measurableSet_lt measurable_const
        (show Measurable (fun z : ℝ => |z - d*X.speed p|) by fun_prop)
    have hl := congrArg ENNReal.toReal
      (((X.score_law Speed.lineInput u d p y).trans
        (X.score_law Speed.lineInput 0 d p y).symm).measure_mem_eq hm)
    exact hl.trans_le (hb p hp)
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum each).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hU) hR

/-- The path chosen by the slope m, with its reward at every other slope. -/
lemma piece_winner (X : Diagram S) {u d : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) (y : ℤ) (m : ℝ) :
    let J := selectedSite X.N X.B (X.physical u) (X.physical d) y (m/X.d)
    ∀ᵐ ω ∂X.law, ∃ k ∈ weightsAt (X.N ω) (marks (X.B ω)) (X.physical u) (X.physical (u+d))
        (J ω) y,
      X.d*k - X.drift*d + m*((J ω:ℝ)-y) = X.score u d m y ω ∧
      ∀ w : ℝ, X.d*k - X.drift*d + w*((J ω:ℝ)-y) ≤ X.score u d w y ω := by
  intro J
  have eq (ω : S) (w : ℝ) : X.score u d w y ω =
      X.d*laterValue (X.N ω) (marks (X.B ω)) (X.physical u) (X.physical d) y (w/X.d) -
        X.drift*d := by
    rw [Diagram.score,slab_span]
    simp only [laterValue,laterScores,move_initial,scores]
  have mul (w Z k : ℝ) : X.d*(k+w/X.d*Z) = X.d*k+w*Z := by
    field_simp [X.d_pos.ne']
  filter_upwards [X.kernel_search] with ω hn
  obtain ⟨k,hk,h₁,h₂⟩ :=
    chosen_weight hn.1 hn.2 (marks (X.B ω)) (X.physical u) (X.physical d) y (m/X.d)
  rw [← X.physical_add hu hd] at hk
  refine ⟨k,hk,?_,fun w => ?_⟩
  · rw [eq,← h₁,mul]
    simp only [J,selectedSite]
    ring
  · have h := mul_le_mul_of_nonneg_left (h₂ (w/X.d)) X.d_pos.le
    rw [mul] at h
    rw [eq]
    simp only [J,selectedSite]
    linarith

/-- One step backwards. If the tests pass, the last piece starts from a site in G, and the
earlier path from x to that site is independent of it. -/
theorem join_step {u d h R D c m : ℝ} {U : Finset ℝ} {x y : ℤ} {G : ℤ → Prop} {V : ℤ → ℝ}
    (hu : 0 ≤ u) (hd : 0 ≤ d) (hU : U.card ≤ 4) (hm : m ∈ U) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hb : ∀ p ∈ U, X.law.real {ω | h < |X.score 0 d p y ω - d*X.speed p|} ≤ R)
    (hf : ∀ z, G z → X.law.real (unjoined X 0 u x z (V z)) ≤ D)
    (hs : ∀ (z : ℤ) (p : ℝ), d*X.speed m - h ≤ p+m*((z:ℝ)-y) →
      (∀ w ∈ U, p+w*((z:ℝ)-y) ≤ d*X.speed w + h) → G z ∧ c ≤ p + V z) :
    X.law.real (unjoined X 0 (u+d) x y c) ≤ 4*R+D := by
  let J := selectedSite X.N X.B (X.physical u) (X.physical d) y (m/X.d)
  obtain ⟨hi,hj⟩ := selection_fresh X.clocks (X.physical u) (X.physical d) y (m/X.d)
  rw [measureReal_congr (unjoined_start X (u+d) x y c),missed_as_failed]
  refine extend_delivery X.clocks (u := X.physical u) zero_le
    (by rw [X.physical_add hu hd]; exact le_self_add) (G := G)
    (U := fun z => (V z + X.drift*u)/X.d) hi hj hD (fun z hz => ?_)
    (off_line_bound (u := u) hU hR hb) ?_
  · rw [← missed_as_failed,← measureReal_congr (unjoined_start X u x z (V z))]
    exact hf z hz
  filter_upwards [piece_winner X hu hd y m] with ω hω hn
  obtain ⟨k,hk,h₁,h₂⟩ := hω
  have ht (p : ℝ) (hp : p ∈ U) : |X.score u d p y ω - d*X.speed p| ≤ h :=
    le_of_not_gt fun hh => hn (mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hp,hh⟩⟩)
  obtain ⟨hg,hc⟩ := hs (J ω) (X.d*k - X.drift*d)
    (by linarith only [(abs_le.mp (ht m hm)).1,h₁])
    (fun w hw => by linarith only [(abs_le.mp (ht w hw)).2,h₂ w])
  refine ⟨hg,k,hk,?_⟩
  have e : (k:ℝ) = X.d*k/X.d := (mul_div_cancel_left₀ _ X.d_pos.ne').symm
  rw [e,← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hc]) X.d_pos.le

end TetrominoDeposition.Mix
