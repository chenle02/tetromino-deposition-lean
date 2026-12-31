/- Le Chen. T:sh-order. -/
module

public import TetrominoDeposition.Sh.AnchorTarget
public import TetrominoDeposition.Sh.PathProof
public import TetrominoDeposition.Cell.TwoProfiles.Search.Coins
public import TetrominoDeposition.Cell.ReflectRoute
public import TetrominoDeposition.Cell.RestartClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Anchor

open Graphical Cell

variable {n m : Counts} {ρ u v a : ℝ} {w w' : Window} {x y z i : ℤ} {side : EndFixed}

/-- The best tilted value over the offsets that have a path. -/
def peak (f : ℤ → ℝ) (v : ℝ) : ℝ := sSup {a | ∃ i : ℤ, 0 ≤ f i ∧ a = f i + v * i}

/-- The tilt by the offset of the free end. -/
def slope (side : EndFixed) (u : ℝ) : ℝ :=
  match side with
  | .output => u
  | .input => -u

/-- The values by the offset of the free end. -/
def fan (ρ : ℝ) (n : Counts) (w : Window) (z : ℤ) (side : EndFixed) (i : ℤ) : ℝ :=
  pairValue ρ n w (side.start z i) (side.finish z i)

lemma unit_mem (h : ρ ∈ Ioc (0 : ℝ) 1) : ρ ∈ Icc (0 : ℝ) 1 := ⟨h.1.le,h.2⟩

lemma values_nonneg (hρ : ρ ∈ Icc (0 : ℝ) 1) {s t : Time}
    (h : v ∈ valuesAt ρ n full s t x y) : 0 ≤ v := by
  obtain ⟨cs,-,rfl⟩ := h
  exact (mul_nonneg hρ.1 (Nat.cast_nonneg _)).trans (reward_bounds hρ cs).1

lemma best_nonneg (hρ : ρ ∈ Icc (0 : ℝ) 1) {s t : Time}
    (h : best ρ n full s t x y = ↑a) : 0 ≤ a := by
  unfold best at h
  dsimp only at h
  split at h
  · rw [← WithBot.coe_inj.mp h]
    exact Real.sSup_nonneg fun _ => values_nonneg hρ
  · simp at h

lemma pair_coe (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    best ρ n full w.val.1 w.val.2 x y = ↑a ↔ 0 ≤ a ∧ pairValue ρ n w x y = a := by
  constructor
  · intro h
    exact ⟨best_nonneg hρ h,by simp [pairValue,h]⟩
  · rintro ⟨h,e⟩
    rcases eq_or_ne (best ρ n full w.val.1 w.val.2 x y) ⊥ with hb | hb
    · simp only [pairValue,hb,WithBot.unbotD_bot] at e
      linarith
    · obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.mp hb
      simp only [pairValue,← hc,WithBot.unbotD_coe] at e
      rw [← hc,e]

lemma pair_path (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    best ρ n full w.val.1 w.val.2 x y ≠ ⊥ ↔ 0 ≤ pairValue ρ n w x y := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.mp h
    obtain ⟨h0,he⟩ := (pair_coe hρ).mp hc.symm
    rwa [he]
  · intro h e
    rw [(pair_coe hρ).mpr ⟨h,rfl⟩] at e
    simp at e

lemma pair_ge (hρ : ρ ∈ Icc (0 : ℝ) 1) : -1 ≤ pairValue ρ n w x y := by
  by_cases h : best ρ n full w.val.1 w.val.2 x y = ⊥
  · simp [pairValue,h]
  · linarith [(pair_path hρ).mp h]

lemma score_top (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    score ρ n full z w side u = peak (fan ρ n w z side) (slope side u) := by
  unfold score offers peak
  congr 1
  ext v
  refine exists_congr fun i => ?_
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨h,e⟩ := (pair_coe hρ).mp ha
    rw [show fan ρ n w z side i = a from e]
    refine ⟨h,?_⟩
    cases side <;> simp [EndFixed.start,EndFixed.finish,slope]
  · rintro ⟨h,rfl⟩
    refine ⟨_,(pair_coe hρ).mpr ⟨h,rfl⟩,?_⟩
    cases side <;> simp [EndFixed.start,EndFixed.finish,slope,fan]

/-- A path that gives the score, and its bound by the depth. -/
lemma score_attained (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (he : exactDepth n) :
    (∃ i, 0 ≤ fan ρ n w z side i ∧
      score ρ n full z w side u = fan ρ n w z side i + slope side u * i) ∧
    ∀ i, 0 ≤ fan ρ n w z side i →
      fan ρ n w z side i + slope side u * i ≤ score ρ n full z w side u ∧
      |i| ≤ (depth n z w side : ℤ) ∧ fan ρ n w z side i ≤ depth n z w side := by
  have h := score_max hn he hρ full z w side u
  have key (i : ℤ) : (side.start z i : ℝ) - side.finish z i = (slope side 1) * i := by
    cases side <;> simp [EndFixed.start,EndFixed.finish,slope]
  have hs (i : ℤ) : u * ((side.start z i : ℝ) - side.finish z i) = slope side u * i := by
    rw [key]; cases side <;> simp [slope]
  constructor
  · obtain ⟨i,a,ha,e⟩ := h.1
    obtain ⟨h0,ea⟩ := (pair_coe hρ).mp ha
    exact ⟨i,h0.trans_eq ea.symm,by rw [e,hs]; exact congrArg (· + _) ea.symm⟩
  · intro i hi
    have hb := (pair_coe hρ).mpr ⟨hi,rfl⟩
    exact ⟨h.2 ⟨i,_,hb,by rw [hs]⟩,choice_bound hn he hρ hb⟩

/-! ### Values of the transformed clocks -/

lemma pair_congr {s t s' t' : Time} {x' y' : ℤ}
    (h : valuesAt ρ n full s t x y = valuesAt ρ m full s' t' x' y') :
    best ρ n full s t x y = best ρ m full s' t' x' y' := by
  unfold best
  dsimp only
  rw [h]

lemma pair_shift (d : ℤ) :
    pairValue ρ (shift d n) w x y = pairValue ρ n w (x+d) (y+d) := by
  unfold pairValue
  congr 1
  apply pair_congr
  ext v
  refine exists_congr fun cs => and_congr_left fun _ => exists_congr fun q => ?_
  constructor
  · intro h
    have h' := TwoProfiles.route_shift h (-d)
    rw [show shiftMarks (-d) (marks full) = marks full from rfl] at h'
    have e : shift (-d) (shift d n) = n := by
      funext a
      simp [shift]
    rw [e] at h'
    simpa only [sub_neg_eq_add] using h'
  · intro h
    have h' := TwoProfiles.route_shift h d
    rw [show shiftMarks d (marks full) = marks full from rfl] at h'
    simpa only [add_sub_cancel_right] using h'

lemma reward_neg (cs : List ℤ) : reward ρ (cs.map Neg.neg) = reward ρ cs := by
  have h : (cs.map Neg.neg).count 0 = cs.count 0 := by
    simpa using List.count_map_of_injective cs Neg.neg neg_injective (0 : ℤ)
  simp only [reward,h,List.length_map]

lemma pair_reflect : pairValue ρ (reflectCounts n) w x y = pairValue ρ n w (-x) (-y) := by
  have go {n : Counts} {x y : ℤ} {v : ℝ} (h : v ∈ valuesAt ρ n full w.val.1 w.val.2 x y) :
      v ∈ valuesAt ρ (reflectCounts n) full w.val.1 w.val.2 (-x) (-y) := by
    obtain ⟨cs,⟨q,h⟩,rfl⟩ := h
    exact ⟨_,⟨q,reflect_route h⟩,(reward_neg cs).symm⟩
  unfold pairValue
  congr 1
  apply pair_congr
  ext v
  constructor
  · intro h
    simpa only [reflectCounts_twice] using go h
  · intro h
    simpa only [neg_neg] using go h

lemma pair_elapsed (hn : good n) (a : Time) :
    pairValue ρ (elapsed a n) w x y = pairValue ρ n (moveWindow a w) x y := by
  unfold pairValue
  congr 1
  apply pair_congr
  ext v
  exact exists_congr fun cs => and_congr_left fun _ => exists_congr fun q =>
    (resume_routes hn a (marks full)).2 w y cs x q

/-- A cut of the window joins the values of the two parts. -/
lemma pair_join (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) {s r t : Time} (hsr : s ≤ r)
    (hrt : r ≤ t) (h₁ : 0 ≤ pairValue ρ n ⟨(s,r),hsr⟩ x z)
    (h₂ : 0 ≤ pairValue ρ n ⟨(r,t),hrt⟩ z y) :
    pairValue ρ n ⟨(s,r),hsr⟩ x z + pairValue ρ n ⟨(r,t),hrt⟩ z y ≤
      pairValue ρ n ⟨(s,t),hsr.trans hrt⟩ x y := by
  have e₁ := (pair_coe hρ).mpr ⟨h₁,rfl⟩
  have e₂ := (pair_coe hρ).mpr ⟨h₂,rfl⟩
  have h := join_le (ρ:=ρ) (b:=full) (x:=x) (y:=y) (z:=z) hn hsr hrt
  dsimp only at e₁ e₂
  rw [e₁,e₂,← WithBot.coe_add] at h
  obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le h))
  rw [← hc,WithBot.coe_le_coe] at h
  have e := ((pair_coe (w:=⟨(s,t),hsr.trans hrt⟩) hρ).mp hc.symm).2
  rw [e]
  exact h

end TetrominoDeposition.Sh.Anchor
