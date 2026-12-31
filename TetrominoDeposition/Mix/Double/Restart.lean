/-
Le Chen. L:mix-double: the second of two intervals of the same length.
The clocks after the age s form a diagram on the same space, independent of the profile at the
age s. A maximum restricted at the middle age lies between the path restricted and the full
maximum. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Respond.Bridge
public import TetrominoDeposition.Ring.ArcGain.Restart
public import TetrominoDeposition.Endgame.TripleMiddleProduct
public import TetrominoDeposition.Endgame.TripleOffersFinite
public import TetrominoDeposition.Ages.BandCurvature

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix.Double

open Graphical Cell
open Ages (Diagram)
open Endgame (Cut height limited limited_max full_max)
open Ring.ArcGain (shiftCounts shiftBits unmark)

section Paths

variable {n : Counts} {b : Bits}

lemma later_route (hn : good n) (s t : Time) (y : ℤ) (p : Endgame.Trail) :
    p ∈ routes (shiftCounts s n) (marks (shiftBits s n b)) 0 t y ↔
      Route n (marks b) s y (Ioc s (s + t)) p.1 p.2.1 p.2.2 := by
  have h := (resume_routes hn s (marks b)).2 ⟨(0, t), bot_le⟩ y p.1 p.2.1 p.2.2
  simp only [add_zero] at h
  exact h

lemma later_good (hn : good n) (s : Time) : good (shiftCounts s n) :=
  (resume_routes hn s (marks fun _ => false)).1

/-- The maximum over the paths that are within r at the age s. -/
lemma middle_bounds (hn : good n) (s t : Time) (r : ℕ) (X : Profile ℝ) :
    let H := fun i => height n b s i X
    limited .path 0 r n b (s + t) X ≤
        limited .start 0 r (shiftCounts s n) (shiftBits s n b) t H ∧
      limited .start 0 r (shiftCounts s n) (shiftBits s n b) t H ≤ height n b (s + t) 0 X := by
  intro H
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hst : s ≤ s + t := le_self_add
  have hl := limited_max (b := shiftBits s n b) (later_good hn s) hr .start t 0 H
  constructor
  · obtain ⟨⟨cs, i, q⟩, ⟨hroute, hbox⟩, he⟩ :=
      (limited_max (b := b) hn hr .path (s + t) 0 X).1
    obtain ⟨j, l, e, k, d, hl₁, he₁, hcs, hq⟩ := Cell.cut_route bot_le hst hroute
    have hj : j = 0 + l.sum := congrArg (fun p : Endgame.Trail => p.2.1) (Cell.route_value hl₁)
    have h₁ : X i + (k : ℝ) ≤ H j :=
      (full_max hn b s j X).2 ⟨(e, i, k), he₁, rfl⟩
    have h₂ := hl.2 ⟨(l, j, d), ⟨(later_route hn s t 0 _).2 hl₁, hj ▸ hbox l e hcs⟩, rfl⟩
    rw [← he]
    change X i + (q : ℝ) ≤ _
    change H j + (d : ℝ) ≤ _ at h₂
    change q = k + d at hq
    rw [hq, Int.cast_add]
    linarith only [h₁, h₂]
  · obtain ⟨⟨l, j, d⟩, ⟨hp, -⟩, he⟩ := hl.1
    obtain ⟨⟨e, i, k⟩, hk, hi⟩ := (full_max hn b s j X).1
    have hu := (full_max hn b (s + t) 0 X).2
      ⟨(l ++ e, i, k + d), Cell.join_route bot_le hst ((later_route hn s t 0 _).1 hp) hk, rfl⟩
    change X i + ((k + d : ℤ) : ℝ) ≤ _ at hu
    change X i + (k : ℝ) = H j at hi
    rw [Int.cast_add] at hu
    rw [← he]
    change H j + (d : ℝ) ≤ _
    linarith only [hi, hu]

lemma limited_shift (hn : good n) (k : Cut) (s : Time) (y : ℤ) (r : ℕ) (X : Profile ℝ) (c : ℝ) :
    limited k y r n b s (fun i => X i - c) = limited k y r n b s X - c := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  refine (limited_max (b := b) hn hr k s y fun i => X i - c).unique ?_
  obtain ⟨⟨p, hp, he⟩, hu⟩ := limited_max (b := b) hn hr k s y X
  constructor
  · refine ⟨p, hp, ?_⟩
    rw [← he]
    unfold Endgame.offer
    ring
  · rintro _ ⟨p, hp, rfl⟩
    have := hu ⟨p, hp, rfl⟩
    unfold Endgame.offer at this ⊢
    linarith

/-- For fixed clocks, the maximum over the starts within r of y is one spatial maximum. -/
lemma limited_offer (hn : good n) (b : Bits) (s : Time) (y : ℤ) (r : ℕ) {d : ℝ} (hd : 0 < d)
    (c : ℝ) : Endgame.Offers.IsOffer (Finset.Icc (y - r) (y + r))
      (fun Q => d * limited .start y r n b s (fun i => Q i / d) - c) := by
  classical
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h0 : (0 : Time) ≤ s := bot_le
  let v := fun i => passage n (marks b) 0 s i y
  let I := (Finset.Icc (y - r) (y + r)).filter fun i => v i ≠ ⊥
  have box (i : ℤ) : i ∈ Finset.Icc (y - r) (y + r) ↔ Endgame.distance i y ≤ (r : ℝ) := by
    rw [Endgame.distance, abs_le, Finset.mem_Icc]
    constructor
    · rintro ⟨h₁, h₂⟩
      constructor
      · have : (y : ℝ) - r ≤ i := by exact_mod_cast h₁
        linarith
      · have : (i : ℝ) ≤ y + r := by exact_mod_cast h₂
        linarith
    · rintro ⟨h₁, h₂⟩
      constructor
      · have : (y : ℝ) - r ≤ i := by linarith
        exact_mod_cast this
      · have : (i : ℝ) ≤ y + r := by linarith
        exact_mod_cast this
  have hit {p : Endgame.Trail} (hp : p ∈ routes n (marks b) 0 s y)
      (hw : Endgame.Within .start y r p) : p.2.1 ∈ I ∧ (p.2.2 : ℝ) ≤ ((v p.2.1).unbotD 0 : ℤ) := by
    have hm : p.2.2 ∈ weightsAt n (marks b) 0 s p.2.1 y := ⟨p.1, hp⟩
    have hle := best_weight hn h0 hm
    have hb : v p.2.1 ≠ ⊥ := ne_bot_of_le_ne_bot WithBot.coe_ne_bot hle
    refine ⟨Finset.mem_filter.2 ⟨(box _).2 hw, hb⟩, ?_⟩
    obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp hb
    change _ ≤ v p.2.1 at hle
    rw [← hk] at hle ⊢
    rw [WithBot.unbotD_coe]
    exact_mod_cast hle
  have scale (u q : ℝ) : d * (u / d + q) - c = u + (d * q - c) := by
    rw [mul_add, mul_div_cancel₀ _ hd.ne']
    ring
  have hI : I.Nonempty := by
    obtain ⟨p, ⟨hp, hw⟩, -⟩ := (limited_max (b := b) hn hr .start s y 0).1
    exact ⟨_, (hit hp hw).1⟩
  refine ⟨I, hI, fun i => d * ((v i).unbotD 0 : ℤ) - c, Finset.filter_subset _ _, ?_⟩
  funext Q
  obtain ⟨⟨p, ⟨hp, hw⟩, he⟩, hu⟩ := limited_max (b := b) hn hr .start s y fun i => Q i / d
  apply le_antisymm
  · obtain ⟨h₁, h₂⟩ := hit hp hw
    refine le_trans ?_ (Finset.le_sup' (fun i => Q i + (d * ((v i).unbotD 0 : ℤ) - c)) h₁)
    rw [← he]
    change d * (Q p.2.1 / d + p.2.2) - c ≤ _
    rw [scale]
    have := mul_le_mul_of_nonneg_left h₂ hd.le
    linarith
  · refine Finset.sup'_le hI _ fun i hi => ?_
    obtain ⟨hi, hb⟩ := Finset.mem_filter.1 hi
    obtain ⟨k, hk, cs, hr⟩ := optimal_weight hn h0 hb
    have := hu ⟨(cs, i, k), ⟨hr, (box i).1 hi⟩, rfl⟩
    change Q i / d + (k : ℝ) ≤ _ at this
    have hv : v i = ↑k := hk
    simp only [hv, WithBot.unbotD_coe]
    rw [← scale]
    linarith [mul_le_mul_of_nonneg_left this hd.le]

end Paths

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

abbrev Record := Counts × Bits

def record (ω : S) : Record := (X.N ω, X.B ω)

/-- The clocks after the sticky age s. -/
def later (s : ℝ) : Diagram S where
  α := X.α
  pos := X.pos
  law := X.law
  prob := X.prob
  N ω := shiftCounts (X.physical s) (X.N ω)
  B ω := shiftBits (X.physical s) (X.N ω) (X.B ω)
  clocks := Ring.ArcGain.restart_marked X.clocks (X.physical s)

/-- The profile at the age s, pinned at zero. -/
def mid (s : ℝ) (z : Profile ℝ × S) (i : ℤ) : ℝ := X.evolve s z.1 z.2 i - X.evolve s z.1 z.2 0

/-- The centred maximum over the starts within r of zero, as a function of the profile and of the
clocks on an interval of the age s. -/
def nearGain (s : ℝ) (r : ℕ) (p : Profile ℝ × Record) : ℝ :=
  X.d * Endgame.readValue .start (X.physical s) 0 r p.2.1 p.2.2 (fun i => p.1 i / X.d) -
    (X.drift * s + s * X.speed 0)

lemma record_meas : Measurable (record X) := X.clocks.1.1.prodMk X.clocks.2.1

lemma nearGain_meas (s : ℝ) (r : ℕ) : Measurable (nearGain X s r) :=
  ((Endgame.read_meas measurable_snd.fst measurable_snd.snd
    (Measurable.of_eval fun _ => measurable_fst.eval.div_const _) .start (X.physical s) 0
    r).const_mul X.d).sub measurable_const

lemma mid_meas (s : ℝ) : Measurable (mid X s) :=
  Measurable.of_eval fun i => (X.evolve_joint s i).sub (X.evolve_joint s 0)

variable {X}

lemma nearGain_eq {ρ : Record} (hn : good ρ.1) (s : ℝ) (r : ℕ) (Q : Profile ℝ) :
    nearGain X s r (Q, ρ) = X.d * limited .start 0 r ρ.1 ρ.2 (X.physical s) (fun i => Q i / X.d) -
      (X.drift * s + s * X.speed 0) := by
  unfold nearGain
  rw [Endgame.read_eq hn (Nat.cast_nonneg r)]

/-- The restriction at the middle age costs less than the restriction of the whole path. -/
theorem second_loss {s : ℝ} (hs : 0 ≤ s) (r : ℕ) {z : Profile ℝ × S} (hn : good (X.N z.2)) :
    let V := nearGain X s r (mid X s z, record (later X s) z.2)
    0 ≤ X.current (2 * s) 0 z - X.current s 0 z - V ∧
      X.current (2 * s) 0 z - X.current s 0 z - V ≤ restrictLoss X .path (2 * s) 0 r z := by
  intro V
  have hp : X.physical (2 * s) = X.physical s + X.physical s := by
    unfold Diagram.physical
    rw [← Real.toNNReal_add (div_nonneg hs X.pos.le) (div_nonneg hs X.pos.le)]
    congr 1
    ring
  let F : Profile ℝ := fun i => z.1 i / X.d
  let H := fun i => height (X.N z.2) (X.B z.2) (X.physical s) i F
  let N' := shiftCounts (X.physical s) (X.N z.2)
  let B' := shiftBits (X.physical s) (X.N z.2) (X.B z.2)
  have hm : (fun i => mid X s z i / X.d) = fun i => H i - H 0 := by
    funext i
    change ((X.d * H i - X.drift * s) - (X.d * H 0 - X.drift * s)) / X.d = _
    rw [sub_sub_sub_cancel_right, ← mul_sub, mul_div_cancel_left₀ _ X.d_pos.ne']
  have hV : V = X.d * (limited .start 0 r N' B' (X.physical s) H - H 0) -
      (X.drift * s + s * X.speed 0) := by
    change nearGain X s r (mid X s z, (N', B')) = _
    rw [nearGain_eq (later_good hn _), hm,
      limited_shift (later_good hn _)]
  have h₁ : X.current s 0 z = X.d * H 0 - X.drift * s - z.1 0 - s * X.speed 0 := rfl
  have h₂ : X.current (2 * s) 0 z = X.d * height (X.N z.2) (X.B z.2) (X.physical s + X.physical s)
      0 F - X.drift * (2 * s) - z.1 0 - 2 * s * X.speed 0 := by
    rw [← hp]
    rfl
  have h₃ : restrictLoss X .path (2 * s) 0 r z = X.d * height (X.N z.2) (X.B z.2)
      (X.physical s + X.physical s) 0 F - X.d * limited .path 0 r (X.N z.2) (X.B z.2)
      (X.physical s + X.physical s) F := by
    rw [← hp]
    rfl
  obtain ⟨hl, hu⟩ := middle_bounds (b := X.B z.2) hn (X.physical s) (X.physical s) r F
  have hl := mul_le_mul_of_nonneg_left hl X.d_pos.le
  have hu := mul_le_mul_of_nonneg_left hu X.d_pos.le
  rw [h₁, h₂, h₃, hV]
  constructor
  · linarith only [hu]
  · linarith only [hl]

/-- The loss of the first interval, when the starts are restricted. -/
lemma first_loss (s : ℝ) (r : ℕ) {z : Profile ℝ × S} (hn : good (X.N z.2)) (h0 : z.1 0 = 0) :
    X.current s 0 z - nearGain X s r (z.1, record X z.2) = restrictLoss X .start s 0 r z := by
  rw [nearGain_eq (ρ := record X z.2) hn]
  change X.d * height (X.N z.2) (X.B z.2) (X.physical s) 0 (fun i => z.1 i / X.d) - X.drift * s -
    z.1 0 - s * X.speed 0 - (X.d * limited .start 0 r (X.N z.2) (X.B z.2) (X.physical s)
      (fun i => z.1 i / X.d) - (X.drift * s + s * X.speed 0)) =
    X.d * height (X.N z.2) (X.B z.2) (X.physical s) 0 (fun i => z.1 i / X.d) -
      X.d * limited .start 0 r (X.N z.2) (X.B z.2) (X.physical s) (fun i => z.1 i / X.d)
  rw [h0]
  ring

variable {ξ : Gaussian.Law} [IsProbabilityMeasure ξ]

lemma record_later (s : ℝ) : X.law.map (record (later X s)) = X.law.map (record X) :=
  (Ring.ArcGain.restart_identDistrib X.clocks (X.physical s)).map_eq

/-- The later clocks are independent of the profile at the age s. -/
theorem mid_law (s : ℝ) :
    (ξ.prod X.law).map (fun z => (mid X s z, record (later X s) z.2)) =
      ((ξ.prod X.law).map (mid X s)).prod (X.law.map (record X)) := by
  let past := fun ω => stopped (X.N ω) (marks (X.B ω)) (X.physical s)
  have hin := X.clocks.1.1.prodMk (marks_meas.comp X.clocks.2.1)
  have hpast : Measurable past := (measurable_stopped (X.physical s)).comp hin
  have hrec : Measurable (record (later X s)) := record_meas _
  have hi : IndepFun (record (later X s)) past X.law := by
    have h := (markedRestart.2 (cellLaw X.α) S X.law X.N (marks ∘ X.B)
      (cell_inputs X.clocks) (X.physical s)).1
    exact (h.symm.comp (Ring.ArcGain.unmark_meas.comp measurable_fst) measurable_fst)
  choose read hm he using fun i : ℤ => real_flow_causal 0 (X.physical s) i
  let h : (Counts × Marks) × Profile ℝ → Profile ℝ := fun q i =>
    (X.d * read i (q.1, fun j => q.2 j / X.d) - X.drift * s) -
      (X.d * read 0 (q.1, fun j => q.2 j / X.d) - X.drift * s)
  have hh : Measurable h := by
    have hf : Measurable fun q : (Counts × Marks) × Profile ℝ => (q.1, fun j => q.2 j / X.d) :=
      measurable_fst.prodMk (Measurable.of_eval fun _ => measurable_snd.eval.div_const _)
    exact Measurable.of_eval fun i => (((hm i).comp hf).const_mul X.d |>.sub_const _).sub
      (((hm 0).comp hf).const_mul X.d |>.sub_const _)
  have eh (w : S × Profile ℝ) : h (past w.1, w.2) = mid X s w.swap := by
    funext i
    simp only [h, mid, Diagram.evolve, he]
    rfl
  have hp := Endgame.Triple.AtCut.read_product (P := X.law) ξ hrec hpast hi hh
  simp only [eh] at hp
  have hs : (X.law.prod ξ).map Prod.swap = ξ.prod X.law := Measure.prod_swap
  have m₁ := mid_meas X s
  have m₂ : Measurable (fun z : Profile ℝ × S => (mid X s z, record (later X s) z.2)) :=
    m₁.prodMk (hrec.comp measurable_snd)
  have e₁ : (X.law.prod ξ).map (fun w => mid X s w.swap) = (ξ.prod X.law).map (mid X s) := by
    rw [← hs, Measure.map_map m₁ measurable_swap]
    rfl
  rw [e₁, record_later] at hp
  have m₃ : Measurable (fun w : S × Profile ℝ => (record (later X s) w.1, mid X s w.swap)) :=
    (hrec.comp measurable_fst).prodMk (m₁.comp measurable_swap)
  have hq := congrArg (Measure.map Prod.swap) hp
  rw [Measure.prod_swap, Measure.map_map measurable_swap m₃] at hq
  rw [← hq, ← hs, Measure.map_map m₂ measurable_swap]
  rfl

end TetrominoDeposition.Mix.Double
