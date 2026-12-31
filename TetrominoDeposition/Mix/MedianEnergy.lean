/-
Le Chen. `UniformChoices` from `UniformRanges` and `UniformRamps`. The library's assembly
`StripChoices.steps` fixes no constant after the fraction, so it applies to the clocks behind
the sticky scores, with heights and slopes divided by d.
-/
module

public import TetrominoDeposition.Mix.MedianModel
public import TetrominoDeposition.Mix.SpeedGrid

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

/-- The velocity of the clocks is the sticky speed taken back to the units of the clocks. -/
lemma back_speed {S : Type*} [MeasurableSpace S] (X : Diagram S) :
    Units.back X.d (X.α * X.drift) (fun w => X.α * X.speed w) =
      velocity X.law X.N (marks ∘ X.B) := by
  have hd := (unit_pos X).ne'
  have h2 : X.d * X.d = X.α := Real.mul_self_sqrt X.pos.le
  funext w
  simp only [Units.back, Diagram.speed, mul_div_cancel_left₀ _ hd]
  rw [← mul_add, sub_add_cancel, ← h2]
  field_simp

/-- A supporting line of the clock velocity gives one of the sticky speed. -/
lemma sticky_support {S : Type*} [MeasurableSpace S] (X : Diagram S) (u w : ℝ) :
    X.speed u + leftRate (velocity X.law X.N (marks ∘ X.B)) (u / X.d) / X.α * (w - u) ≤
      X.speed w := by
  have hd := unit_pos X
  have h2 : X.d * X.d = X.α := Real.mul_self_sqrt X.pos.le
  have h := left_support (cell_convex X.clocks) (u / X.d) (w / X.d)
  have h3 := div_le_div_of_nonneg_right h hd.le
  have h4 : (w / X.d - u / X.d) * leftRate (velocity X.law X.N (marks ∘ X.B)) (u / X.d) / X.d =
      leftRate (velocity X.law X.N (marks ∘ X.B)) (u / X.d) / X.α * (w - u) := by
    rw [← h2]
    field_simp
  rw [h4, sub_div] at h3
  simp only [Diagram.speed]
  linarith

lemma piece_units {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (d : ℝ)
    (D : Ω → Counts × Marks) (G : Counts × Marks → ℝ) (s : Time) (j : ℕ) :
    pieceEnergy P D (fun x => d * G x) s j = d ^ 2 * pieceEnergy P D G s j := by
  simp only [pieceEnergy, pieceMean, integral_const_mul, ← mul_sub, mul_pow, Finset.mul_sum]

/-- The square of the model space with the clocks of the first film. -/
def pairDiagram (X : Diagram Film) (hN : X.N = frames) (hB : X.B = flags) :
    Diagram (Film × Film) where
  α := X.α
  pos := X.pos
  law := X.law.prod X.law
  prob := inferInstance
  N := frames ∘ Prod.fst
  B := flags ∘ Prod.fst
  clocks := pull_marked (by rw [← hN, ← hB]; exact X.clocks) measurePreserving_fst

section Pair

variable {X : Diagram Film} (hN : X.N = frames) (hB : X.B = flags)
include hN hB

lemma film_clocks : MarkedClocks X.α X.law frames flags := by
  rw [← hN, ← hB]
  exact X.clocks

lemma pair_speed : (pairDiagram X hN hB).speed = X.speed := by
  funext u
  have h : velocity (X.law.prod X.law) (frames ∘ Prod.fst) (marks ∘ (flags ∘ Prod.fst))
      (u / X.d) = velocity X.law frames (marks ∘ flags) (u / X.d) :=
    congrFun (velocity_model (pairDiagram X hN hB).clocks (film_clocks hN hB)) _
  change velocity (X.law.prod X.law) (frames ∘ Prod.fst) (marks ∘ (flags ∘ Prod.fst))
    (u / X.d) / X.d - X.drift = _
  rw [h]
  simp only [Diagram.speed, hN, hB]

lemma pair_score (s u : ℝ) (y : ℤ) :
    IdentDistrib (X.score 0 s u y) ((pairDiagram X hN hB).score 0 s u y) X.law
      (pairDiagram X hN hB).law := by
  rw [score_zero, score_zero, hN, hB]
  exact ((gain_equiv (pairDiagram X hN hB).clocks (film_clocks hN hB) (X.physical s)
    (u / X.d) y).symm).comp (u := fun x : ℝ => X.d * x - X.drift * s) (by fun_prop)

end Pair

/-- The scales on the clocks: heights divided by d, at the sticky age of a clock time. -/
lemma clock_scales {X : Diagram Film} {T R : ℝ} {Z : ℝ → ℝ} (hT : 1 ≤ T)
    (h : RampScales ⟨T,zero_le_one.trans hT⟩ R fun t => Z t) :
    RampScales (X.physical T) R fun t => Z (X.α * t) / X.d := by
  have hd := unit_pos X
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hp : (0:ℝ) < X.α := X.pos
  refine ⟨?_,?_,fun t hl ht => ?_⟩
  · rw [physical_cast X hT0]
    exact div_pos (by linarith) hp
  · rw [back_physical X hT0]
    exact div_pos h.main hd
  · have ht' : (t:ℝ) ≤ T / X.α := by rw [← physical_cast X hT0]; exact_mod_cast ht
    rw [physical_cast X hT0] at hl
    have h1 : T / R ≤ X.α * t := by
      have := mul_le_mul_of_nonneg_left hl hp.le
      rwa [div_right_comm, mul_div_cancel₀ _ hp.ne'] at this
    have h2 : X.α * (t:ℝ) ≤ T := by
      rw [mul_comm]
      exact (le_div_iff₀ hp).mp ht'
    obtain ⟨h3,h4,h5⟩ := h.piece ⟨X.α * t,mul_nonneg hp.le t.coe_nonneg⟩ h1 h2
    change 0 < Z (X.α * t) at h3
    change Z T ≤ R * Z (X.α * t) at h4
    change Z (X.α * t) ≤ 2 * √(X.α * t / T) * Z T at h5
    rw [back_physical X hT0, physical_cast X hT0]
    refine ⟨div_pos h3 hd,?_,?_⟩
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h4 hd.le
    · rw [← mul_div_assoc, show (t:ℝ) / (T / X.α) = X.α * t / T by field_simp]
      exact div_le_div_of_nonneg_right h5 hd.le

theorem choices_of_ramps (hr : UniformRanges.{0}) (hm : UniformRamps.{0}) : UniformChoices := by
  intro b hb
  obtain ⟨D,hD,H₁,sel⟩ := hm b hb
  obtain ⟨C₀,hC₀,H₂,part⟩ := hr b hb
  obtain ⟨C,hC,hdiv⟩ := stripDivision D C₀ hD hC₀
  obtain ⟨H₃,div⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop.eventually hdiv).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2040000:ℝ)))
  refine ⟨D,C,hD,hC,max H₁ (max H₂ H₃),fun H hH => ?_⟩
  obtain ⟨T₁,hT₁,sel⟩ := sel H ((le_max_left _ _).trans hH)
  obtain ⟨T₂,-,part⟩ := part H (((le_max_left _ _).trans (le_max_right _ _)).trans hH)
  obtain ⟨div,hH⟩ := div H (((le_max_right _ _).trans (le_max_right _ _)).trans hH)
  obtain ⟨T₃,cut⟩ := eventually_atTop.mp
    (uniform_cutoff (1 + 8 * (Real.exp 1 + 1)) b (periodRatio H))
  refine ⟨max T₁ (max T₂ T₃),hT₁.trans (le_max_left _ _),?_⟩
  intro X a hN hB ha T hT K ζ hz hz' A q N j h hK u hu hs F B m hmed hf
  have h₁ := (le_max_left _ _).trans hT
  have h₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have h₃ := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT1 : 1 ≤ T := hT₁.trans h₁
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  obtain ⟨hv,-,hsym,h0⟩ := sticky_speed X
  have he := fun y => (hsym y).1
  have ht := cut T h₃ X.speed a h0 ha.2.1 (margin_rate (zero_lt_one.trans_le hb) ha).2
  have hc := film_clocks hN hB
  let Y := pairDiagram X hN hB
  have hYv : Y.speed = X.speed := pair_speed hN hB
  have hYr : zeroScore Y T u ∘ reading Y = F ∘ Prod.fst := by
    funext p
    change zeroScore X T u (frames p.1, marks (flags p.1)) = zeroScore X T u (tape p.1)
    rw [← tape_eq]
  have hFs : F = X.score 0 T u 0 := by
    rw [← zero_score X hT0, reading_film hN hB]
  have hFm : AEMeasurable F X.law := by
    rw [hFs]
    exact (pair_score hN hB T u 0).aemeasurable_fst
  have hid : IdentDistrib (F ∘ Prod.fst) F (X.law.prod X.law) X.law :=
    film_law_of_mp measurePreserving_fst hFm
  have hsel := sel (Film × Film) Y a ((margin_copy hYv).mp ha) T h₁ K ζ hz hz'
    (usable_copy hYv (pair_score hN hB) hK) u hu
  rw [hYv, hYr] at hsel
  obtain ⟨c,z,r,hrel,hl,hg,hch,hsh⟩ := hsel hs m (StripChoices.median hid hmed)
    (StripChoices.failure hid hf)
  refine ⟨c,z,r,?_⟩
  intro π Z G s E
  have hπ : 0 < π := Real.rpow_pos_of_pos (zero_lt_one.trans_le hrel.2.2.1) _
  have sc := ramp_scales (T := ⟨T,hT0⟩) hv he hH hK.1 hz hz' ht hrel
  have hl' : rampLevel X.law F B c m z q r A D Z := StripChoices.level hid hl
  have hG' : IdentDistrib (rampTail c m z q ∘ (F ∘ Prod.fst)) (G ∘ tape) (X.law.prod X.law)
      X.law := hid.comp (ramp_meas c m z q)
  have hg' : rampMoment X.law (G ∘ tape) z q π D Z := StripChoices.moment hG' hg
  -- the clocks behind the sticky scores
  have hd := unit_pos X
  have hd2 : 0 < X.d ^ 2 := by positivity
  have ha0 : 0 < a := (margin_rate (zero_lt_one.trans_le hb) ha).1
  have hp : (0:ℝ) < X.α := X.pos
  let κ := X.α * X.drift
  let Tp := X.physical T
  let m' := (m + κ * Tp) / X.d
  let S' := fun t : Time => heightScale h X.speed a u (X.α * t) r / X.d
  let W' := fun t : Time => widthScale h X.speed a u (X.α * t) r
  let v := velocity X.law X.N (marks ∘ X.B)
  let G₁ := rampTail c m' (z / X.d) q ∘ recordScore Tp (u / X.d)
  have hG : G = fun x => X.d * G₁ x := by
    funext x
    exact Units.ramp_units hd c m z q (κ * Tp) _
  have hST : S' Tp = Z / X.d := by
    change heightScale h X.speed a u (X.α * X.physical T) r / X.d = _
    rw [back_physical X hT0]
  have hcl (t : Time) (ht : (Tp:ℝ) / periodRatio H ≤ t) :
      T / periodRatio H ≤ X.α * t := by
    have := mul_le_mul_of_nonneg_left ht hp.le
    rwa [← mul_div_assoc, back_physical X hT0] at this
  have hcj (t : Time) (i : ℕ) (hi : (i:Time) * t = Tp) : (i:ℝ) * (X.α * t) = T := by
    have h1 : (i:ℝ) * (t:ℝ) = Tp := by exact_mod_cast hi
    rw [mul_left_comm, h1, back_physical X hT0]
  have wit : StripChoices.Witness X.α X.law Tp (u / X.d) c m' (z / X.d) q A (periodRatio H)
      π D S' W' := by
    refine ⟨div_pos hl'.1 hd,?_,fun i hi => ?_,?_,?_,?_⟩
    · rw [hST, div_right_comm]
      exact div_le_div_of_nonneg_right hl'.2.2.2.2.1 hd.le
    · rw [← mul_div_assoc, ← Units.mass_units hd]
      exact hl'.2.2.2.2.2 i hi
    · rw [hST]
      refine Units.moment_units hd ?_
      have : G ∘ tape = fun f => X.d * (G₁ ∘ tape) f := by
        funext f
        exact congrFun hG _
      rw [this] at hg'
      exact hg'
    · intro t ht i j hi hj
      rw [hST, ← mul_div_assoc]
      refine Units.changes_units hd ?_
      intro N' B' hcl' D' F' hout
      have h5 := hch (X.α * t) (hcl t ht) i j hi (hcj t j hj) N' B' hcl'
      rw [show Y.physical (X.α * t) = t from physical_back X t] at h5
      refine h5 ?_
      filter_upwards [hout] with p hp
      have : reading Y p = tape p.1 := (tape_eq p.1).symm
      rw [this]
      exact hp
    · intro t l ht hl j hj hj' k hk G₂ Y₂
      have h6 := (hsh (X.α * t) (X.α * l) (X.α * l * A^800) (hcl l ht) (by rw [hl]; ring) rfl j hj
        (hcj t j hj') k hk).2
      rw [show Y.physical (X.α * t) = t from physical_back X t] at h6
      have h7 := StripChoices.shift hc Tp t (u / X.d) k c m' (z / X.d) q j
      refine h7.symm.trans_le ?_
      refine le_of_mul_le_mul_left ?_ hd2
      refine (le_of_eq ?_).trans (h6.trans_eq ?_)
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun p => ?_)
        have e1 : (rampTail c m z q ∘ F ∘ Prod.fst) p = X.d * G₁ (tape p.1) :=
          congrFun hG (tape p.1)
        have e2 : (rampTail c m z q ∘ zeroScore Y T u ∘ slideRecord ((i:Time) * t) t k ∘
            reading Y) p = X.d * G₁ (slideRecord ((i:Time) * t) t k (tape p.1)) := by
          have : reading Y p = tape p.1 := (tape_eq p.1).symm
          simp only [Function.comp_apply, this]
          exact congrFun hG _
        change X.d ^ 2 * (G₁ (tape p.1) - G₁ (slideRecord ((i:Time) * t) t k (tape p.1))) ^ 2 =
          ((rampTail c m z q ∘ F ∘ Prod.fst) p - (rampTail c m z q ∘ zeroScore Y T u ∘
            slideRecord ((i:Time) * t) t k ∘ reading Y) p) ^ 2
        rw [e1, e2]
        ring
      · rw [hST]
        field_simp
        rfl
  have hcu (t : Time) (ht : (t:ℝ) ≤ 2 * Tp) : X.α * (t:ℝ) ≤ 2 * T := by
    have := mul_le_mul_of_nonneg_left ht hp.le
    rwa [mul_left_comm, back_physical X hT0] at this
  have hWT : W' Tp = widthScale h X.speed a u T r := by
    change widthScale h X.speed a u (X.α * X.physical T) r = _
    rw [back_physical X hT0]
  have rg : StripChoices.Ranges X.law Tp v (a / X.d) (u / X.d) C₀ A (periodRatio H) π S' W' := by
    intro l hl i hi hi'
    have hm := hcj l i hi'
    obtain ⟨F₁,h1,h2,h3⟩ := (part Film X a ha T h₂ K ζ hz hz' hK u r hrel (X.α * l)
      ⟨hcl l hl.1,hcu l hl.2⟩).2 _ (sticky_support X u) i hi
      (by rw [hm]; exact ⟨le_rfl,by linarith⟩)
    refine ⟨F₁,h1,h2,fun f hf => ?_⟩
    have h4 := h3 f hf
    have e1 : X.N f = frames f := congrFun hN f
    have e2 : X.B f = flags f := congrFun hB f
    unfold Ranged at h4
    rw [show X.physical (X.α * l) = l from physical_back X l, hi', mul_div_cancel₀ _ hp.ne',
      e1, e2] at h4
    have hgc : Continuous fun w => X.α * X.speed w :=
      continuous_const.mul (continuousOn_univ.mp (hv.continuousOn isOpen_univ))
    have h5 := Units.control_units hd hgc ha0.le h4
    rw [back_speed X] at h5
    rw [hWT]
    exact h5
  have hW : ∀ l : Time, (l:ℝ) ∈ Icc ((Tp:ℝ)/periodRatio H) (2*Tp) →
      0 < W' l ∧ 0 ≤ W' Tp ∧ (periodRatio H)^4*W' Tp < (periodRatio H)^10*(⌈W' l⌉₊:ℝ) := by
    intro l hl
    rw [hWT]
    exact StripChoices.widths hv he hH hK.1 hz hz' ht hrel ⟨hcl l hl.1,hcu l hl.2⟩
  have rs : RampScales Tp (periodRatio H) S' :=
    clock_scales (Z := fun t => heightScale h X.speed a u t r) hT1 sc
  obtain ⟨k1,k2,k3⟩ := StripChoices.steps hc hH hD hπ div rs rg wit hW
  have hE (n : ℕ) : E n = X.d ^ 2 *
      pieceEnergy X.law tape G₁ (StripChoices.length H Tp n) (StripChoices.count H n) := by
    change pieceEnergy X.law tape G _ _ = _
    rw [hG, piece_units]
    rfl
  have hZ : Z ^ 2 = X.d ^ 2 * (S' Tp) ^ 2 := by
    rw [hST]
    field_simp
  refine ⟨hrel,sc.main,hπ,hl',hg',?_,?_,fun n hn => ⟨?_,?_⟩⟩
  · rw [hE, show G ∘ tape = fun f => X.d * (G₁ ∘ tape) f from funext fun f => congrFun hG _,
      variance_const_mul]
    exact mul_le_mul_of_nonneg_left k1 hd2.le
  · rw [hE, hZ]
    refine (mul_le_mul_of_nonneg_left k2 hd2.le).trans_eq ?_
    ring
  · rw [hE, hE, hG, Units.energy_units, ← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (k3 n hn).1 hd2.le
  · rw [hG, Units.energy_units, hZ]
    refine (mul_le_mul_of_nonneg_left (k3 n hn).2 hd2.le).trans_eq ?_
    ring

end TetrominoDeposition.Mix
