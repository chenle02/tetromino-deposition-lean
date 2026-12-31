/-
Le Chen. P:sh-chord, A2-ENV. Least constant for all physical durations, tilts and sites. The
infimum argument specializes Cell.Chord.least_usable to markUsable. Book, Chapter 20. Physical
time and centred tilt.
-/
module

public import TetrominoDeposition.Sh.EnvelopeTarget
public import TetrominoDeposition.Sh.Speed.Target
public import TetrominoDeposition.Sh.Envelope.Tail
public import TetrominoDeposition.Cell.EnvelopeInfimum
public import TetrominoDeposition.Cell.RegularizedEnvelope

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Envelope

open Graphical Cell Cell.Chord

universe u

variable {μ : Measure Mark} [IsProbabilityMeasure μ] {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Marks}
  {H : TailParameters} {m a δ q : ℝ}

/-- The comparison at normalized duration λt costs at most a fixed multiple of
`longScale δ t`. The constant can depend on the law, tilt interval, δ and q. -/
lemma markPower (comp : Speed.Comparison.{u}) (hμ : 0 < chordClock μ)
    (h : Inputs μ P N B) (m : ℝ) (ha : 0 < a) (hd : 0 < δ) (hq : 0 < q) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : Time, 1 ≤ (t:ℝ) → ∀ w : ℝ, |w| < a →
      ∀ (z : ℤ) (x : ℝ), 0 < x → P.real {ω | x < |markError P N B m t w z ω|} ≤
        (D*longScale δ t/x)^q := by
  obtain ⟨C,c,hC,hc,test⟩ := comp μ hμ (|m|+a) (by positivity)
  let A := max 1 (chordClock μ)
  let D := max 4 (max (2*(C+q)/c) (2*C*logFactor δ))
  have hA : 1 ≤ A := le_max_left _ _
  have hd₁ : 4 ≤ D := le_max_left _ _
  have hd₂ : 2*(C+q) ≤ c*D := by
    rw [mul_comm c]
    exact (div_le_iff₀ hc).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hd₃ : 2*C*logFactor δ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hAp := zero_lt_one.trans_le (long_one hd hA)
  refine ⟨D*longScale δ A, mul_pos (by linarith only [hd₁]) hAp, ?_⟩
  intro t ht w hw z x hx
  let s := chordClock μ * (t:ℝ)
  have hs : 0 ≤ s := mul_nonneg hμ.le t.2
  have hst : s ≤ A*(t:ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) t.2
  have hT : 1 ≤ A*(t:ℝ) := one_le_mul_of_one_le_of_one_le hA ht
  have htime : chordTime μ s = t := by
    rw [chordTime, show s / chordClock μ = (t:ℝ) from mul_div_cancel_left₀ _ hμ.ne']
    simp
  have hspeed : s * chordSpeed μ P N B (m+w) = (t:ℝ)*velocity P N B (m+w) := by
    unfold s chordSpeed
    field_simp
  have hX : chordScore μ N B s (m+w) z = scoreFromZero N B .output (m+w) z t := by
    ext ω
    rw [chordScore, htime]
  have htst := test Ω P N B h s hs (m+w)
    ((abs_add_le _ _).trans (by linarith only [hw])) z
  dsimp only at htst
  rw [hX, hspeed] at htst
  obtain ⟨_,hlo,hhi,htail⟩ := htst
  have hR := long_one hd hT
  have hmul : longScale δ (A*(t:ℝ)) = longScale δ A * longScale δ t :=
    Real.mul_rpow (zero_le_one.trans hA) t.2
  rw [mul_assoc, ← hmul]
  refine comparisonPower hC hc hq hs hst hT hR (long_time hd hT) hd₁ hd₂ hlo ?_ htail hx
  have hbound := hhi.trans (mul_le_mul_of_nonneg_left (bias_below hd hs hst hT) hC.le)
  linarith only [hbound, mul_le_mul_of_nonneg_right hd₃ (zero_le_one.trans hR)]

lemma nonempty (comp : Speed.Comparison.{u}) (hμ : 0 < chordClock μ)
    (h : Inputs μ P N B) (m : ℝ) (hH : H.Valid) (ha : 0 < a) (hq : 0 < q) :
    (markUsable P N B m H a q).Nonempty := by
  obtain ⟨C,hC,hb⟩ := markPower comp hμ h m ha hH.hδ hq
  let K := max 1 (C/H.ζ)
  have hl : 1 ≤ K := le_max_left _ _
  have hk : C ≤ K*H.ζ := (div_le_iff₀ hH.hζ).mp (le_max_right _ _)
  refine ⟨K,hl,?_⟩
  intro t ht w hw z x hx
  have hf := envelope_long (change_constant hH hl) ht hw hk (centred (velocity P N B) m) x
  have hu := zero_lt_one.trans_le (long_one hH.hδ ht)
  exact (hb t ht w hw z x hx).trans (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right hf hx.le) hq.le)

omit [IsProbabilityMeasure P] in
lemma least (hq : 0 < q) (hn : (markUsable P N B m H a q).Nonempty) :
    IsLeast (markUsable P N B m H a q) (sInf (markUsable P N B m H a q)) := by
  let S := markUsable P N B m H a q
  have hl : 1 ∈ lowerBounds S := fun _ hk => hk.1
  have hb : BddBelow S := ⟨1,hl⟩
  refine ⟨⟨le_csInf hn hl,?_⟩,fun _ h => csInf_le hb h⟩
  intro t ht w hw z x hx
  let c := P.real {ω | x < |markError P N B m t w z ω|}
  let f := fun k : ℝ => (envelope { H with K := k } (centred (velocity P N B) m) a w t x/x)^q
  have hc : IsClosed {k | c ≤ f k} :=
    isClosed_le continuous_const (tail_continuous _ H a w t x hq)
  have hsub : S ⊆ {k | c ≤ f k} := fun _ hk => hk.2 t ht w hw z x hx
  exact closure_minimal hsub hc (csInf_mem_closure hn hb)

end TetrominoDeposition.Sh.Link.Envelope
