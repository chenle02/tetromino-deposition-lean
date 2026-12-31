/- Le Chen. R4. Nested tests. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.MeshRoom
public import TetrominoDeposition.Sh.Refill.Schedule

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

variable {R T : ℤ → Time → Prop} {f l : Ω → ℝ≥0∞}

omit [MeasurableSpace Ω] in
lemma constant (N : Ω → Counts) (R : ℤ → Time → Prop) (c : ℝ≥0∞) :
    Off N R (fun _ => c) :=
  ⟨fun _ => c,measurable_const,rfl,fun _ _ _ _ _ => rfl⟩

omit [MeasurableSpace Ω] in
lemma smaller (h : Off N R f) (hs : ∀ i u, T i u → R i u) : Off N T f := by
  obtain ⟨F,hF,hf,he⟩ := h
  exact ⟨F,hF,hf,fun m n hm hn a => he m n hm hn fun i u hu => a i u (mt (hs i u) hu)⟩

omit [MeasurableSpace Ω] in
lemma product (h : Off N R f) (h' : Off N R l) : Off N R (f*l) := by
  obtain ⟨F,hF,rfl,he⟩ := h
  obtain ⟨G,hG,rfl,hg⟩ := h'
  refine ⟨F*G,hF.mul hG,rfl,fun m n hm hn a => ?_⟩
  exact congrArg₂ (·*·) (he m n hm hn a) (hg m n hm hn a)

def Q (s : Schedule) (S : Scales) (d : Data) (j : ℕ) (z : Cut) : Box :=
  AnchorTestCount.box d S s.D (radius j) z

def sub (A B : Box) := ∀ i u, region B i u → region A i u

lemma inside (hs : S.Physical g) (ht : S.t₀ ≤ radius j) (s : Schedule) :
    ∀ i u, rect d S (radius j) z i u → region (Q s S d j z) i u := by
  intro i u hu
  obtain ⟨⟨ha,hb⟩,hc⟩ := hu
  have hr := Variables.radius_pos j
  have h := hs.upperWidth ht (show radius j ≤ 6*radius j by linarith)
  rw [mul_div_cancel_right₀ _ hr.ne'] at h
  change |(d.T:ℝ) - u - z.1| ≤ 6*radius j ∧ |(i:ℝ)-z.2| ≤ s.D*S.W (radius j)+0
  exact ⟨abs_le.mpr (by constructor <;> linarith),
    by linarith [mul_le_mul_of_nonneg_right s.margin (hs.W_pos hr).le,hs.W_pos hr]⟩

omit [IsProbabilityMeasure P] in
lemma hit_meas (hN : Clocks P N) {E : Set Counts} (hE : MeasurableSet E) :
    Measurable (hit N E) :=
  (measurable_const.indicator hE).comp hN.1

omit [MeasurableSpace Ω] in
lemma hit_sq (N : Ω → Counts) (E : Set Counts) (ω : Ω) :
    hit N E ω ^ 2 = hit N E ω := by
  by_cases h : N ω ∈ E <;> simp [hit,h]

omit [MeasurableSpace Ω] in
lemma hit_inter (N : Ω → Counts) (E F : Set Counts) (ω : Ω) :
    hit N (F ∩ E) ω = hit N F ω * hit N E ω := by
  by_cases h : N ω ∈ E <;> by_cases h' : N ω ∈ F <;> simp [hit,h,h']

end Watch

end TetrominoDeposition.Sh.Refill
