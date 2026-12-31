/-
Le Chen. The deterministic part at one end: on a good event the gain at
(s, y) is at most 5zA in absolute value, and every winning start is within 64zA² of y. Book,
Chapter 19, proof of L:mix-local. The event bounds the profile at once at all distances, so
the sum over annuli is done once, in `Restrict.rough_tail`.
-/
module

public import TetrominoDeposition.Mix.Restrict.Stay
public import TetrominoDeposition.Mix.Displace.Tails
public import TetrominoDeposition.Endgame.LocalProfile
public import TetrominoDeposition.Ages.StationaryEvolve
public import TetrominoDeposition.Mix.RestrictTarget
public import TetrominoDeposition.Speed.GradientSubadd

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Restrict

open Graphical Cell Bridge
open Ages (Diagram)
open Endgame (Cut Within distance linearProfile)

universe v

variable {S : Type v} [MeasurableSpace S] {X : Diagram S} {ω : S} {P : Profile ℝ}
  {s p : Time} {A K z : ℝ} {x y : ℤ}

/-- The window from a to a + p that ends at y is calm: no path earns more than p g + zK less
the penalty |x - y| / (2K). -/
def Calm (X : Diagram S) (K z a p : ℝ) (y : ℤ) (ω : S) : Prop :=
  Displace.top X (1/K) a p y ω ≤ p * X.speed 0 + z * K

/-- The good event at the end (s, y). -/
def Safe (X : Diagram S) (A K z s : ℝ) (y : ℤ) (ω : S) (P : Profile ℝ) : Prop :=
  linearProfile 2 A z y P ∧ Calm X K z 0 s y ω ∧
    s * X.speed 0 - z * K ≤ X.score 0 s 0 y ω

lemma calm_path (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (hA : 0 < A) (hAK : A ≤ K)
    (hKA : K ≤ 2*A) (hz : 0 ≤ z) {a p q : ℝ} (hc : Calm X K z a p y ω)
    (h : X.HasScore a p 0 x y ω q) :
    q + distance x y / (4*A) ≤ p * X.speed 0 + 2*(z*A) := by
  have hK : 0 < K := hA.trans_le hAK
  have h₁ := (Displace.le_top hn hd (l := 1/K) h).trans hc
  have h₂ : distance x y / (4*A) ≤ 1/K/2 * |(x:ℝ) - y| := by
    rw [distance, div_div, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
  have h₃ := mul_le_mul_of_nonneg_left hKA hz
  linarith

lemma profile_path (hA : 0 < A) (h : linearProfile 2 A z y P) (x : ℤ) :
    |P x - P y| ≤ z*A/8 + distance x y/(8*A) := by
  have h₁ := h x
  have e : z*A/8 + distance x y/(8*A) = (z*A^2 + distance x y)/(4*2*A) := by
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity)]
  linarith

/-- The gain from above, with the penalty that is left. -/
lemma gain_up (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (hA : 0 < A) (hAK : A ≤ K)
    (hKA : K ≤ 2*A) (hz : 0 ≤ z) {s : ℝ} (h : Safe X A K z s y ω P) {q : ℝ}
    (hq : X.HasScore 0 s 0 x y ω q) :
    P x + q - P y - s * X.speed 0 + distance x y/(8*A) ≤ 3*(z*A) := by
  have h₁ := calm_path hn hd hA hAK hKA hz h.2.1 hq
  have h₂ := (le_abs_self _).trans (profile_path hA h.1 x)
  have e : distance x y/(4*A) = distance x y/(8*A) + distance x y/(8*A) := by field_simp; ring
  have := mul_nonneg hz hA.le
  linarith

lemma gain_low (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (hA : 0 < A) (hAK : A ≤ K)
    (hKA : K ≤ 2*A) (hz : 0 ≤ z) {s : ℝ} (h : Safe X A K z s y ω P) :
    -(5*(z*A)) ≤ X.current s y (P,ω) := by
  obtain ⟨x,hx⟩ := Diagram.score_winner hn hd 0 s 0 y
  have h₁ := calm_path hn hd hA hAK hKA hz h.2.1 hx
  have h₂ := (neg_abs_le _).trans' (neg_le_neg (profile_path hA h.1 x))
  have h₃ := (Diagram.evolve_output Speed.lineInput.{v} hn hd s P y).1 x _ hx
  have h₄ := h.2.2
  have h₅ := mul_le_mul_of_nonneg_left hKA hz
  have e : distance x y/(4*A) = 2*(distance x y/(8*A)) := by field_simp; ring
  have := mul_nonneg hz hA.le
  change _ ≤ X.evolve s P ω y - P y - s * X.speed 0
  linarith

lemma gain_high (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (hA : 0 < A) (hAK : A ≤ K)
    (hKA : K ≤ 2*A) (hz : 0 ≤ z) {s : ℝ} (h : Safe X A K z s y ω P) :
    X.current s y (P,ω) ≤ 3*(z*A) := by
  obtain ⟨x,q,hx,he⟩ := (Diagram.evolve_output Speed.lineInput.{v} hn hd s P y).2
  have h₁ := gain_up hn hd hA hAK hKA hz h hx
  have : 0 ≤ distance x y/(8*A) := div_nonneg (abs_nonneg _) (by positivity)
  change X.evolve s P ω y - P y - s * X.speed 0 ≤ _
  linarith

lemma gain_abs (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (hA : 0 < A) (hAK : A ≤ K)
    (hKA : K ≤ 2*A) (hz : 0 ≤ z) {s : ℝ} (h : Safe X A K z s y ω P) :
    |X.current s y (P,ω)| ≤ 5*(z*A) := by
  have := mul_nonneg hz hA.le
  exact abs_le.2 ⟨gain_low hn hd hA hAK hKA hz h,
    (gain_high hn hd hA hAK hKA hz h).trans (by linarith)⟩

/-- The height of the diagram in sticky units. -/
lemma height_evolve (s : ℝ) (y : ℤ) :
    X.d * Endgame.height (X.N ω) (X.B ω) (X.physical s) y (fun i => P i / X.d) =
      X.evolve s P ω y + X.drift * s := by
  change _ = X.d * _ - X.drift * s + X.drift * s
  rw [sub_add_cancel]
  rfl

/-- The offer of a route in sticky units. -/
lemma offer_sticky (p : Endgame.Trail) :
    X.d * Endgame.offer (fun i => P i / X.d) p = P p.2.1 + X.d * p.2.2 := by
  rw [Endgame.offer, mul_add, mul_div_cancel₀ _ X.d_pos.ne']

/-- All winning starts are near y. -/
theorem start_near (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (hA : 0 < A) (hAK : A ≤ K)
    (hKA : K ≤ 2*A) (hz : 0 ≤ z) (h : Safe X A K z s y ω P) {r : ℝ} (hr : 64*(z*A^2) ≤ r) :
    (P,ω) ∉ strays X .start s y r := by
  rintro ⟨p,hp,he,ho⟩
  apply ho
  change distance p.2.1 y ≤ r
  have hk : p.2.2 ∈ weightsAt (X.N ω) (marks (X.B ω)) (clock X 0) (clock X (0+s)) p.2.1 y := by
    rw [zero_add, clock_zero]
    exact ⟨p.1, by simpa only [routes, clock_eq, mem_ofPred_eq] using hp⟩
  obtain ⟨q,hq,hle⟩ := route_score X hn hk
  have h₁ := gain_up hn hd hA hAK hKA hz h (by simpa using hq)
  have h₂ := gain_low hn hd hA hAK hKA hz h
  have h₃ := congrArg (X.d * ·) he
  simp only [offer_sticky, height_evolve] at h₃
  change _ ≤ X.evolve s P ω y - P y - s * X.speed 0 at h₂
  have h₄ : distance p.2.1 y/(8*A) ≤ 8*(z*A) := by linarith
  rw [div_le_iff₀ (by positivity)] at h₄
  nlinarith

end TetrominoDeposition.Mix.Restrict
