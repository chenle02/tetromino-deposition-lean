/-
Le Chen. Two best paths can meet by half of the time (the input B6a).
Book, Chapter 15, first display of the proof of T:uniform-lower. `UniformMeeting` is about
ancestors; here it is turned into the event `canMeet` of the gain.
-/
module

public import TetrominoDeposition.Mix.SetGainTarget
public import TetrominoDeposition.Mix.LogReduction
public import TetrominoDeposition.Cell.IncrementPricesShared
public import TetrominoDeposition.Cell.DirectionWinners

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix.Lower

open Graphical Cell Competition
open Ages (Diagram)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

lemma score_flat (T : ℝ) (y : ℤ) (ω : S) : X.score 0 T 0 y ω =
    X.d * lineScore (X.N ω) (marks (X.B ω)) y (initialWindow (X.physical T)) .output 0 -
      X.drift * T := by
  rw [score_line, zero_div]
  rfl

lemma half_age {T : ℝ} (hT : 0 ≤ T) : X.physical (T/2) + X.physical (T/2) = X.physical T := by
  apply NNReal.coe_injective
  have h1 : 0 ≤ T/X.α := div_nonneg hT X.pos.le
  have h2 : 0 ≤ T/2/X.α := div_nonneg (by linarith) X.pos.le
  rw [NNReal.coe_add, Diagram.physical, Diagram.physical, Real.coe_toNNReal _ h1,
    Real.coe_toNNReal _ h2]
  ring

/-- Best paths with a common ancestor at half of the time can meet, for every priority. -/
theorem ancestor_meets {T : ℝ} (hT : 0 ≤ T) (m : ℕ) (R : S → Bits) : ∀ᵐ ω ∂X.law,
    ancestor 0 (X.physical (T/2)) (X.physical T) ((X.N ω,X.B ω),R ω) 0 =
      ancestor 0 (X.physical (T/2)) (X.physical T) ((X.N ω,X.B ω),R ω) m → ω ∈ canMeet X T m := by
  filter_upwards [search_event X.clocks.1] with ω hω he
  have hle : X.physical (T/2) ≤ X.physical T := by
    rw [← half_age X hT]; exact le_self_add
  obtain ⟨i,⟨q,hq,eq⟩,⟨r,hr,er⟩⟩ := IncrementPrices.shared_through hω.1 hle he
  have hf (t : Time) (y : ℤ) : flow realStep (X.N ω) (marks (X.B ω)) 0 (initialLine 0) t y =
      lineScore (X.N ω) (marks (X.B ω)) y (initialWindow t) .output 0 := by
    rw [← Direction.ht_zero, Direction.ht_flow hω.1]
    rfl
  have hs : (X.slab (T/2) (T/2)).val = (X.physical (T/2),X.physical T) := by
    rw [← half_age X hT]
    simp [Diagram.slab, moveWindow, initialWindow]
  simp only [hf] at eq er
  refine ⟨i,X.d*q - X.drift*(T/2) + 0*((i:ℝ)-(0:ℤ)),X.d*r - X.drift*(T/2) + 0*((i:ℝ)-(m:ℤ)),
    ⟨q,?_,rfl⟩,⟨r,?_,rfl⟩,?_,?_⟩
  · rw [hs]; exact hq
  · rw [hs]; exact hr
  · rw [score_flat, score_flat, ← eq]; ring
  · rw [score_flat, score_flat, ← er]; ring

/-- **The meeting input.** At distances up to a fixed multiple of s/(1+A)², best paths from the two
sites can meet by half of the time with probability at least 3/4. -/
theorem meet_half : ∃ c : ℝ, 0 < c ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s : ℝ), 2 ≤ s →
      ∀ m : ℕ, 1 ≤ m → (m:ℝ)*(1+X.fluct s 0)^2 ≤ c*s →
        X.law.real {ω | ω ∉ canMeet X s m} ≤ 1/4 := by
  obtain ⟨C,hC,hf⟩ := uniformMeeting.{v}
  let K := 8*(C+1)
  have hK : 8 ≤ K := by unfold K; linarith
  refine ⟨1/(16*(C+1)*(1+2*K)^2),by positivity,?_⟩
  intro S _ X s hs m hm hm'
  let L := X.fluct s 0
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  have hi : Integrable (fun ω => X.score 0 s 0 0 ω - X.mean s 0) X.law := by
    refine Integrable.sub (((score_int X.clocks (X.physical s) 0 (0/X.d)).const_mul X.d).sub
      (integrable_const (X.drift*s)) |>.congr ?_) (integrable_const _)
    exact Eventually.of_forall fun ω => (score_line X s 0 0 ω).symm
  have ht : X.law.real {ω | K*(1+L) < |X.score 0 s 0 0 ω - X.mean s 0|} ≤ 1/K :=
    absolute_tail hi (by positivity) (by
      change L ≤ _
      field_simp
      linarith)
  have hb : X.law.real {ω | X.score 0 s 0 0 ω ∉
      Icc (X.mean s 0 - K*(1+L)) (X.mean s 0 - K*(1+L) + 2*K*(1+L))} ≤ 1/K := by
    refine (measureReal_mono fun ω hω => ?_).trans ht
    change K*(1+L) < _
    by_contra! hh
    obtain ⟨h₁,h₂⟩ := abs_le.mp hh
    exact hω ⟨by linarith,by linarith⟩
  have hp := hf S X 0 (fun _ _ => false) (Or.inl rfl) (fixed_order X.clocks) 0 s (s/2)
    (by linarith) (by linarith) m hm _ _ (1/K) (by positivity) hb
  dsimp only at hp
  rw [show s - s/2 = s/2 by ring, zero_div] at hp
  have hs' : 0 < s/2 := by linarith
  have hw : (m:ℝ)*(1+2*K*(1+L))^2/(s/2) ≤ 1/(8*(C+1)) := by
    have h₁ : (1+2*K*(1+L))^2 ≤ ((1+2*K)*(1+L))^2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) m)
    have h₃ := mul_le_mul_of_nonneg_left hm' (sq_nonneg (1+2*K))
    rw [div_le_iff₀ hs']
    refine h₂.trans ?_
    have e : (1+2*K)^2*(1/(16*(C+1)*(1+2*K)^2)*s) = 1/(8*(C+1))*(s/2) := by field_simp; ring
    rw [e] at h₃
    calc (m:ℝ)*((1+2*K)*(1+L))^2 = (1+2*K)^2*((m:ℝ)*(1+L)^2) := by ring
      _ ≤ _ := h₃
  have hq : C*(1/K + (m:ℝ)*(1+2*K*(1+L))^2/(s/2)) ≤ 1/4 := by
    have : C*(1/K + (m:ℝ)*(1+2*K*(1+L))^2/(s/2)) ≤ C*(1/K + 1/(8*(C+1))) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hw _) hC.le
    refine this.trans ?_
    unfold K
    rw [← two_mul,mul_one_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine (real_event_le ?_).trans (hp.trans hq)
  filter_upwards [ancestor_meets X (by linarith : 0 ≤ s) m (fun _ _ => false)] with ω h
  exact fun hbad he => hbad (h he)

end TetrominoDeposition.Mix.Lower
