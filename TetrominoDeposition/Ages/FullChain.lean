/-
Le Chen. Joining full pieces at an arbitrary reference speed. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FullChainPiece
public import TetrominoDeposition.Ages.ChainCurvature

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {a c C r u w l ξ B V z D : ℝ} {F : Finset ℤ}

/-- Separate the last full piece and keep half its penalty to pay for the box change. -/
lemma full_split (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hl : 0 < l) (hB : 0 < B) (hw : |w-u| ≤ l/4)
    (hF : ∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ B/l)
    (h : ω ∈ X.chainHigh (a+r) w (V+(w-u)*ξ) B z F) :
    ∃ (n : ℕ) (j : ℤ), ω ∈ X.chainHigh a w (V+(w-u)*ξ) B
      (z-(n:ℝ)-2+|(j:ℝ)|/4) (shiftBox F (B/l) (ξ*r) j) ∩ X.fullPiece a u r l ξ B V F n := by
  obtain ⟨y,hy,hz⟩ := h
  obtain ⟨x,q,hq,he⟩ := score_cut (a := 0) hn hd le_rfl ha hr w y
  rw [zero_add] at hq
  rw [← he] at hz
  obtain ⟨j,hx⟩ := shiftBox_cover F (div_pos hB hl) (ξ*r) x
  obtain ⟨n,hn',hb⟩ := chain_reward_bin hB
    (q + (u-w)*((x:ℝ)-y) - r*V + l/2*|(x:ℝ)-y-ξ*r|)
  refine ⟨n,j,⟨x,hx,chain_split_cost hl hB hw hF hy hx hb hz⟩,?_⟩
  exact hn'.imp_right fun hlt => ⟨y,hy,x,_,hq.tilt u,hlt⟩

lemma full_chain (h : LineInput.{v}) (hk : X.KernelInput) (ht : X.FullTail u r l ξ B V)
    (hr : 0 ≤ r) (hl : 0 < l) (hB : 0 < B) (hw : |w-u| ≤ l/4) (k : ℕ) :
    ∀ (z : ℝ) (F : Finset ℤ), (∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ B/l) →
    X.law.real (X.chainHigh (k*r) w (V+(w-u)*ξ) B z F) ≤ chainCost^k * Real.exp (-z/2) := by
  induction k with
  | zero =>
    intro z F _
    rw [Nat.cast_zero,zero_mul,pow_zero,one_mul]
    exact chain_zero hk hB z _ _ F
  | succ k ih =>
    intro z F hF
    let a := (k:ℝ)*r
    let S := fun (n : ℕ) (j : ℤ) =>
      X.chainHigh a w (V+(w-u)*ξ) B (z-n-2+|(j:ℝ)|/4) (shiftBox F (B/l) (ξ*r) j) ∩
        X.fullPiece a u r l ξ B V F n
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hr
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    refine chain_series (S := S) (pow_nonneg chainCost_pos.le k) ?_ ?_
    · filter_upwards [hk.1] with ω hω
      exact full_split hω.1 hω.2 ha hr hl hB hw hF
    intro n j
    unfold S
    rw [full_indep h hk ha hr]
    exact mul_le_mul (ih _ _ (shiftBox_diameter _ _ _ _))
      (fullPiece_bound ht ha hF n) measureReal_nonneg
      (mul_nonneg (pow_nonneg chainCost_pos.le _) (Real.exp_pos _).le)

/-- The same fixed duration is repeated to take the speed limit. -/
lemma full_speed (h : LineInput.{v}) (hk : X.KernelInput)
    (hb : X.ScoreBounds a c C) (hC : 0 < C) (ht : X.FullTail u r l ξ B V)
    (hr : 0 < r) (hl : 0 < l) (hB : 0 < B) (hu : |u| ≤ a+1) (hD : Decay D) :
    r * (X.speed u - V) ≤ D*B := by
  have hw : |u-u| ≤ l/4 := by rw [sub_self,abs_zero]; positivity
  have hf : ∀ i ∈ ({0} : Finset ℤ), ∀ j ∈ ({0} : Finset ℤ), (i:ℝ)-j ≤ B/l := by
    simpa using (div_pos hB hl).le
  refine chain_speed hb hu hC hr fun k h₁ => ?_
  have ht' := (full_chain h hk ht hr.le hl hB hw k (k*D) {0} hf).trans (hD k h₁)
  rw [sub_self,zero_mul,add_zero] at ht'
  rw [← mul_assoc]
  refine (measureReal_mono ?_).trans ht'
  exact fun _ hω => ⟨0,Finset.mem_singleton_self _,hω⟩

end TetrominoDeposition.Ages.Diagram
