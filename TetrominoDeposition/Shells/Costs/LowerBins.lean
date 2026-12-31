/-
Le Chen. The lower half of the comparison for two prescribed bins. Book, Chapter 16
(L:tt-bins, lower bound).
-/
module

public import TetrominoDeposition.Shells.Costs.GivenMean

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Shells.Costs

open Graphical (Counts Time)
open Variables (Scales kappa)
open Tilted (gainAt TiltBound)

universe u

/-- A finite set of tilts is enough for all slopes in the range. Rounding a tilt
toward zero only lowers its gain. -/
lemma tilt_grid {S : Scales} {v : ℝ → ℝ} (h : Dual.Standing S v) {Q ξ : ℝ} (hQ : 0 ≤ Q)
    (hξ : 0 < ξ) :
    ∃ (F : Finset ℝ) (P₀ r₀ : ℝ), 1 ≤ P₀ ∧ S.t₀ ≤ r₀ ∧ (∀ p ∈ F, |p| ≤ P₀) ∧
      ∀ r x : ℝ, r₀ ≤ r → |x| ≤ Q → ∀ p : ℝ, ∃ p' ∈ F,
        p*x-gainAt S v r p ≤ p'*x-gainAt S v r p'+ξ := by
  obtain ⟨P₀,r₀,hP,hr₀,hg⟩ := gain_growth h (Q := Q+1) (by linarith)
  let δ := ξ/(Q+1)
  have hδ : 0 < δ := by positivity
  have hδQ : δ*Q ≤ ξ := by
    have : δ*(Q+1) = ξ := by simp only [δ]; field_simp
    nlinarith
  let n := ⌊P₀/δ⌋₊
  let F := (Finset.range (n+1)).image (fun k : ℕ => (k:ℝ)*δ) ∪
    (Finset.range (n+1)).image (fun k : ℕ => -((k:ℝ)*δ))
  have hn : ∀ k ∈ Finset.range (n+1), (k:ℝ)*δ ≤ P₀ := by
    intro k hk
    have h₁ : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (le_div_iff₀ hδ).mp
      ((Nat.cast_le.mpr h₁).trans (Nat.floor_le (by positivity)))
  have hF : ∀ p ∈ F, |p| ≤ P₀ := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp <;>
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hp
    · rw [abs_of_nonneg (by positivity)]; exact hn k hk
    · rw [abs_neg,abs_of_nonneg (by positivity)]; exact hn k hk
  have h0F : (0:ℝ) ∈ F :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0,by simp,by simp⟩)
  refine ⟨F,P₀,r₀,hP,hr₀,hF,?_⟩
  intro r x hr hx p
  have hr' : 0 < r := h.t₀_pos.trans_le (hr₀.trans hr)
  have hB := h.B_pos hr'
  have mono : ∀ a b : ℝ, |a| ≤ |b| → gainAt S v r a ≤ gainAt S v r b := by
    intro a b hab
    unfold gainAt
    have : kappa v (a/S.B r) ≤ kappa v (b/S.B r) := by
      apply h.kappa_abs_le
      rw [abs_div,abs_div]
      gcongr
    gcongr
  have hpx : p*x ≤ |p| * Q := (le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg p))
  rcases le_or_gt |p| P₀ with hp | hp
  · let k := ⌊|p|/δ⌋₊
    have hk₁ : (k:ℝ)*δ ≤ |p| := (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))
    have hk₂ : |p| < (k+1)*δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
    have hk : k ∈ Finset.range (n+1) := by
      refine Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.floor_le_floor ?_))
      gcongr
    have hk₀ : 0 ≤ (k:ℝ)*δ := by positivity
    have close : ∀ p', |p-p'| ≤ δ → |p'| ≤ |p| →
        p*x-gainAt S v r p ≤ p'*x-gainAt S v r p'+ξ := by
      intro p' h₁ h₂
      have h₃ : (p-p')*x ≤ δ*Q := (le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul h₁ hx (abs_nonneg x) hδ.le)
      have := mono p' p h₂
      nlinarith
    rcases le_total 0 p with hs | hs
    · rw [abs_of_nonneg hs] at hk₁ hk₂
      refine ⟨k*δ,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,hk,rfl⟩),close _ ?_ ?_⟩
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rwa [abs_of_nonneg hk₀,abs_of_nonneg hs]
    · rw [abs_of_nonpos hs] at hk₁ hk₂
      refine ⟨-(k*δ),Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,hk,rfl⟩),close _ ?_ ?_⟩
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rwa [abs_neg,abs_of_nonneg hk₀,abs_of_nonpos hs]
  · refine ⟨0,h0F,?_⟩
    have hP₀ : 0 < P₀ := by linarith
    have hp₀ : 0 < |p| := hP₀.trans hp
    have h₁ := h.kappa_mul_le (s := P₀/|p|) (by positivity)
      ((div_le_one hp₀).mpr hp.le) (|p|/S.B r)
    rw [show P₀/|p| * (|p|/S.B r) = P₀/S.B r by field_simp] at h₁
    have h₂ : P₀*gainAt S v r |p| ≥ |p| * gainAt S v r P₀ := by
      unfold gainAt
      have h₃ : |p| * kappa v (P₀/S.B r) ≤ P₀*kappa v (|p|/S.B r) := by
        calc |p| * kappa v (P₀/S.B r) ≤ |p| * (P₀/|p| * kappa v (|p|/S.B r)) := by gcongr
          _ = _ := by field_simp
      rw [ge_iff_le,← mul_div_assoc,← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hB.le
      nlinarith [mul_le_mul_of_nonneg_left h₃ hr'.le]
    have h₄ : (Q+1)*|p| ≤ gainAt S v r |p| := by
      have := mul_le_mul_of_nonneg_left (hg r hr).1 hp₀.le
      have h₅ : P₀*((Q+1)*|p|) ≤ P₀*gainAt S v r |p| := by nlinarith
      exact le_of_mul_le_mul_left h₅ hP₀
    have h₆ : gainAt S v r |p| ≤ gainAt S v r p := mono _ _ (by rw [abs_abs])
    have h₇ : gainAt S v r 0 = 0 := by simp [gainAt,kappa]
    rw [h₇]
    nlinarith

/-- L:tt-bins, lower bound. Every path from a window of the axis, over K units
of time r and with slope in the range, costs at least its value less ξ K b(r). The
threshold on r does not depend on K. -/
theorem lower_bins {α : unitInterval} {S : Scales} {v : ℝ → ℝ} (h : Dual.Standing S v)
    (hT : TiltBound.{u} α S v) {D Q ξ : ℝ} (hD : 0 < D) (hQ : 0 ≤ Q) (hξ : 0 < ξ) :
    ∃ C c K₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ K₀ ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let f := Prod.map (Cell.stored N M) (Cell.stored N M)
        ∀ K r e z : ℝ, K₀ ≤ K → r₀ ≤ r →
          (P.prod P).real {w | ¬ ∀ (a b : Layer) (o : History),
            IsLayer none a → IsLayer none b → time a = e → time b = e+K*r →
            o.Across (f w) none a b → |(o.start:ℝ)-z| ≤ D*K*S.B r^2 →
            |(o.displacement:ℝ)| ≤ Q*(K*S.B r^2) →
            K*r*Dual.phi v (o.displacement/(K*r))-ξ*K*S.B r ≤ o.cost (v 0)} ≤
              C*Real.exp (-(c*K)) := by
  obtain ⟨F,P₀,r₁,hP,hr₁,hF,hgrid⟩ := tilt_grid h hQ (half_pos hξ)
  obtain ⟨C,c,K₁,r₂,hC,hc,hb⟩ := hT D P₀ (ξ/2) hD (by linarith) (half_pos hξ)
  refine ⟨(F.card+1)*C,c,max K₁ 1,max r₁ r₂,by positivity,hc,le_max_right _ _,
    hr₁.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N M hk f K r e z hK hr
  have hr' : 0 < r := h.t₀_pos.trans_le (hr₁.trans ((le_max_left _ _).trans hr))
  have hK' : 0 < K := zero_lt_one.trans_le ((le_max_right _ _).trans hK)
  have hB := h.B_pos hr'
  let E : ℝ → Set (Ω × Ω) := fun p => {w | ¬ ∀ (a b : Layer) (q : History),
    IsLayer none a → IsLayer none b → time a = e → time b = e+K*r →
    q.Across (f w) none a b → |(q.start:ℝ)-z| ≤ D*K*S.B r^2 →
    p*q.displacement/S.B r-q.cost (v 0) ≤ K*r*kappa v (p/S.B r)+ξ/2*K*S.B r}
  have hE : ∀ p ∈ F, (P.prod P).real (E p) ≤ C*Real.exp (-(c*K)) := fun p hp =>
    hb Ω P N M hk K r e z p ((le_max_left _ _).trans hK) ((le_max_right _ _).trans hr) (hF p hp)
  calc _ ≤ (P.prod P).real (⋃ p ∈ F, E p) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro w hw
        by_contra hn
        refine hw fun a b o ha hb' ta tb ho hs hd => ?_
        have good : ∀ p ∈ F, p*o.displacement/S.B r-o.cost (v 0) ≤
            K*r*kappa v (p/S.B r)+ξ/2*K*S.B r := by
          intro p hp
          by_contra hq
          exact hn (mem_biUnion hp fun hall => hq (hall a b o ha hb' ta tb ho hs))
        have hKr : 0 < K*r := by positivity
        let x : ℝ := o.displacement/(K*S.B r^2)
        have hx : |x| ≤ Q := by
          rw [abs_div,abs_of_pos (by positivity : 0 < K*S.B r^2),div_le_iff₀ (by positivity)]
          exact hd
        have hsup : Dual.phi v (o.displacement/(K*r)) ≤
            (o.cost (v 0)+ξ*K*S.B r)/(K*r) := by
          refine csSup_le ⟨_,mem_range_self 0⟩ ?_
          rintro _ ⟨s,rfl⟩
          obtain ⟨p,hp,hle⟩ := hgrid r x ((le_max_left _ _).trans hr) hx (s*S.B r)
          have hg := good p hp
          have e₁ : ∀ p : ℝ, K*S.B r*(p*x-gainAt S v r p) =
              p*o.displacement/S.B r-K*r*kappa v (p/S.B r) := by
            intro p
            simp only [x,gainAt]
            field_simp
          have hle' := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ K*S.B r)
          rw [mul_add,e₁,e₁,mul_div_cancel_right₀ _ hB.ne'] at hle'
          rw [le_div_iff₀ hKr]
          have e₂ : (s*(o.displacement/(K*r))-kappa v s)*(K*r) =
              s*S.B r*o.displacement/S.B r-K*r*kappa v s := by field_simp
          change (s*(o.displacement/(K*r))-kappa v s)*(K*r) ≤ _
          rw [e₂]
          linarith
        rw [le_div_iff₀ hKr] at hsup
        linarith
    _ ≤ ∑ p ∈ F, (P.prod P).real (E p) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ F, C*Real.exp (-(c*K)) := Finset.sum_le_sum hE
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have : 0 < C*Real.exp (-(c*K)) := by positivity
      nlinarith

end TetrominoDeposition.Shells.Costs
