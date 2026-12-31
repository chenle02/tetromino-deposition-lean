/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightTiltedProofUpper.lean for
square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Links
public import TetrominoDeposition.Shells.Tilted.Upper

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

open Shells.Dual

universe u

variable {S : Scales} {v : ℝ → ℝ}

lemma upper (hS : Standing S v) {C₁ c₁ ν r₁ : ℝ} (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hν : 0 < ν) :
    ∃ q₀ C c T : ℝ, 0 < q₀ ∧ 0 < C ∧ 0 < c ∧ S.t₀ ≤ T ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {f : Ω → AxisZ}, LongJoinWith 3 C₁ c₁ ν r₁ P f S.B (v 0) →
      ∀ t e z L Y : ℝ, 1 ≤ L → 1 ≤ Y → T*Y ≤ t →
        P.real {ω | ¬ ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
          time a = e → time b = e+t → |(x:ℝ)-z| ≤ L*S.W t → |(y:ℝ)-x| ≤ q₀*t →
            Plane.Reach (f ω) (v 0) a b x y
              (C*(t*phi v (|(y:ℝ)-x|/t)) + C*S.B t*Y)} ≤
          C*L*Real.exp (-(c*Y^ν)) := by
  obtain ⟨q₀,C',T,hq₀,hC',hT,hT₁,hj⟩ := upper_choice hS r₁
  obtain ⟨A,hA,htail⟩ := scale_tail hc₁ hν
  have hP := hS.physical
  have hT₀ : 0 < T := hP.t₀_pos.trans_le hT
  let C := max (max (C₁*C') C₁) (28*C₁*A)
  have hC : 0 < C := lt_max_of_lt_left (lt_max_of_lt_right hC₁)
  have hCa : C₁*C' ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCb : C₁ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨q₀,C,c₁/2,T,hq₀,hC,half_pos hc₁,hT,?_⟩
  intro Ω _ P _ f hjoin t e z L Y hL hY ht
  have hY₀ : 0 < Y := by linarith
  have ht₀ : 0 < t := (mul_pos hT₀ hY₀).trans_le ht
  have hs : T ≤ t/Y := (le_div_iff₀ hY₀).mpr ht
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (t/Y/T) (by norm_num : (1:ℝ) < 2)
  let l : ℕ → ℝ := fun j => t/Y/2^j
  let m : ℕ → ℝ := fun j => Y*2^j
  have hml : ∀ j, m j*l j = t := fun j => by simp only [m,l]; field_simp
  have hm : ∀ j, 1 ≤ m j := fun j =>
    one_le_mul_of_one_le_of_one_le hY (one_le_pow₀ (by norm_num))
  let I : ℕ → Finset (ℤ × ℤ) := fun j =>
    nearBins z (L*S.W t) (S.W (l j)) ×ˢ Finset.Icc (-⌊3*m j⌋) ⌊3*m j⌋
  let F : ℕ → ℤ × ℤ → Set Ω := fun j i => {ω | ¬ ∀ (a b : Layer) (x y : ℤ),
    IsLayer none a → IsLayer none b → time a = e → time b = e+m j*l j →
    |(x:ℝ)-i.1*S.W (l j)| ≤ S.B (l j)^2 → |(y:ℝ)-(i.1+i.2)*S.W (l j)| ≤ S.B (l j)^2 →
    Plane.Reach (f ω) (v 0) a b x y (C₁*m j*S.B (l j))}
  let E : ℕ → Set Ω := fun j => {ω | T ≤ l j ∧ ω ∈ ⋃ i ∈ I j, F j i}
  have hE : ∀ j, P.real (E j) ≤ 28*C₁*L*((Y*2^j)^2*Real.exp (-(c₁*(Y*2^j)^ν))) := by
    intro j
    by_cases hr : T ≤ l j
    · have hl₀ : 0 < l j := hT₀.trans_le hr
      have hW := hP.W_pos hl₀
      have hm₀ : 0 < m j := zero_lt_one.trans_le (hm j)
      have hlt : l j ≤ t := by
        rw [← hml j]
        exact le_mul_of_one_le_left hl₀.le (hm j)
      have h₁ : S.W t ≤ m j*S.W (l j) := by
        have := hP.upperWidth (hT.trans hr) hlt
        rwa [show t/l j = m j by rw [div_eq_iff hl₀.ne',hml j]] at this
      have hF : ∀ i ∈ I j, P.real (F j i) ≤ C₁*Real.exp (-(c₁*(m j)^ν)) := by
        intro i hi
        refine hjoin e (l j) (m j) _ _ (hT₁.trans hr) (hm j) ?_
        have hk := Finset.mem_Icc.mp (Finset.mem_product.mp hi).2
        have hf := Int.floor_le (3*m j)
        have hk₁ : (i.2:ℝ) ≤ 3*m j := (Int.cast_le.mpr hk.2).trans hf
        have hk₂ : -(3*m j) ≤ (i.2:ℝ) := by
          have : ((-⌊3*m j⌋:ℤ):ℝ) ≤ i.2 := Int.cast_le.mpr hk.1
          push_cast at this
          linarith
        have e₁ : (i.1:ℝ)*S.W (l j)-(i.1+i.2)*S.W (l j) = -(i.2*S.W (l j)) := by ring
        rw [e₁,abs_neg,abs_mul,abs_of_pos hW]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hk₂,hk₁⟩) hW.le
      have hcard : ((I j).card:ℝ) ≤ 28*L*(m j)^2 := by
        rw [Finset.card_product,Nat.cast_mul]
        have h₂ : L*S.W t/S.W (l j) ≤ L*m j := by
          rw [div_le_iff₀ hW,mul_assoc]
          exact mul_le_mul_of_nonneg_left h₁ (by linarith)
        have h₃ : 1 ≤ L*m j := one_le_mul_of_one_le_of_one_le hL (hm j)
        have h₄ : ((nearBins z (L*S.W t) (S.W (l j))).card:ℝ) ≤ 4*(L*m j) :=
          (near_card hW (mul_nonneg (by linarith) (hP.W_pos ht₀).le)).trans (by linarith)
        have h₅ : ((Finset.Icc (-⌊3*m j⌋) ⌊3*m j⌋).card:ℝ) ≤ 7*m j := by
          have hf₀ : 0 ≤ ⌊3*m j⌋ := Int.floor_nonneg.mpr (by linarith)
          have e₁ : ((Finset.Icc (-⌊3*m j⌋) ⌊3*m j⌋).card:ℤ) = ⌊3*m j⌋+1-(-⌊3*m j⌋) :=
            Int.card_Icc_of_le _ _ (by omega)
          have e₂ : ((Finset.Icc (-⌊3*m j⌋) ⌊3*m j⌋).card:ℝ) =
              (⌊3*m j⌋:ℝ)+1-(-⌊3*m j⌋) := by exact_mod_cast e₁
          have := Int.floor_le (3*m j)
          have := hm j
          linarith
        calc _ ≤ 4*(L*m j)*(7*m j) := mul_le_mul h₄ h₅ (by positivity) (by positivity)
          _ = _ := by ring
      calc P.real (E j) ≤ P.real (⋃ i ∈ I j, F j i) :=
          measureReal_mono (fun ω h => h.2) (measure_ne_top _ _)
        _ ≤ ∑ i ∈ I j, P.real (F j i) := measureReal_biUnion_finset_le _ _
        _ ≤ (I j).card*(C₁*Real.exp (-(c₁*(m j)^ν))) := by
          rw [← nsmul_eq_mul]
          exact Finset.sum_le_card_nsmul _ _ _ hF
        _ ≤ 28*L*(m j)^2*(C₁*Real.exp (-(c₁*(m j)^ν))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by simp only [m]; ring
    · have : E j = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hr hω.1
      rw [this,measureReal_empty]
      positivity
  have hsum : P.real (⋃ j ∈ Finset.range n, E j) ≤ C*L*Real.exp (-(c₁/2*Y^ν)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j _ => hE j).trans ?_)
    rw [← Finset.mul_sum]
    calc _ ≤ 28*C₁*L*(A*Real.exp (-(c₁/2*Y^ν))) :=
          mul_le_mul_of_nonneg_left (htail Y n hY) (by positivity)
      _ = 28*C₁*A*(L*Real.exp (-(c₁/2*Y^ν))) := by ring
      _ ≤ C*(L*Real.exp (-(c₁/2*Y^ν))) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by ring
  refine (measureReal_mono (fun ω hbad => ?_) (measure_ne_top _ _)).trans hsum
  by_contra hgood
  refine hbad fun a b x y ha hb hta htb hx hd => ?_
  have hq : 0 ≤ |(y:ℝ)-x|/t := by positivity
  obtain ⟨j,hr,hu,hbdd,hcase⟩ := hj (t/Y) hs _ hq ((div_le_iff₀ ht₀).mpr hd)
  change T ≤ l j at hr
  change |(y:ℝ)-x|/t ≤ S.u (l j) at hu
  change j = 0 ∨ S.B (l j) ≤ C'*(phi v (|(y:ℝ)-x|/t)*l j) at hcase
  have hl₀ : 0 < l j := hT₀.trans_le hr
  have hW := hP.W_pos hl₀
  have hm₀ : 0 < m j := zero_lt_one.trans_le (hm j)
  have hjn : j < n := by
    by_contra hnj
    have h₁ : (2:ℝ)^n ≤ 2^j := pow_le_pow_right₀ (by norm_num) (not_lt.mp hnj)
    have h₂ : T*2^j ≤ t/Y := (le_div_iff₀ (by positivity)).mp hr
    have h₃ := (div_lt_iff₀ hT₀).mp hn
    nlinarith
  have hyx : |(y:ℝ)-x| ≤ m j*S.W (l j) := by
    have h₁ := (div_le_iff₀ ht₀).mp hu
    rw [Standing.W_eq_mul hl₀]
    calc _ ≤ S.u (l j)*t := h₁
      _ = m j*(l j*S.u (l j)) := by rw [← hml j]; ring
  have hmem : (⌊(x:ℝ)/S.W (l j)⌋,⌊(y:ℝ)/S.W (l j)⌋-⌊(x:ℝ)/S.W (l j)⌋) ∈ I j :=
    Finset.mem_product.mpr ⟨near_mem hW hx,floor_apart hW (hm j) hyx⟩
  have hnot : ω ∉ F j (⌊(x:ℝ)/S.W (l j)⌋,⌊(y:ℝ)/S.W (l j)⌋-⌊(x:ℝ)/S.W (l j)⌋) := fun h =>
    hgood (mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hjn))
      ⟨hr,mem_biUnion (Finset.mem_coe.mpr hmem) h⟩)
  obtain ⟨p,hp₁,hp₂,hp₃,hp₄⟩ := not_not.mp hnot a b x y ha hb hta (by rw [htb,hml j])
    (floor_near hW) (by
      push_cast
      rw [add_sub_cancel]
      exact floor_near hW)
  refine ⟨p,hp₁,hp₂,hp₃,hp₄.trans ?_⟩
  have hφ := phi_nonneg hbdd
  have hB := hP.pos t ht₀
  have hBl := (hP.pos _ hl₀).le
  rcases hcase with rfl|hcase
  · have h₁ : m 0 = Y := by simp [m]
    have h₂ : S.B (l 0) ≤ S.B t := hS.B_mono hl₀ (by
      rw [← hml 0]; exact le_mul_of_one_le_left hl₀.le (hm 0))
    have h₃ : 0 ≤ C*(t*phi v (|(y:ℝ)-x|/t)) := by positivity
    rw [h₁]
    calc C₁*Y*S.B (l 0) ≤ C*Y*S.B t := by gcongr
      _ = C*S.B t*Y := by ring
      _ ≤ _ := le_add_of_nonneg_left h₃
  · have h₃ : 0 ≤ C*S.B t*Y := by positivity
    calc C₁*m j*S.B (l j) ≤ C₁*m j*(C'*(phi v (|(y:ℝ)-x|/t)*l j)) := by gcongr
      _ = C₁*C'*(m j*l j*phi v (|(y:ℝ)-x|/t)) := by ring
      _ = C₁*C'*(t*phi v (|(y:ℝ)-x|/t)) := by rw [hml j]
      _ ≤ C*(t*phi v (|(y:ℝ)-x|/t)) := mul_le_mul_of_nonneg_right hCa (by positivity)
      _ ≤ _ := le_add_of_nonneg_right h₃

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
