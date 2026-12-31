/-
Le Chen. T:sh-order, I11c. Choose the height before changing clock realizations. Book, Chapter
20. Adapts Shells.Common.LevelChoice and LevelProof.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Pairs
public import TetrominoDeposition.Sh.UprightAddition.Readers
public import TetrominoDeposition.Sh.UprightAddition.Start
public import TetrominoDeposition.Sh.UprightAddition.Returns
public import TetrominoDeposition.Shells.Common.ScaleProof
public import TetrominoDeposition.Shells.Common.ScaleWidth

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Common (choose_width choose_level)
variable {Ω : Type*} [MeasurableSpace Ω] (D : Supply Ω)
  {b W B m C A d δ ξ u y K L : ℝ} {k : ℕ}

lemma success_law (u b W y : ℝ) :
    ∃ E : ℝ → Set AxisZ, (∀ x, 0 < x → Reads (Reaches D.pay (D.v 0) u b W x y) (E x)) ∧
      AntitoneOn (fun x => D.μ.real (E x)) (Ioi 0) := by
  choose F hF using fun (x : ℝ) (hx : 0 < x) => success_reads D.pay
    (a := u) (b := u+b) (r := W) (y := y) D.speed hx
  let E (x : ℝ) := if hx : 0 < x then F x hx else ∅
  have he (x : ℝ) (hx : 0 < x) : Reads (Reaches D.pay (D.v 0) u b W x y) (E x) := by
    rw [show E x = F x hx by exact dite_eq_left hx]
    exact hF x hx
  refine ⟨E,he,?_⟩
  intro x hx z hz hxz
  apply D.compare (he z hz).1 (he x hx).1
  intro X hX h
  obtain ⟨p,hp,h₁,h₂,h₃,h₄⟩ := ((he z hz).2 _ hX).mp h
  exact ((he x hx).2 _ hX).mpr ⟨p,hp,h₁,h₂,h₃,hxz.trans h₄⟩

def RuleLevel (A C d m δ : ℝ) (k : ℕ) : Prop :=
  ∀ B : ℝ, 0 < B → ∀ p : ℝ → ℝ, AntitoneOn p (Ioi 0) →
    p (C*B) ≤ δ/20000 → Real.exp (-A*k) ≤ p (Real.sqrt ((k:ℝ)/d)*B) →
    ∃ x, 2*m*B ≤ x ∧ x ≤ Real.sqrt ((k:ℝ)/d)*B ∧
      10000*(p (x-m*B))^2 ≤ δ*p x

lemma choose_at (hk : RuleLevel A C d m δ k)
    (hb : 0 < b) (hw : 4 ≤ W) (hB : 0 < B) (hm : 1 ≤ m)
    (hδ : 0 < δ) (he : 2*δ ≤ ξ/2) (hs : 0 < Real.sqrt ((k:ℝ)/d)*B)
    (hl : Real.sqrt ((k:ℝ)/d)*B ≤ L) (hC : 0 < C)
    (hK : K⁻¹ ≤ Real.exp (-A*k))
    (ht : ∀ E, Reads (Reaches D.pay (D.v 0) u b W (C*B) y) E → D.μ.real E ≤ δ/20000)
    (hg : ∀ E, Reads (Reaches D.pay (D.v 0) u b W (Real.sqrt ((k:ℝ)/d)*B) y) E →
      Real.exp (-A*k) ≤ D.μ.real E)
    (hp : D.P.real {ω | ¬ Limits D.pay (D.v 0) u b y W L (D.f ω)} ≤ δ*Real.exp (-A*k)) :
    ∃ h, 2*m*B ≤ h ∧ h ≤ L ∧ Fit D.pay D.μ (D.v 0) B W m ξ K u y b L h := by
  obtain ⟨E,hE,hanti⟩ := success_law D u b W y
  have hlow := hg _ (hE _ hs)
  obtain ⟨h,h₀,h₁,h₂⟩ := hk B hB _ hanti (ht _ (hE _ (mul_pos hC hB))) hlow
  have hmB := mul_pos (zero_lt_one.trans_le hm) hB
  have hx : 0 < h-m*B := by linarith only [hmB,h₀]
  have hh : 0 < h := by linarith only [hmB,hx]
  have ha := hlow.trans (hanti hh hs h₁)
  exact ⟨h,h₀,h₁.trans hl,relative_failure D hb hw hx (hs.trans_le hl) he (hE _ hh)
    (hE _ hx) (hK.trans ha) h₂ (hp.trans (mul_le_mul_of_nonneg_left ha hδ.le))⟩

private lemma short_error (A : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, Real.exp (-(A+1)*k) ≤ δ * Real.exp (-A*k) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (-Real.log δ))] with k hk
  rw [show -(A+1)*k = -(k:ℝ) + -A*k by ring,Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact (Real.le_log_iff_exp_le hd).mp (by linarith only [hk])

lemma select_levels {m ξ : ℝ} (hm : 1 ≤ m) (hξ : 0 < ξ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ r : ℝ in atTop,
      4 ≤ D.S.W r ∧ 0 < D.S.B r ∧
      ∃ b L : ℝ, 0 < b ∧ b ≤ r/2 ∧ L ≤ K*D.S.B r ∧
      ∀ u y : ℝ, ∃ h, 2*m*D.S.B r ≤ h ∧ h ≤ L ∧
        Fit D.pay D.μ (D.v 0) (D.S.B r) (D.S.W r) m ξ K u y b L h := by
  let δ := min 1 (ξ/4)
  have hd : 0 < δ := by unfold δ; positivity
  have he : 2*δ ≤ ξ/2 := by linarith only [show δ ≤ ξ/4 from min_le_right _ _]
  obtain ⟨A,ha,hg⟩ := band_gain D
  obtain ⟨C,d,hC,hD,hp⟩ := band_penalty D (A+1)
  obtain ⟨M,hM,ht⟩ := start_tail D (show 0 < δ/20000 by positivity)
  obtain ⟨k,hk,hp',hg',hz,hr⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (hp.and ((hg d hD).and ((short_error A hd).and
      (choose_level ha hM hD hm hd (show δ ≤ 1 from min_le_left _ _)))))).exists
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hp'.and hg')
  let K := max 1 (max (C*Real.sqrt ((k:ℝ)/d)) (Real.exp (A*k)))
  have hK : K⁻¹ ≤ Real.exp (-A*k) := by
    rw [neg_mul,Real.exp_neg]
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨K,le_max_left _ _,?_⟩
  filter_upwards [ht,choose_width D.physical hD hk T,eventually_gt_atTop 0,
    Interior.sep_width D.physical (show (0:ℝ) < 4⁻¹ by norm_num)] with r ht' hw hr₀ hw'
  obtain ⟨s,hs,hs₀,hb,hw,heq⟩ := hw
  have hW : 4 ≤ D.S.W r := by linarith only [hw']
  have hB := D.physical.pos r hr₀
  have hb' : 0 < k*s := mul_pos (Nat.cast_pos.mpr hk) hs₀
  have hlow := mul_pos (Nat.cast_pos.mpr hk) (D.physical.pos s hs₀)
  have hL : C*k*D.S.B s = C*Real.sqrt ((k:ℝ)/d)*D.S.B r := by rw [mul_assoc,heq,mul_assoc]
  refine ⟨hW,hB,k*s,C*k*D.S.B s,hb',hb,?_,?_⟩
  · rw [hL]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hB.le
  intro u y
  refine choose_at D hr hb' hW hB hm hd he (heq ▸ hlow) ?_ hM hK
    (ht' _ hb' hb u y) ?_ ?_
  · rw [← heq,mul_assoc]
    exact le_mul_of_one_le_left hlow.le hC
  · rw [hw,← heq]
    exact (hT s hs).2 u y
  · rw [hw]
    exact ((hT s hs).1 u y).trans hz

end TetrominoDeposition.Sh.A3
