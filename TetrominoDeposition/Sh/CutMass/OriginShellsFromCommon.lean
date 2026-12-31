/- Le Chen. B2–B4. Specialize the common original-clock event to B2, D. -/
module

public import TetrominoDeposition.Sh.CutMass.Origin.Bounds
@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

namespace Supply
open Origin

lemma Origin.ready {S : Scales} {d : Data} {C₀ c₀ C₅ r d₂ : ℝ} {ix : Index}
    (h₂ : d₂ < 1/2) (hd : d.Allowed S C₀ c₀)
    (hn : 1 + C₅ ≤ d.n) (hi : ix ∈ band d C₅) (hs : Search.Starts d) (hr : r ≤ d.n^d₂) :
    CommonShell.Ready d (fixed ix) r (C₀+3) := by
  obtain ⟨hi,hx⟩ := Finset.mem_product.mp hi
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  have hlo := Int.ceil_le.mp hl
  have hhi := Int.lt_ceil.mp (show ix.1 < ⌈(d.T:ℝ)⌉ by omega)
  have h₁ := Real.one_le_sqrt.mpr hd.1
  have hs' := (Int.le_floor.mp (abs_le.mpr (Finset.mem_Icc.mp hx)))
  rw [Int.cast_abs] at hs'
  have hr' : r ≤ d.n := (hr.trans (Real.rpow_le_rpow_of_exponent_le hd.1
    (show d₂ ≤ 1 by linarith))).trans_eq (Real.rpow_one _)
  refine ⟨⟨show 0 ≤ (ix.1:ℝ) by linarith,hhi.le⟩,hr'.trans hd.2.1,
    hd.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le hd.1 (by linarith)),?_⟩
  intro A hA i
  have ht := hs A hA i
  have hn' := zero_lt_one.trans_le hd.1
  calc
    |(A.site i:ℝ)-ix.2| ≤ |(A.site i:ℝ)| + |(ix.2:ℝ)| := abs_sub _ _
    _ ≤ (1+C₅)*d.T := by linarith
    _ ≤ d.n * d.n^C₀ := mul_le_mul hn hd.2.2.1 d.T.2 hn'.le
    _ = d.n^(C₀+1) := by rw [Real.rpow_add_one hn'.ne',mul_comm]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd.1 (by linarith)

theorem originShellsFromCommon : OriginShellsFromCommon.{u} := by
  intro common g S hg hs C₀ c₀ h₀ _ C₅ d₁ d₂ J _ h₁ h₂ h₃ hJ
  obtain ⟨Z,L,hZ,hL,chooseD⟩ := common g S hg hs d₁ d₂ (C₀+3) h₁ h₂
    (by linarith) 1 (1/4) J le_rfl (by norm_num) hJ
  obtain ⟨C,hC,chooseη⟩ := chooseD (Z+8) (by linarith)
  obtain ⟨δ,n₀,_,hn₀,run⟩ := chooseη 1 zero_lt_one
  obtain ⟨n₁,_,starts⟩ := Search.starts (c₀ := c₀) hs h₀
  obtain ⟨n₂,hw⟩ := eventually_atTop.mp (Motion.allowance (D := 1) hs h₀ le_rfl h₁)
  let n₃ := max n₀ (max n₁ (max n₂ (1+C₅)))
  refine ⟨Z+2,Z+C+10,by linarith,by linarith,by linarith,L,n₃,hL,
    hn₀.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N hN d hn hd ix hi
  obtain ⟨h₄,ht⟩ := max_le_iff.mp hn
  obtain ⟨h₅,ht⟩ := max_le_iff.mp ht
  obtain ⟨h₆,h₇⟩ := max_le_iff.mp ht
  obtain ⟨F,hF,hP,h⟩ := run Ω P N hN d h₄
  let A := fun ω : Ω => (fixed ix,ω)
  refine ⟨(A ⁻¹' F)ᶜ,(hF.preimage (measurable_const.prodMk measurable_id)).compl,
    by rw [compl_compl]; exact hP (fixed ix),?_⟩
  intro ω hω
  obtain ⟨_,_,hfail⟩ := h (fixed ix) ω hω
  let I := levels d.n d₁ d₂
  let B := I.filter (fun j => ¬CommonShell.Tests d (N ω) (fixed ix) S (g 0)
    (radius j) (C₀+3) 1 Z (Z+8) C δ 1)
  have hB : (B.card:ℝ) ≤ (1/4:ℝ)*I.card := hfail
  have hnB : 4*B.card ≤ I.card := by
    exact_mod_cast (show (4:ℝ)*B.card ≤ I.card by linarith)
  refine le_trans (Nat.mul_le_mul_left 4 (Finset.card_le_card ?_)) hnB
  intro j hj
  obtain ⟨hj,hbad⟩ := Finset.mem_filter.mp hj
  obtain ⟨hmin,hmax⟩ := Cover.radii hd.1 (h₁.trans h₂).le hj
  have hb := (hw _ h₆ d.T d.T.2 hd.2.2.1 _ hmin).1
  have hr : 1 ≤ radius j := (Real.one_le_rpow hd.1 h₁.le).trans hmin
  have hh := ready h₃ hd h₇ hi (starts d h₅ hd) hmax
  exact Finset.mem_filter.mpr ⟨hj,fun ht => hbad
    (bounds hr (one_le_pow₀ hb) hb hZ (by linarith) hh ht)⟩

end Supply

end TetrominoDeposition.Sh.Cuts.Parts
