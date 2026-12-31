/- Le Chen. B2–B4. From square A1 to simultaneous gradients, D. -/
module

public import TetrominoDeposition.Sh.CutMass.Gradient.Faces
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

open Motion

theorem gradientsFromMotion : GradientsFromMotion.{u} := by
  intro motion g S hg hs C₀ c₀ h₀ _ C₅ h₅
  obtain ⟨C,p,L,hC,_,_,_,run⟩ := motion g S hg hs
  obtain ⟨δ,hδ,hf⟩ := Gradient.fast.{u}
  obtain ⟨P₅,hP₅,hwin⟩ := Gradient.window (c₀ := c₀) (L := L) (p := p) hs h₀ hC hδ
  refine ⟨P₅,hP₅,?_⟩
  intro J hJ
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((hwin J hJ).and
    ((allowance hs h₀ (D := 1) le_rfl (u₀ := 1) zero_lt_one).and
      (eventually_ge_atTop (max S.t₀ (C₅+δ+8)))))
  refine ⟨C+36,max 1 r,by linarith,le_max_left _ _,?_⟩
  intro Ω _ P _ N hN d hn hd
  obtain ⟨hw,hB,h₁⟩ := hr d.n (max_le_iff.mp hn).2
  obtain ⟨w,R,hw,hwt,hR,hy,hdep,hsep,hbig,hmin,hm⟩ := hw d rfl hd
  have hn' := zero_lt_one.trans_le hd.1
  have ht : 1 ≤ (d.T:ℝ) := hd.1.trans hd.2.1
  have ht' := zero_lt_one.trans_le ht
  have hT : (d.T:ℝ) ≤ d.n^(C₀+1) := hd.2.2.1.trans
    (Real.rpow_le_rpow_of_exponent_le hd.1 (by linarith))
  have hB' := (hB d.T d.T.2 hd.2.2.1 d.T (by rw [Real.rpow_one]; exact hd.2.1)).1
  have hW := width_one hs hB' ht' le_rfl
  have hQ : C₅*(d.T:ℝ)+8 + δ*d.T ≤ d.n^(C₀+1) := by
    rw [Real.rpow_add_one hn'.ne']
    have ht'' : (C₅+δ+8)*d.T ≤ d.n*d.n^C₀ :=
      mul_le_mul (max_le_iff.mp h₁).2 hd.2.2.1 ht'.le hn'.le
    nlinarith
  obtain ⟨E,hE,he,he'⟩ := run d.T ((max_le_iff.mp h₁).1.trans hd.2.1) _ hy Ω P N hN
  rw [show -(J * Real.log d.n) = Real.log d.n * (-J) by ring,
    ← Real.rpow_def_of_pos hn'] at he
  obtain ⟨E',hE',he₁,he₂⟩ := good_event hN hE he
  obtain ⟨F,hF,hF',hb⟩ := Gradient.trials hN hf hn' hdep hsep ht hT
  refine ⟨E' ∩ F,hE'.inter hF,combine he₁ hF',?_⟩
  intro ω hω
  obtain ⟨hn₀,hω'⟩ := he₂ ω hω.1
  have moves : Gradient.Moves (N ω) d.T w (C₅*d.T+8) R := by
    intro c hc hwc q hq hx hmax
    have hcw : (w:ℝ) ≤ c := by exact_mod_cast hwc
    have hd' := Real.one_le_rpow hd.1 (show 0 ≤ C₀+1 by linarith)
    have hx' : |(q.start:ℝ)| ≤ d.n^(C₀+1) * S.W d.T :=
      hx.trans (((le_add_of_nonneg_right (by positivity : 0 ≤ δ*(d.T:ℝ))).trans
        hQ).trans (le_mul_of_one_le_right (zero_le_one.trans hd') hW))
    have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
    have hB₀ := hs.pos _ hw'
    refine le_trans (he' ω hω' _ w hd' hwt hmin _ (span_pre hc) (Gradient.to_end c)
      w ⟨le_rfl,?_⟩ q hq hx' (fun r hr' hi => (hmax r hr' hi).trans
        (le_add_of_nonneg_right hB₀.le)) _ (span_pre tsub_le_self)
          (Gradient.to_end _) ?_) hm
    · change (w:ℝ) ≤ -(↑(0:Time):ℝ) - -↑c
      simpa using hcw
    · change -(↑(c - (w:Time)) : ℝ) - -↑c ≤ (w:ℝ)
      rw [NNReal.coe_sub hwc,NNReal.coe_natCast]; linarith
  have hR' : R ≤ δ*w := by
    have hm' : ((w-1:ℕ):ℝ) ≤ w := Nat.cast_le.mpr (Nat.sub_le _ _)
    have hp : 0 ≤ Gradient.power C₀ J := by unfold Gradient.power; linarith
    linarith [mul_nonneg hp (Real.log_nonneg hd.1),mul_le_mul_of_nonneg_left hm' hδ.le]
  refine ⟨hn₀,?_⟩
  intro a ha ha' _H i k hi hik
  have hik' : |(i:ℝ)-k| ≤ 3 := by exact_mod_cast hik
  have hi' : |(i:ℝ)| ≤ C₅*d.T+8 := by linarith
  have hk : |(k:ℝ)| ≤ C₅*d.T+8 := by
    have h : |(k:ℝ)| ≤ |(i:ℝ)-k| + |(i:ℝ)| := by
      simpa [abs_sub_comm (k:ℝ) i] using abs_sub_le (k:ℝ) i 0
    linarith
  have h (x y : ℤ) := Gradient.along (x := x) (y := y) hn₀ ha ha' hw hδ hR' hQ moves (hb ω hω.2)
  have hu := h k i hk hi' hik'
  have hv := h i k hi' hk (by rwa [abs_sub_comm])
  push_cast at hu hv
  change |Gradient.value (N ω) a i - Gradient.value (N ω) a k| ≤ _
  rw [abs_le]
  constructor <;> linarith

end TetrominoDeposition.Sh.Cuts.Parts
