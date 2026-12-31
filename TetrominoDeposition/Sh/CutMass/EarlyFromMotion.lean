/- Le Chen. B2–B4. A1 implies the early displacement test, Chapter 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Motion.Comparison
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

theorem earlyFromMotion : EarlyFromMotion.{u} := by
  intro motion g S hg hs C₀ c₀ h₀ hc D ε J hD hε hJ
  obtain ⟨C,p,L,hC,hp,hL,_,run⟩ := motion g S hg hs
  let e := min (ε/2) (1/2)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have he' : e ≤ 1/2 := min_le_right _ _
  have hsmall : 0 < 1-e := by linarith
  obtain ⟨r,_,hstart⟩ := Search.starts (c₀ := c₀) hs h₀
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max r 3)).and
    ((Real.tendsto_log_atTop.eventually_ge_atTop (1/J)).and
    ((window_size S he he').and
    ((allowance hs h₀ hD hsmall).and
    ((cutoff (C := C) (L := L) hsmall (by linarith) (by linarith) h₀ hJ).and
      (comparison hs he hC hp h₀ hc hJ))))))
  refine ⟨C,max 1 r₀,by linarith,le_max_left _ _,?_⟩
  intro Ω _ P _ N hN d hn hd ha
  obtain ⟨hr,hy,⟨ht,ht'⟩,hB,hL',hsep⟩ := hr₀ _ (max_le_iff.mp hn).2
  obtain ⟨hr,h₃⟩ := max_le_iff.mp hr
  let s := window e d.n
  let l := scaleLog d.n d.T C₀ J s
  have hn' := zero_lt_one.trans_le hd.1
  have hx : d.n^(1-e) ≤ s := by unfold s window; linarith [show 0 < d.n^(1-e) by positivity]
  have hs₀ := ht.trans hx
  have ht₀ := hs₀.trans ht'
  have hs₁ := hs.t₀_ge.trans hs₀
  have hy' : 1 ≤ J * Real.log d.n := by rw [mul_comm]; exact (div_le_iff₀ hJ).mp hy
  have hl := log_window hd h₀ h₃ hy' hs₁
  have hl₀ : 0 < l := zero_lt_one.trans_le hl.1
  have hsl := (hL' l hl).le.trans hx
  obtain ⟨hBs,hslack⟩ := hB d.T d.T.2 hd.2.2.1 s hx
  have hW : 0 < S.W s := pow_pos (zero_lt_one.trans_le hBs) 2
  have hsw : slack d D ≤ S.W s :=
    hslack.trans (show S.B s ≤ (S.B s)^2 by nlinarith)
  refine ⟨C * S.W s * l^p,by positivity,
    lt_of_le_of_lt (add_le_add le_rfl hsw)
      (hsep ht₀ hs₀ d.a (exponent hs hε hd ha) l hl),?_⟩
  obtain ⟨E,hE,hP,h⟩ := run d.T (ht₀.trans hd.2.1) _ hy' Ω P N hN
  rw [show -(J * Real.log d.n) = Real.log d.n * (-J) by ring,
    ← Real.rpow_def_of_pos hn'] at hP
  obtain ⟨F,hF,hF',hfg⟩ := good_event hN hE hP
  refine ⟨F,hF,hF',?_⟩
  intro ω hω A hA q hq t htt htcut f
  obtain ⟨hm,hw⟩ := hfg ω hω
  obtain ⟨_,⟨i,hi,_⟩,_⟩ := hq.2
  have hspace := Real.one_le_rpow hd.1 (show 0 ≤ C₀+1 by linarith)
  have hq' : |(q.start : ℝ)| ≤ d.n^(C₀+1) * S.W d.T := by
    rw [hi]
    have hT := hd.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le hd.1
      (show C₀ ≤ C₀+1 by linarith))
    exact ((hstart d hr hd A hA i).trans hT).trans (le_mul_of_one_le_right
      (zero_le_one.trans hspace) (width_one hs hBs (zero_lt_one.trans_le hs₁) (ht'.trans hd.2.1)))
  obtain ⟨hf,hf'⟩ := faces d t f
  have hspan : Span (pre d.T) (post 0) :=
    ⟨hf.1,hf'.2.1,hf.2.2.1.trans hf'.2.2.1,le_rfl⟩
  refine h ω hw _ s hspace hs₀ hsl _ (span_pre le_rfl) hspan s ⟨le_rfl,?_⟩
    q hq.1 hq' (same_start hm hq hslack) _ hf hf' ?_
  · change s ≤ -(↑(0:Time) : ℝ) - -↑d.T
    simpa using ht'.trans hd.2.1
  · rw [face_time (show t ∈ Icc 0 (d.T : ℝ) from ⟨htt.1.le,htt.2.le⟩)]
    change t - (d.T : ℝ) - -↑d.T ≤ 2*d.n^(1-e)
    have he₀ : e ≤ ε/2 := min_le_left _ _
    have hpow := Real.rpow_le_rpow_of_exponent_le hd.1 (show 1-ε ≤ 1-e by linarith)
    linarith [hs.t₀_ge]

end TetrominoDeposition.Sh.Cuts.Parts
