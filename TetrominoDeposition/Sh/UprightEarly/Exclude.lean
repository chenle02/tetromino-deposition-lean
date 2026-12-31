/- Le Chen. I12b. Exclusion on the first window. Scale choices follow CutMass.EarlyFromMotion. -/
module

public import TetrominoDeposition.Sh.UprightEarly.Reader
public import TetrominoDeposition.Sh.UprightEarly.Starts
public import TetrominoDeposition.Sh.UprightEarly.Window
public import TetrominoDeposition.Exchange.CutsSizes

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

open Graphical Shells
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u


open Motion

lemma early_meas (A : UprightPaths.{u}) (d : Data) (D ε : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hN : Clocks P N) :
    NullMeasurableSet {ω | d.early D ε (N ω)} P := by
  obtain ⟨E,hE,he⟩ := pairReader A d (d.slack D)
  have hm : MeasurableSet {ω | ∃ ix : Index, (ix,N ω) ∈ E ∧ (ix.1 : ℝ) ≤ d.n^(1-ε)} :=
    test_exists fun ix => (hE.preimage (measurable_const.prodMk hN.1)).inter
      (test_const ((ix.1 : ℝ) ≤ d.n^(1-ε)))
  refine hm.nullMeasurableSet.congr ?_
  filter_upwards [(depth_and_good hN).2] with ω hω
  simp only [Data.early,he _ hω]

lemma drift {S : Scales} {v s A : ℝ} {d : Data} {m : Counts} {p : History}
    (hc : Cutting (axis m)) (hp : path m (pre d.H) (pre 0) p)
    (_hs : 0 < s) (hs' : s ≤ (d.H:ℝ)) (hr : Portions S v s A p)
    {t : ℝ} (ht : t ∈ Ioo 0 (d.H:ℝ)) (h : t < s) (e : Bool) :
    |(p.site (atLayer d t e) : ℝ) - p.start| ≤ A * S.W s := by
  let c := atLayer d t e
  let b := Shells.before (s - d.H)
  have hb : b ≤ pre 0 := Prod.Lex.toLex_le_toLex'.mpr
    ⟨by change s - d.H ≤ -(↑(0:Time):ℝ); simpa using sub_nonpos.mpr hs',fun _ => Fin.zero_le _⟩
  obtain ⟨hi,hl,hu⟩ := onLayer (d := d) ht e
  have hcb : c ≤ b := Prod.Lex.toLex_le_toLex.mpr (.inl (by
    change time c < s - (d.H:ℝ)
    rw [show time c = t - d.H from face_time ⟨ht.1.le,ht.2.le⟩ e]
    linarith))
  have hlo : p.On none (pre d.H) := ⟨(whole d).1,hp.2.1.le,hp.2.2.symm ▸ (whole d).2.2.1⟩
  have hhi : p.On none b := ⟨.inl rfl,hp.2.1.trans_le (hl.trans hcb),hb.trans_eq hp.2.2.symm⟩
  have hmid : p.On none c := ⟨hi,hp.2.1.trans_le hl,hu.trans_eq hp.2.2.symm⟩
  have hlen : time b - time (pre d.H) = s := by change s - d.H - -↑d.H = s; ring
  have hm := (hr _ _ hlo hhi (hl.trans hcb) hlen.ge).2 _ _ hmid hlo
    ⟨hl,hcb⟩ ⟨le_rfl,hl.trans hcb⟩
  have he : p.start = p.site (pre d.H) := (Diameter.splice_start hc hp.1).trans
    (congrArg p.site hp.2.1)
  rw [hlen,← he] at hm
  exact hm

theorem early (A : UprightPaths.{u}) {S : Scales} {g : ℝ → ℝ} (hs : S.Physical g)
    (motion : Intervals.{u} S (g 0)) : Early.{u} S := by
  intro C₀ c₀ D ε J h₀ hc hD hε hJ
  obtain ⟨C,p,L,hC,hp,hL,_,run⟩ := motion 1 le_rfl
  let e := min (ε/2) (1/2)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have he' : e ≤ 1/2 := min_le_right _ _
  have hsmall : 0 < 1-e := by linarith
  obtain ⟨r,_,hstart⟩ := starts (c₀ := c₀) hs h₀
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max r 3)).and
    ((Real.tendsto_log_atTop.eventually_ge_atTop (1/J)).and
    ((window_size S he he').and
    ((allowance hs h₀ hD hsmall).and
    ((cutoff (C := C) (L := (L:ℝ)) hsmall (by linarith) (by linarith) h₀ hJ).and
      (comparison hs he hC (p := (p:ℝ)) (by exact_mod_cast hp) h₀ hc hJ))))))
  refine ⟨C,max 1 r₀,by linarith,le_max_left _ _,?_⟩
  intro d hn hd ha Ω _ P _ N hN
  obtain ⟨hr,hy,⟨ht,ht'⟩,hB,hL',hsep⟩ := hr₀ _ (max_le_iff.mp hn).2
  obtain ⟨hr,h₃⟩ := max_le_iff.mp hr
  let s := window e d.n
  let l := scaleLog d.n d.H C₀ J s
  have hn' := zero_lt_one.trans_le hd.1
  have hx : d.n^(1-e) ≤ s := by unfold s window; linarith [show 0 < d.n^(1-e) by positivity]
  have hs₀ := ht.trans hx
  have ht₀ := hs₀.trans ht'
  have hs₁ := hs.t₀_ge.trans hs₀
  have hy' : 1 ≤ J * Real.log d.n := by rw [mul_comm]; exact (div_le_iff₀ hJ).mp hy
  have hl := log_window hd h₀ h₃ hy' hs₁
  have hsl := (hL' l hl).le.trans hx
  rw [Real.rpow_natCast] at hsl
  obtain ⟨hBs,hslack⟩ := hB d.H d.H.2 hd.2.2.1 s hx
  have hsw : d.slack D ≤ S.W s :=
    hslack.trans (show S.B s ≤ (S.B s)^2 by nlinarith)

  have hsep' := hsep ht₀ hs₀ d.a (exponent hs hε hd ha) l hl
  rw [Real.rpow_natCast] at hsep'
  obtain ⟨E,_,_,hP,h⟩ := run 0 d.H 0 _ (ht₀.trans hd.2.1) hy'
  have hbad := hP Ω P N hN
  rw [show -(J * Real.log d.n) = Real.log d.n * (-J) by ring,
    ← Real.rpow_def_of_pos hn'] at hbad
  refine ⟨early_meas A d D ε hN,le_trans
    (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)) hbad⟩
  filter_upwards [(depth_and_good hN).2] with ω hm
  rintro ⟨ix,⟨t,ht,hu,f,p₁,p₂,h₁,h₂,hx,hy₂,_⟩,hi⟩ hw
  have hspace := Real.one_le_rpow hd.1 (show 0 ≤ C₀+1 by linarith)
  have htcut : t < s := by
    have he₀ : e ≤ ε/2 := min_le_left _ _
    have hpow := Real.rpow_le_rpow_of_exponent_le hd.1 (show 1-ε ≤ 1-e by linarith)
    change (ix.1:ℝ) ≤ d.n^(1-ε) at hi
    unfold s window
    linarith [ht.2,hs.t₀_ge]
  have htime : time (pre 0) - time (pre d.H) = (d.H:ℝ) := by simp [pre,time,Shells.before]
  have hi' : inside 0 d.H (pre d.H) (pre 0) :=
    ⟨whole d,by simp [time,pre,Shells.before],le_rfl⟩
  have hu' := (h _ hm hw _ s hspace hs₀ hsl _ _ hi' ((ht'.trans hd.2.1).trans_eq htime.symm)
    htime.le).2
  have hr {b : Bool} {q : History} (hq : d.near (N ω) b (d.slack D) q) :
      |(q.site (atLayer d t f) : ℝ) - q.start| ≤ C*l^p * S.W s := by
    have hq' : |(q.start : ℝ) - 0| ≤ d.n^(C₀+1) * S.W d.H := by
      rw [sub_zero]
      have hT := hd.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le hd.1
        (show C₀ ≤ C₀+1 by linarith))
      exact ((hstart d hr hd _ (near_start hq)).trans hT).trans (le_mul_of_one_le_right
        (zero_le_one.trans hspace) (width_one hs hBs (zero_lt_one.trans_le hs₁) (ht'.trans hd.2.1)))
    have hcont : contender (N ω) (pre d.H) (pre 0) (price false (tickets d b))
        (1*S.B s) q := by
      rw [← price_eq,one_mul]
      obtain ⟨hq,r,M,hr',hM,hb⟩ := hq
      exact ⟨hq,r,M,hr',hM,hb.trans hslack⟩
    exact drift (A.geometry.2 _ hm).1 hq.1 (zero_lt_one.trans_le hs₁) (ht'.trans hd.2.1)
      (hu' _ false (tickets d b) q hcont hq' (by simp)) hu htcut f
  obtain ⟨_,_,hsc,_⟩ := h₁.2
  obtain ⟨i,he,_⟩ := score_iff.mp hsc
  change d.list.site i = p₁.start at he
  obtain ⟨_,_,hsc',_⟩ := h₂.2
  obtain ⟨_,he',_⟩ := score_iff.mp hsc'
  change d.list.j = p₂.start at he'
  have hgap := hsep'.trans_le (hd.2.2.2.2.2 i).2.1
  rw [he,he'] at hgap
  have hleft := (abs_le.mp (hr h₁)).2
  change p₁.site (atLayer d t f) = _ at hx
  rw [hx] at hleft
  change |(p₂.site (atLayer d t f):ℝ) - ix.2| ≤ d.slack D at hy₂
  linarith only [hgap,hleft,(abs_le.mp (hr h₂)).1,(abs_le.mp hy₂).2,hsw]

end TetrominoDeposition.Sh.Upright.Cuts
