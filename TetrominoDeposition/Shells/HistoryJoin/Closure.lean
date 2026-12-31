/-
Le Chen. The connections at one scale and the longer connections on the two-sided axis.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.HistoryJoin.Clocks
public import TetrominoDeposition.Shells.HistoryJoin.Passage
public import TetrominoDeposition.Shells.HistoryJoin.Slide

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Shells.HistoryJoin

open Cell (RecordZ AxisZ)
open Graphical PassageAgreement PanelShift

universe u

/-- Compare bad sets which need not be measurable. -/
lemma pull_bad {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {μ : Measure S}
    {ρ : Measure T} [IsProbabilityMeasure ρ] {g : S → T} (hg : MeasurePreserving g μ ρ)
    {A : Set S} {E : Set T} (h : ∀ᵐ w ∂μ, w ∈ A → g w ∈ E) : μ.real A ≤ ρ.real E := by
  refine ENNReal.toReal_mono (measure_ne_top ρ E) ?_
  calc μ A ≤ μ (g ⁻¹' E) := measure_mono_ae h
    _ ≤ μ.map g E := Measure.le_map_apply hg.measurable.aemeasurable E
    _ = ρ E := by rw [hg.map_eq]

/-- A forward connection strictly before the new origin gives one at the
original place on the axis. -/
lemma place {n : Counts} {b : Cell.Bits} {h : RecordZ} {Y : AxisZ} {o v K : ℝ}
    (hn : regular n)
    (hL : ∀ t : ℝ, t ≠ 0 → ∀ z, Launch (axis n b h) t z ↔ Launch Y (t+o) z)
    {s r : Time} (hs : 0 < s) (hsr : s < r) {c d : Layer} {x y : ℤ}
    (hc : IsLayer none c) (hd : IsLayer none d)
    (htc : time c = o - r) (htd : time d = o - s)
    (hj : Ring.Join.Joined n b v s r x y K) : Connected Y v c d x y K := by
  have hs' : (0:ℝ) < s := hs
  have e₁ : time (slide (-o) c) = -(r:ℝ) := by
    change time c + -o = _
    rw [htc]; ring
  have e₂ : time (slide (-o) d) = -(s:ℝ) := by
    change time d + -o = _
    rw [htd]; ring
  have k := of_joined hn h hsr hj (slide_layer hc) (slide_layer hd) e₁ e₂
  have q := slide_connected (r := o) (l := -(r:ℝ)) (m := -(s:ℝ))
    (fun t ht z => hL t (by linarith [ht.2] : t < 0).ne z) e₁.ge e₂.le k
  rwa [slide_undo,slide_undo] at q

end TetrominoDeposition.Shells.HistoryJoin

namespace TetrominoDeposition.Shells

open HistoryJoin Graphical in
/-- H06. -/
theorem historyJoin.{u} : HistoryJoinSupply.{u} := by
  intro _ shift joins α hα B t₀ a b R hR Ω _ P _ N M hc h f v hd
  obtain ⟨Θ,_,ρ,_,N',M',hm,hv,hone⟩ := one_space shift hc
  have hj := joins α hα B t₀ a b R hR Θ ρ N' M' hm
  dsimp only at hj
  rw [hv] at hj
  obtain ⟨hshort,-,hlong⟩ := hj hd
  obtain ⟨ht₀,-,-,-,-,hB,-,-⟩ := hR
  constructor
  · intro D hD
    obtain ⟨C,k,hC,hk,hp⟩ := hshort (D+1) (by linarith)
    refine ⟨C+t₀,k,by linarith,hk,fun e z u t hu ht => ?_⟩
    have huk : 1 ≤ u^k := Real.one_le_rpow hu hk.le
    have h₀ : t₀ ≤ t := by nlinarith
    have h₁ : 1 ≤ t := ht₀.trans h₀
    have hBt := hB t h₀
    let T : Time := ⟨t,by linarith⟩
    obtain ⟨g,hg,hgood⟩ := hone (e+D*t+1)
    refine (pull_bad hg ?_).trans ((hp z u T hu (by
      change C * u^k ≤ t
      nlinarith)).trans ?_)
    · filter_upwards [hgood] with w hw hbad hcon
      obtain ⟨hn,l,hL⟩ := hw
      refine hbad fun c d x y hc hd h₂ h₃ h₄ h₅ hx hy => ?_
      let s : Time := ⟨e+D*t+1-time d,by linarith⟩
      let r : Time := ⟨e+D*t+1-time c,by linarith⟩
      have hj := hcon s r x y
        (by change e+D*t+1-time c ≤ (D+1)*t; linarith)
        (by change t/2 ≤ (e+D*t+1-time c)-(e+D*t+1-time d); linarith)
        (by change (e+D*t+1-time c)-(e+D*t+1-time d) ≤ 2*t; linarith)
        (hx.trans (by change _ ≤ (D+1)*B t^2; nlinarith [sq_nonneg (B t)]))
        (hy.trans (by change _ ≤ (D+1)*B t^2; nlinarith [sq_nonneg (B t)]))
      have hq := place hn hL
        (by change (0:ℝ) < e+D*t+1-time d; linarith)
        (by change e+D*t+1-time d < e+D*t+1-time c; linarith) hc hd
        (by change time c = e+D*t+1-(e+D*t+1-time c); ring)
        (by change time d = e+D*t+1-(e+D*t+1-time d); ring) hj
      obtain ⟨p,hp₁,hp₂,hp₃,hp₄⟩ := hq
      refine ⟨p,hp₁,hp₂,hp₃,hp₄.trans ?_⟩
      change C * B t * u^k ≤ (C+t₀) * B t * u^k
      gcongr
      linarith
    · gcongr
      linarith
  · intro D hD
    obtain ⟨C,c,ν,r₁,hC,hc₀,hν,hp⟩ := hlong D hD
    refine ⟨C,c,ν,max r₁ 1,hC,hc₀,hν,fun e r M' z₁ z₂ hr hM hz => ?_⟩
    have hr₁ : 1 ≤ r := (le_max_right _ _).trans hr
    have hMr : 0 < M'*r := by positivity
    obtain ⟨g,hg,hgood⟩ := hone (e+M'*r+1)
    refine (pull_bad hg ?_).trans (hp r M' 1 z₂ z₁ ((le_max_left _ _).trans hr) hM
      (by rwa [abs_sub_comm]))
    filter_upwards [hgood] with w hw hbad hcon
    obtain ⟨hn,l,hL⟩ := hw
    refine hbad fun c d x y hc hd h₂ h₃ hx hy => ?_
    let q : Time := ⟨1+M'*r,by linarith⟩
    exact place hn hL one_pos
      (by change (1:ℝ) < 1+M'*r; linarith) hc hd
      (by change time c = e+M'*r+1-(1+M'*r); rw [h₂]; ring)
      (by change time d = e+M'*r+1-(1:ℝ); rw [h₃]; ring)
      (hcon q x y (by change 1+M'*r = ((1:Time):ℝ)+M'*r; simp) hx hy)

end TetrominoDeposition.Shells
