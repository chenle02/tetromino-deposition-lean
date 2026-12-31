/-
Le Chen. Replacing the clocks in one interval changes no launch outside it. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Tilted.Exchange
public import TetrominoDeposition.Shells.PassageAgreement.Clock

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter Topology

namespace TetrominoDeposition.Shells.Tilted

open Graphical
open Cell (RecordZ)
open Cell.Chord
open PassageAgreement

lemma left_shift {f g : Time → ℕ} (hf : Monotone f) (hg : Monotone g) {T r : Time} (hT : T < r)
    {a b : ℕ} (h : ∀ s, T ≤ s → s ≤ r → f s+a = g s+b) :
    leftLim f r+a = leftLim g r+b := by
  have hne : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨T,hT⟩
  have h₁ := hf.tendsto_leftLim r
  have h₂ := hg.tendsto_leftLim r
  rw [nhds_discrete,tendsto_pure] at h₁ h₂
  obtain ⟨s,hs₁,hs₂,hs₃⟩ := (h₁.and (h₂.and (Ioo_mem_nhdsLT hT))).exists
  rw [← hs₁,← hs₂]
  exact h s hs₃.1.le hs₃.2.le

variable {F f : Film} {t r : Time} {u u' : RecordZ}

lemma early_launch (hF : regular (frames F)) (hf : regular (frames f))
    (h : early t F = early t f) (hr : r ≤ t) (z : Cell.Tag) :
    Launch (axis (frames F) (flags F) u) (-(r:ℝ)) z ↔
      Launch (axis (frames f) (flags f) u') (-(r:ℝ)) z := by
  obtain ⟨i,e⟩ := z
  rw [launch_iff hF,launch_iff hf]
  rcases eq_zero_or_pos r with rfl|hr₀
  · simp [ring]
  have hc : ∀ s ≤ t, frames F i s = frames f i s := fun s hs => by
    have := congrFun (congrFun (congrArg (fun g : Film => g.val.1) h) i) s
    change F.val.1 i (min s t) = f.val.1 i (min s t) at this
    rwa [min_eq_left hs] at this
  have hl : leftLim (frames F i) r = leftLim (frames f i) r := by
    have := left_shift (hF i).2.1 (hf i).2.1 hr₀ (a := 0) (b := 0)
      (fun s _ hs => by rw [hc s (hs.trans hr)])
    simpa using this
  have hring : ring (frames F) i r ↔ ring (frames f) i r := by
    simp only [ring,hl,hc r hr]
  refine and_congr_right_iff.mpr (fun hR => ?_) |>.trans (and_congr_left' hring)
  have hk : leftLim (frames F i) r < frames F i t := hR.2.trans_le ((hF i).2.1 hr)
  have hk' : leftLim (frames F i) r < frames f i t := by rwa [← hc t le_rfl]
  have := congrFun (congrArg (fun g : Film => g.val.2) h) (i,leftLim (frames F i) r)
  change (if leftLim (frames F i) r < frames F i t then F.val.2 (i,_) else (19,false)) =
    (if leftLim (frames F i) r < frames f i t then f.val.2 (i,_) else (19,false)) at this
  rw [ite_eq_left hk,ite_eq_left hk'] at this
  have e₁ : flags F (i,leftLim (frames F i) r) = flags f (i,leftLim (frames F i) r) :=
    congrArg Prod.snd this
  simp only [colour]
  rw [e₁,hl]

lemma late_launch (hF : regular (frames F)) (hf : regular (frames f))
    (h : late t F = late t f) (hr : t < r) (z : Cell.Tag) :
    Launch (axis (frames F) (flags F) u) (-(r:ℝ)) z ↔
      Launch (axis (frames f) (flags f) u') (-(r:ℝ)) z := by
  obtain ⟨i,e⟩ := z
  rw [launch_iff hF,launch_iff hf]
  have hc : ∀ s, t ≤ s → frames F i s+frames f i t = frames f i s+frames F i t := fun s hs => by
    have := congrFun (congrFun (congrArg (fun g : Film => g.val.1) h) i) (s-t)
    change F.val.1 i (t+(s-t))-F.val.1 i t = f.val.1 i (t+(s-t))-f.val.1 i t at this
    rw [add_tsub_cancel_of_le hs] at this
    have h₁ : F.val.1 i t ≤ F.val.1 i s := (hF i).2.1 hs
    have h₂ : f.val.1 i t ≤ f.val.1 i s := (hf i).2.1 hs
    change F.val.1 i s+f.val.1 i t = f.val.1 i s+F.val.1 i t
    omega
  have hl := left_shift (hF i).2.1 (hf i).2.1 hr (a := frames f i t) (b := frames F i t)
    (fun s hs _ => hc s hs)
  have hr' := hc r hr.le
  have hring : ring (frames F) i r ↔ ring (frames f) i r := by
    simp only [ring]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₁,by omega⟩
  refine and_congr hring ?_
  have h₁ : frames F i t ≤ leftLim (frames F i) r := (hF i).2.1.le_leftLim hr
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h₁
  have hk' : leftLim (frames f i) r = frames f i t+k := by omega
  have := congrFun (congrArg (fun g : Film => g.val.2) h) (i,k)
  change F.val.2 (i,frames F i t+k) = f.val.2 (i,frames f i t+k) at this
  have e₁ : flags F (i,frames F i t+k) = flags f (i,frames f i t+k) := congrArg Prod.snd this
  simp only [colour]
  rw [hk,hk',e₁]

/-- The renewed film has the launches of f outside the interval [-t-s,-t) of the axis. -/
lemma renew_launch {f g : Film} {t s : Time} (hF : regular (frames (renew t s f g)))
    (hf : regular (frames f)) {x : ℝ} (hx : x < 0) (ho : ¬(-((t:ℝ)+s) ≤ x ∧ x < -t))
    (z : Cell.Tag) :
    Launch (axis (frames f) (flags f) u) x z ↔
      Launch (axis (frames (renew t s f g)) (flags (renew t s f g)) u') x z := by
  let r : Time := ⟨-x,by linarith⟩
  have e : x = -(r:ℝ) := by change x = - -x; ring
  rw [e]
  rcases le_or_gt r t with hr|hr
  · exact (early_launch hF hf (refresh_early _ _ _ _) hr z).symm
  · refine (late_launch hF hf (refresh_late _ _ _ _) (t := t+s) ?_ z).symm
    have h₁ : (t:ℝ) < -x := NNReal.coe_lt_coe.mpr hr
    rw [← NNReal.coe_lt_coe]
    change ((t+s:Time):ℝ) < -x
    push_cast
    by_contra hn
    exact ho ⟨by linarith,by linarith⟩

end TetrominoDeposition.Shells.Tilted
