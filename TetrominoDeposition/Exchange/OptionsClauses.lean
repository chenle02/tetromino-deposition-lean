/-
Le Chen. The clauses of a bridge which hold for every pair of ends near the centre:
connections to the box, and the gain and the window of the middle piece. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsMove
public import TetrominoDeposition.Exchange.OptionsEvidence
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Variables

/-- The path estimates of one scale, with one constant C. The time range contains
the cuts at 2r, the sites contain the box, and a gap r/2 is enough: a filled cylinder
ends r/2 before the exit. -/
structure Scale (v r w b K C : ℝ) (X : AxisZ) : Prop where
  pos : 0 < r
  width : 0 ≤ w
  price : 0 ≤ b
  box : 4 ≤ K
  paths : ∃ A L L' δ η δ' η' : ℝ, L' ≤ A ∧ L ≤ C ∧ L' ≤ C ∧
    BoundedPaths X none v r w b 2 K A L δ η ∧ Connections X none v r w b 2 K (1/2) L' δ' η'

variable {X Y : AxisZ} {v r w b K C s : ℝ} {y i k : ℤ} {a c : Layer}

lemma Scale.link (h : Scale v r w b K C X) (ha : IsLayer none a) (hc : IsLayer none c)
    (h1 : |time a| ≤ 2*r) (h2 : |time c| ≤ 2*r) (hg : r/2 ≤ time c - time a)
    (hi : |(i:ℝ)| ≤ K*w) (hk : |(k:ℝ)| ≤ K*w) : Count.Link v b w C 0 X a c i k := by
  obtain ⟨A,L,L',δ,η,δ',η',hA,hL,hL',hB,hC⟩ := h.paths
  exact link_of_paths hB hC ⟨ha,hc,h1,h2,by linarith,hi,hk⟩ hA h.price h.width hL hL'

/-- The same at the centre (s,y). -/
theorem Scale.link_at (h : Scale v r w b K C X) (hs : SeenFrom s y X Y)
    (ha : IsLayer none a) (hc : IsLayer none c)
    (h1 : |time a - s| ≤ 2*r) (h2 : |time c - s| ≤ 2*r) (hg : r/2 ≤ time c - time a)
    (hi : |(i:ℝ)-y| ≤ K*w) (hk : |(k:ℝ)-y| ≤ K*w) : Count.Link v b w C y Y a c i k := by
  have ht (d : Layer) : time (moveLayer (-s) d) = time d - s := (sub_eq_add_neg _ _).symm
  have hl := h.link (moveLayer_isLayer (s := -s) ha) (moveLayer_isLayer (s := -s) hc)
    (by rwa [ht]) (by rwa [ht]) (by rw [ht,ht]; linarith)
    (i := i-y) (k := k-y) (by push_cast; exact hi) (by push_cast; exact hk)
  have := link_carry hs hl
  rwa [moveLayer_neg',moveLayer_neg',sub_add_cancel,sub_add_cancel] at this

/-- The clause `links` of a bridge. -/
theorem Scale.links (h : Scale v r w b K C X) (hs : SeenFrom s y X Y)
    (hi : |(i:ℝ)-y| ≤ K*w) (hk : |(k:ℝ)-y| ≤ K*w) :
    ∀ c, IsLayer none c → ∀ x, Count.InBox r w (s,(y:ℝ)) (time c) x →
      Count.Link v b w C y Y (Count.entrance r (s,(y:ℝ))) c i x ∧
      Count.Link v b w C y Y c (Count.exitLayer r (s,(y:ℝ))) x k := by
  rintro c hc x ⟨⟨h1,h2⟩,hx⟩
  have hr := h.pos
  have hx' : |(x:ℝ)-y| ≤ K*w :=
    (show |(x:ℝ)-y| ≤ 4*w from hx).trans (mul_le_mul_of_nonneg_right h.box h.width)
  change s ≤ time c at h1
  change time c ≤ s+r at h2
  have e1 : time (Count.entrance r (s,(y:ℝ))) = s-2*r := rfl
  have e2 : time (Count.exitLayer r (s,(y:ℝ))) = s+2*r := rfl
  have hc' : |time c - s| ≤ 2*r := abs_le.mpr ⟨by linarith,by linarith⟩
  exact ⟨h.link_at hs (.inl rfl) hc (by rw [e1]; exact abs_le.mpr ⟨by linarith,by linarith⟩)
      hc' (by rw [e1]; linarith) hi hx',
    h.link_at hs hc (.inr (.inl rfl)) hc'
      (by rw [e2]; exact abs_le.mpr ⟨by linarith,by linarith⟩) (by rw [e2]; linarith) hx' hk⟩

/-- The middle piece of a bridge. -/
theorem Scale.middle (h : Scale v r w b K C X) (hs : SeenFrom s y X Y)
    (hi : |(i:ℝ)-y| ≤ K*w) (hk : |(k:ℝ)-y| ≤ K*w) :
    ∃ q, Count.Ride v Y (Count.entrance r (s,(y:ℝ))) (Count.exitLayer r (s,(y:ℝ))) i k
      (-(C*b)) q ∧ q.Confined none (siteWindow y (C*w)) := by
  have hr := h.pos
  have e1 : time (Count.entrance r (s,(y:ℝ))) = s-2*r := rfl
  have e2 : time (Count.exitLayer r (s,(y:ℝ))) = s+2*r := rfl
  obtain ⟨p,hp,hq,hc⟩ := h.link_at hs (a := Count.entrance r (s,(y:ℝ)))
    (c := Count.exitLayer r (s,(y:ℝ))) (.inl rfl) (.inr (.inl rfl))
    (by rw [e1]; exact abs_le.mpr ⟨by linarith,by linarith⟩)
    (by rw [e2]; exact abs_le.mpr ⟨by linarith,by linarith⟩) (by rw [e1,e2]; linarith) hi hk
  refine ⟨p,⟨hp.1,hp.2.1,hp.2.2,?_⟩,hq⟩
  unfold History.cost at hc
  unfold History.centered
  linarith

/-- The clause `gain` of a bridge. -/
theorem Scale.gain (h : Scale v r w b K C X) (hs : SeenFrom s y X Y)
    (hi : |(i:ℝ)-y| ≤ K*w) (hk : |(k:ℝ)-y| ≤ K*w) {q : History}
    (hq : Endpoints Y none (Count.entrance r (s,(y:ℝ))) (Count.exitLayer r (s,(y:ℝ))) i k q) :
    q.centered v ≤ C*b := by
  have hr := h.pos
  obtain ⟨A,L,L',δ,η,δ',η',-,-,hL',-,hC⟩ := h.paths
  have hb : SeenFrom (-s) (-y) Y X := by
    intro t j e
    have := hs (t + -s) (j + -y) e
    simpa using this.symm
  have hp := carry_across hb hq.1
  have hj := gain_of_paths hC (a := moveLayer (-s) (Count.entrance r (s,(y:ℝ))))
    (c := moveLayer (-s) (Count.exitLayer r (s,(y:ℝ)))) (i := i + -y) (k := k + -y)
    ⟨moveLayer_isLayer (.inl rfl),moveLayer_isLayer (.inr (.inl rfl)),
      show |s-2*r + -s| ≤ 2*r from abs_le.mpr ⟨by linarith,by linarith⟩,
      show |s+2*r + -s| ≤ 2*r from abs_le.mpr ⟨by linarith,by linarith⟩,
      show 1/2*r ≤ (s+2*r + -s) - (s-2*r + -s) by linarith,
      show |((i + -y : ℤ):ℝ)| ≤ K*w by push_cast; exact hi,
      show |((k + -y : ℤ):ℝ)| ≤ K*w by push_cast; exact hk⟩ h.price hL'
    (q := carry (-s) (-y) q) ⟨hp,?_,?_⟩
  · unfold History.centered at hj ⊢
    rwa [carry_reward,carry_duration] at hj
  · change q.start - - -y = _
    rw [hq.2.1]; ring
  · change (carry (-s) (-y) q).site (moveLayer (-s) q.last) = _
    rw [carry_site]; exact congrArg (· + -y) hq.2.2

end TetrominoDeposition.Exchange
