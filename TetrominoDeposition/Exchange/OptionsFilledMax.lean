/-
Le Chen. The maximum of the new system exceeds the old outer pieces by at most a constant
times b, from the path estimates in both systems. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsBridge
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Count
open Shells.Variables

variable {X Y X₀ Y₀ : AxisZ} {v N r W C C₀ K b m m' D s t u lo hi : ℝ} {F : Set ℤ}
  {f : Rewards} {j : Bool} {L R : History} {i k y : ℤ} {a c : Layer}

lemma SeenFrom.back (h : SeenFrom u y X₀ X) : SeenFrom (-u) (-y) X X₀ := by
  intro t j e
  have := h (t + -u) (j + -y) e
  simpa using this.symm

/-- Any path between two times near the centre gains at most C b, however short. -/
theorem Scale.short_gain (h : Scale v r W b K C X₀) (hs : SeenFrom u y X₀ X)
    (h1 : |time a - u| ≤ 2*r) (h2 : |time c - u| ≤ 2*r) {p : History}
    (hp : p.Across X none a c) (hi : |(p.start:ℝ)-y| ≤ K*W) : p.centered v ≤ C*b := by
  obtain ⟨A,L,L',δ,η,δ',η',-,hL,-,hB,-⟩ := h.paths
  have hq := carry_across hs.back hp
  have ht (d : Layer) : time (moveLayer (-u) d) = time d - u := (sub_eq_add_neg _ _).symm
  have hj := (hB _ hq.1
    (by rw [hq.2.1]; change |time _| ≤ _; rwa [ht])
    (by rw [hq.2.2]; change |time _| ≤ _; rwa [ht])
    (.inl (by
      change |((p.start - - -y : ℤ):ℝ)| ≤ K*W
      push_cast; simpa using hi))).1
  unfold History.cost at hj
  rw [carry_reward,carry_duration] at hj
  have hm := mul_le_mul_of_nonneg_right hL h.price
  unfold History.centered
  linarith

/-- The new maximum. The box is [lo,hi] × F inside [u-r/2,u+3r/2] × the window A W. At r = 6r'
and u = u'-3r' the time range is the cylinder [u'-6r',u'+6r'] of the failure test. -/
theorem Pieces.max_le {A : ℝ} (h : Pieces v N r W C (u,(y:ℝ)) X f j L R i k s t)
    (hx : Cutting X) (hy : Cutting Y) (hag : AgreeOff lo hi F X Y)
    (hX : Scale v r W b K C₀ X₀) (hsX : SeenFrom u y X₀ X)
    (hY : Scale v r W b K C₀ Y₀) (hsY : SeenFrom u y Y₀ Y) (hC₀ : 0 ≤ C₀)
    (hr : Room N r (u,(y:ℝ))) (h1 : u-r/2 ≤ lo) (hab : lo ≤ hi) (h2 : hi ≤ u+3*r/2)
    (hF : ∀ x ∈ F, |(x:ℝ)-y| ≤ A*W) (hK : A*W+1 ≤ K*W)
    (hei : |(i:ℝ)-y| ≤ K*W) (hk : |(k:ℝ)-y| ≤ K*W)
    (hm : Maximum (whole N X) (price f j) ↑m) (hm' : Maximum (whole N Y) (price f j) ↑m')
    (hD : m - ((s + L.centered v) + (t + R.centered v) + v*N) ≤ D) (hD0 : 0 ≤ D) :
    m' ≤ (s + L.centered v) + (t + R.centered v) + v*N + (2*D + 3*(C₀*b)) := by
  have hr0 := hr.pos
  have hl := hr.low
  have hh := hr.high
  change 0 ≤ u-8*r at hl
  change u+8*r ≤ N at hh
  have he : 0 ≤ C₀*b := mul_nonneg hC₀ hX.price
  have e1 : time (entrance r (u,(y:ℝ))) = u-2*r := rfl
  have e2 : time (exitLayer r (u,(y:ℝ))) = u+2*r := rfl
  have near (x : ℤ) (hx : ∃ i ∈ F, |(x:ℝ)-i| ≤ 1) : |(x:ℝ)-y| ≤ K*W := by
    obtain ⟨i',hi',hd⟩ := hx
    exact ((abs_sub_le _ (i':ℝ) _).trans (add_le_add hd (hF i' hi'))).trans (by linarith)
  have rng (d : Layer) (hl : before lo ≤ d) (hh : d ≤ after hi) : lo ≤ time d ∧ time d ≤ hi :=
    ⟨Interior.time_mono hl,Interior.time_mono hh⟩
  have ride {a c : Layer} {i k : ℤ} (hl : Link v b W C₀ y X a c i k) :
      ∃ q, Ride v X a c i k (-(C₀*b)) q := by
    obtain ⟨p,hp,-,hc⟩ := hl
    refine ⟨p,hp.1,hp.2.1,hp.2.2,?_⟩
    unfold History.cost at hc
    unfold History.centered
    linarith
  have := h.outer.max_le hx hy hag (by linarith) hab (by linarith) hm hm' hD hD0 he he
    (g := C₀*b) ?_ ?_ ?_
  · linarith
  · intro a i₁ ha hl hh hi₁
    obtain ⟨t1,t2⟩ := rng a hl hh
    exact ride (hX.link_at hsX ha (.inr (.inl rfl))
      (abs_le.mpr ⟨by linarith,by linarith⟩) (by rw [e2]; exact abs_le.mpr ⟨by linarith,by linarith⟩)
      (by rw [e2]; linarith) (near i₁ ⟨i₁,hi₁,by simp⟩) hk)
  · intro c k₁ hc hl hh hk₁
    obtain ⟨t1,t2⟩ := rng c hl hh
    exact ride (hX.link_at hsX (.inl rfl) hc
      (by rw [e1]; exact abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
      (by rw [e1]; linarith) hei (near k₁ hk₁))
  · intro p a c hp hl hh hs' _
    have hac : a ≤ c := hp.2.1 ▸ hp.2.2 ▸ hp.1.2.2.1
    obtain ⟨t1,t2⟩ := rng a hl (hac.trans hh)
    obtain ⟨t3,t4⟩ := rng c (hl.trans hac) hh
    exact hY.short_gain hsY (abs_le.mpr ⟨by linarith,by linarith⟩)
      (abs_le.mpr ⟨by linarith,by linarith⟩) hp (near _ ⟨_,hs',by simp⟩)

end TetrominoDeposition.Exchange
