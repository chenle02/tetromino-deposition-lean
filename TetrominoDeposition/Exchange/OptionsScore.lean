/-
Le Chen. The bridged path is a near-maximal path of the new system. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsReplace
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Count

variable {X Y : AxisZ} {v N lo hi m m' D e g l r : ℝ} {F : Set ℤ} {f : Rewards} {j : Bool}
  {x y : Layer} {i k : ℤ}

/-- The new maximum exceeds the value of the two outer pieces by a bounded amount. -/
theorem Outer.max_le (o : Outer v N X f j x y i k l r) (hx : Cutting X) (hy : Cutting Y)
    (hag : AgreeOff lo hi F X Y) (h0 : 0 ≤ lo) (hab : lo ≤ hi) (hN : hi ≤ N)
    (hm : Maximum (whole N X) (price f j) ↑m) (hm' : Maximum (whole N Y) (price f j) ↑m')
    (hD : m - (l + r + v*N) ≤ D) (hD0 : 0 ≤ D) (he0 : 0 ≤ e) (hg0 : 0 ≤ g)
    (hin : ∀ a i₁, IsLayer none a → before lo ≤ a → a ≤ after hi → i₁ ∈ F →
      ∃ q, Ride v X a y i₁ k (-e) q)
    (hout : ∀ c (k₁ : ℤ), IsLayer none c → before lo ≤ c → c ≤ after hi →
      (∃ i ∈ F, |(k₁:ℝ)-i| ≤ 1) → ∃ q, Ride v X x c i k₁ (-e) q)
    (hmid : ∀ (p : History) (a c : Layer), p.Across Y none a c → before lo ≤ a → c ≤ after hi →
      p.start ∈ F → (∃ i ∈ F, |(p.finish:ℝ)-i| ≤ 1) → p.centered v ≤ g) :
    m' ≤ l + r + v*N + (2*D + 2*e + g) := by
  obtain ⟨p,hp⟩ : ∃ p, Contender (whole N Y) (price f j) 0 p := by
    obtain ⟨p,hp⟩ := (Diameter.maximum_iff.mp hm').1
    exact ⟨p,(Diameter.contender_at hm').mpr ⟨m',hp,(sub_self m').le⟩⟩
  obtain ⟨hw,s,t,hs,ht,hl⟩ := charge_of_contender hm' hp v
  have h := o.new_le hx hy hag h0 hab hN hm hin hout hmid hw hs ht
  rcases le_max_iff.mp h with h | h <;> linarith

/-- The clause `score` of a bridge, for outer pieces of the new system and a new
middle piece of loss at most e. -/
theorem Outer.score (o : Outer v N Y f j x y i k l r)
    (hm' : Maximum (whole N Y) (price f j) ↑m') {G c : ℝ}
    (hG : m' ≤ l + r + v*N + G) (hc : G + e ≤ c) {M : History} (hM : -e ≤ M.centered v) :
    ∃ L R : History, (L.Across Y none (before 0) x ∧ L.finish = i) ∧
      (R.Across Y none y (after N) ∧ R.start = k) ∧
      ∃ s t m : ℝ, (f j).1 L.start = ↑s ∧ (f j).2 R.finish = ↑t ∧
        Maximum (whole N Y) (price f j) ↑m ∧
        m - (s + t + (L.centered v + M.centered v + R.centered v) + v*N) ≤ c := by
  obtain ⟨i₀,s,d,L,hs,hL,hl⟩ := o.left
  obtain ⟨k₀,t,d',R,ht,hR,hr⟩ := o.right
  refine ⟨L,R,⟨hL.path,hL.finish⟩,⟨hR.path,hR.start⟩,s,t,m',
    hL.start.symm ▸ hs,hR.finish.symm ▸ ht,hm',?_⟩
  have h1 := hL.gain
  have h2 := hR.gain
  linarith

end TetrominoDeposition.Exchange
