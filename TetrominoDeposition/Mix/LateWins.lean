/-
Le Chen. One good change on the best continuation from a near site i that
is far from the change of colour. The contact stays, with a larger allowance, and all winners
of one of the two sources are close to i. Book, Chapter 19, L:mix-pair, the far sites.
-/
module

public import TetrominoDeposition.Mix.SiteField
public import TetrominoDeposition.Mix.TouchWins

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell.Competition (sitesIn mem_sitesIn)

universe v
variable {S : Type v} [MeasurableSpace S] {X : Diagram S}

/-- The sites from which the displacement test holds, all of them around i. -/
def CalmAround (R : ℝ) (A B : Time) (i : ℤ) (M : ℝ) (n : Counts) (w : Noise) : Prop :=
  ∀ z : ℤ, |(z:ℝ) - i| ≤ M → RedrawTest R A B {z} n w

lemma CalmAround.back {R M D d : ℝ} {A B s u : Time} {i x z : ℤ} {n : Counts} {w : Noise}
    {e : Bool} {c : List ℤ} {q : ℝ} (h : CalmAround R A B i M n w) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hR : 0 ≤ R) (hM : D + 30 * R + 1 ≤ M) (hz : |(z:ℝ) - i| ≤ D) (hs : A ≤ s) (hu : u ≤ B)
    (hb : before e s u) (k : NoiseRoute d n w s e u x c z q) : |(x:ℝ) - i| ≤ D + 30 * R := by
  have t : RedrawTest R A B (sitesIn i M) n w := fun v hv =>
    h v ((mem_sitesIn).1 hv) v (Finset.mem_singleton_self v)
  exact t.back hd hd1 hR (fun v hv => (mem_sitesIn).2 (hv.trans hM)) hz hs hu hb k

/-- **One change at a far near site.** -/
theorem late_wins {T r r₀ a b : Time} {m : ℕ} {p : ℝ} {R h β W : ℝ} {x₀ i : ℤ}
    {n n' : Counts} {w w' : Noise} {d g : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hab : a ≤ b) (hb : b ≤ r₀) (hr : r₀ ≤ r) (hrT : r ≤ T) (hh : 1 ≤ h)
    (hβ : 10^10 * h ≤ β) (hβ' : β ≤ 2 * 10^10 * h) (hW0 : 0 ≤ W) (hW : W + 1 ≤ h) (hhR : h ≤ R)
    (hβR : β / 10^5 ≤ R) (hg : 0 ≤ g) (hR : (r:ℝ) - R ≤ a)
    (old : good n ∧ ∀ i, IsCadlag (w i)) (new : good n' ∧ ∀ i, IsCadlag (w' i))
    (same : SameOutside a b x₀ W n n' w w')
    (slab : GoodSlab d n w a b x₀ R W h 100 g (β / (10^5 * (g + 500))))
    (path : OldPath d n w a b r₀ r x₀ i g (300 * h) (β / 10^5))
    (change : GoodChange d n' w' a b x₀ W g β (3*β) (0.995*β))
    (hx : |(x₀:ℝ) - i| ≤ 100 * R) (calm : CalmAround R (r - R.toNNReal) r i (132 * R) n w)
    (contact : PathContact d n w T r m p h) (hi : pathNear d n w T r m p h i)
    (far : 132 * R < |(pathCut d n w T r m p : ℝ) - i|) :
    pathCut d n' w' T r m p = pathCut d n w T r m p ∧
      PathContact d n' w' T r m p (7 * 10^10 * h) ∧
      ((∀ z, siteNear d n' w' T r 0 0 z → |(z:ℝ) - i| ≤ 131 * R) ∨
        ∀ z, siteNear d n' w' T r m 0 z → |(z:ℝ) - i| ≤ 131 * R) := by
  obtain ⟨n1,n2⟩ := touch_room hh hβ hW hg
  have hR0 : 0 ≤ R := by linarith
  have hβ0 : 0 < β := by linarith
  have hbr : b ≤ r := hb.trans hr
  have hbT : b ≤ T := hbr.trans hrT
  have P : SlabPair d n n' w w' a b x₀ R W h 100 g (β / (10^5 * (g + 500))) :=
    ⟨hd,hd1,old.1,new.1,old.2,new.2,hW0,hW.trans hhR,by linarith,by norm_num,hg,by positivity,
      same,slab⟩
  have low : r - R.toNNReal ≤ a := by
    rw [tsub_le_iff_right, ← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hR0]
    linarith
  -- a site from which the old clocks lead to the box is close to i
  have close : ∀ j : ℤ, (∃ (s : Time) (z : ℤ) (c : List ℤ) (q : ℝ), a ≤ s ∧ s ≤ b ∧
      |(z:ℝ) - x₀| ≤ W + 1 ∧ NoiseRoute d n w s true r j c z q) → |(j:ℝ) - i| ≤ 131 * R := by
    rintro j ⟨s,z,c,q,h1,h2,h3,h4⟩
    have hz : |(z:ℝ) - i| ≤ 101 * R := by
      calc |(z:ℝ) - i| = |((z:ℝ) - x₀) + (x₀ - i)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    have := calm.back hd hd1 hR0 (D := 101 * R) (by linarith) hz (low.trans h1) le_rfl
      (show before true s r from h2.trans hbr) h4
    linarith
  -- the best total rises
  have gain := P.raise hab hb hr hβR path change (Or.inl rfl)
  obtain ⟨v,ev,hv⟩ := near_value hi
  have ev' : pathJoint d n' w' T r m p i = v := by
    rw [← ev]
    unfold pathJoint
    rw [P.best_high hbr hrT, P.best_high hbr hrT]
  have up := joint_le new.1 hrT ev'
  change pathTop d n w T m p - h ≤ _ at hv
  have top := P.top_le (H := 3*β) (by linarith) hab hbT change.one m p
  refine ⟨P.cut_high hbr hrT m p,?_,?_⟩
  · -- the contact stays
    have keep : ∀ j : ℤ, 131 * R < |(j:ℝ) - i| → pathNear d n w T r m p h j →
        pathNear d n' w' T r m p (7 * 10^10 * h) j := by
      intro j hj hn
      obtain ⟨u,eu,hu⟩ := near_value hn
      have eu' : pathJoint d n' w' T r m p j = u := by
        rw [← eu]
        unfold pathJoint
        rw [P.best_high hbr hrT, P.best_high hbr hrT]
      change pathTop d n w T m p - h ≤ _ at hu
      rcases same.keep_low new.1 old.2 new.2 old.1 hab hbr j with k | k
      · change ((pathTop d n' w' T m p - _ : ℝ) : WithBot ℝ) ≤ _
        rw [eu', ← WithBot.coe_add]
        exact WithBot.coe_le_coe.2 (by linarith)
      · exact absurd (close j k) (not_le.2 hj)
    unfold PathContact
    rw [P.cut_high hbr hrT]
    refine ⟨keep _ (by linarith) contact.1,keep _ ?_ contact.2⟩
    have h1 : |(pathCut d n w T r m p : ℝ) - i| ≤
        |((pathCut d n w T r m p + 1 : ℤ):ℝ) - i| + 1 := by
      calc |(pathCut d n w T r m p : ℝ) - i|
          = |(((pathCut d n w T r m p + 1 : ℤ):ℝ) - i) - 1| := by push_cast; ring_nf
        _ ≤ _ := (abs_sub _ _).trans (by rw [abs_one])
    linarith
  · -- the winners of the source with the new best total
    have t0 : pathRest d n w T 0 ≤ pathTop d n w T m p := le_max_left _ _
    have t1 : p + pathRest d n w T m ≤ pathTop d n w T m p := le_max_right _ _
    have win : ∀ y : ℤ, pathRest d n w T y < pathRest d n' w' T y →
        ∀ z, siteNear d n' w' T r y 0 z → |(z:ℝ) - i| ≤ 131 * R := fun y hy z hz =>
      close z (same.winner_low old.1 new.1 old.2 new.2 hab hbr hrT hy hz)
    rcases max_choice (pathRest d n' w' T 0) (p + pathRest d n' w' T m) with e | e
    · refine Or.inl (win 0 ?_)
      have e' : pathTop d n' w' T m p = pathRest d n' w' T 0 := e
      linarith
    · refine Or.inr (win m ?_)
      have e' : pathTop d n' w' T m p = p + pathRest d n' w' T m := e
      linarith

end TetrominoDeposition.Mix
