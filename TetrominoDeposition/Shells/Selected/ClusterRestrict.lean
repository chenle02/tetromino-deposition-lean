/-
Le Chen. Transfer disjointness and the site and cost tests to one piece. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.ClusterPiece
public import TetrominoDeposition.Shells.Selected.RallyOffers
public import TetrominoDeposition.Shells.Diameter.WideProbe

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Cluster

variable {X : AxisZ} {T s A a x y r v w d : ℝ} {m n : ℕ} {S : Scales}
  {site : Fin m → ℤ} {offer : Fin m → ℝ} {right : Bool} {p q : History}

lemma restrict_miss (hcut : Cutting X) (hB : 0 ≤ S.B s)
    (hx : 0 ≤ x) (hy : y ≤ T) (hl : x < a) (hu : a+n*r < y)
    (hn : 0 < n) (hr : 0 < r) (hs : s ≤ n*r) (hd : A*S.B (n*r) ≤ d)
    (hp : Contender (slab 0 T X) (Free site offer) (S.B s) p)
    (hq : Chosen T site offer right X q)
    (ha : ¬ ∃ c, time c ∈ Ioo x y ∧ p.MeetsAt q none c)
    (hc : RangeCost S v s A p)
    (hw : ¬ Wide 0 T (S.B s) w (.free site) offer X) :
    Miss v T a r n w d site offer right X := by
  have hp' := contender_slab hp
  have hq' := Rally.chosen_slab hq
  have ht : 0 < n*r := mul_pos (Nat.cast_pos.mpr hn) hr
  have h₁ : before 0 ≤ before a := Prod.Lex.le_iff.mpr (.inl (hx.trans_lt hl))
  have h₂ : before a ≤ after (a+n*r) :=
    Prod.Lex.le_iff.mpr (.inl (lt_add_of_pos_right a ht))
  have h₃ : after (a+n*r) ≤ after (0+T) := by
    rw [zero_add]
    exact Prod.Lex.le_iff.mpr (.inl (hu.trans_le hy))
  have hon (b : Layer) (hb : IsLayer none b) (h : b ∈ Icc (before a) (after (a+n*r))) :
      p.On none b ∧ q.On none b :=
    ⟨(slab_on hp').mpr ⟨hb,h₁.trans h.1,h.2.trans h₃⟩,
      (slab_on hq').mpr ⟨hb,h₁.trans h.1,h.2.trans h₃⟩⟩
  have hl' := (hon (before a) (.inl rfl) ⟨le_rfl,h₂⟩).1
  have hu' := (hon (after (a+n*r)) (.inr (.inl rfl)) ⟨h₂,le_rfl⟩).1
  obtain ⟨hg,he⟩ := hcut.1 p none hp'.1 _ _ hl'.1 hu'.1 ⟨hl'.2.1,h₂,hu'.2.2⟩
  refine ⟨q,_,hq,hg,?_,?_,?_⟩
  · rintro c ⟨hmc,hqc,hc'⟩
    have hm := (slab_on (a := a) (T := n*r) hg).mp hmc
    rw [he c hm.2] at hc'
    exact ha ⟨c,piece_time hl hu hm.2,(hon c hm.1 hm.2).1,hqc,hc'⟩
  · have h := hc _ _ hl' hu' h₂
    dsimp only [time,before,after,ofLex_toLex] at h
    rw [add_sub_cancel_left] at h
    exact (le_abs_self _).trans ((h hs).1.trans hd)
  · intro i
    have hi := front_inside hr a i
    obtain ⟨hpi,hqi⟩ := hon _ (.inl rfl) hi
    rw [he _ hi]
    exact le_of_not_gt fun h =>
      hw ⟨_,p,q,hp,Rally.chosen_contender hq hB,hpi,hqi,h⟩

end Cluster

end TetrominoDeposition.Shells.Selected
