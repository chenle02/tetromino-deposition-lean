/-
Le Chen. Proof of L:mix-meet, second part, on one sample: if some
contender misses an extreme winner over a long interval, then the winner is missed over one of
N fixed pieces of n panels each. Only the cost over these N pieces is used, not over every
piece. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Shells.Selected.ClusterRestrict
public import TetrominoDeposition.Shells.Diameter.SpecializeWide

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Meet

open Cell (AxisZ)
open Shells
open Shells.Selected
open Shells.Diameter

variable {X : AxisZ} {T a x y r v w W d h b : ℝ} {m n N : ℕ}
  {site : Fin m → ℤ} {offer : Fin m → ℝ} {right : Bool} {p q : History}

/-- Some contender costs more than d over the piece that starts at a. -/
def DearPiece (v T a l b d : ℝ) (site : Fin m → ℤ) (offer : Fin m → ℝ) (X : AxisZ) : Prop :=
  ∃ p, Contender (slab 0 T X) (Free site offer) b p ∧
    d < (p.restrict (before a) (after (a+l))).cost v

/-- A contender that avoids the winner over (x, y) misses it over a piece inside. -/
lemma restrict_miss (hcut : Cutting X) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : y ≤ T) (hl : x < a) (hu : a+n*r < y) (hn : 0 < n) (hr : 0 < r)
    (hp : Contender (slab 0 T X) (Free site offer) b p) (hq : Chosen T site offer right X q)
    (ha : ¬ ∃ c, time c ∈ Ioo x y ∧ p.MeetsAt q none c)
    (hc : (p.restrict (before a) (after (a+n*r))).cost v ≤ d)
    (hw : ¬ Wide 0 T b w (.free site) offer X) :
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
  have hon (c : Layer) (hc : IsLayer none c) (h : c ∈ Icc (before a) (after (a+n*r))) :
      p.On none c ∧ q.On none c :=
    ⟨(slab_on hp').mpr ⟨hc,h₁.trans h.1,h.2.trans h₃⟩,
      (slab_on hq').mpr ⟨hc,h₁.trans h.1,h.2.trans h₃⟩⟩
  have hl' := (hon (before a) (.inl rfl) ⟨le_rfl,h₂⟩).1
  have hu' := (hon (after (a+n*r)) (.inr (.inl rfl)) ⟨h₂,le_rfl⟩).1
  obtain ⟨hg,he⟩ := hcut.1 p none hp'.1 _ _ hl'.1 hu'.1 ⟨hl'.2.1,h₂,hu'.2.2⟩
  refine ⟨q,_,hq,hg,?_,hc,?_⟩
  · rintro c ⟨hmc,hqc,hc'⟩
    have hm := (slab_on (a := a) (T := n*r) hg).mp hmc
    rw [he c hm.2] at hc'
    exact ha ⟨c,Cluster.piece_time hl hu hm.2,(hon c hm.1 hm.2).1,hqc,hc'⟩
  · intro i
    have hi := Cluster.front_inside hr a i
    obtain ⟨hpi,hqi⟩ := hon _ (.inl rfl) hi
    rw [he _ hi]
    exact le_of_not_gt fun h =>
      hw ⟨_,p,q,hp,Rally.chosen_contender hq hb,hpi,hqi,h⟩

/-- Off the three exceptions, every contender meets both extreme winners in every interval of
length h. -/
lemma meets (hcut : Cutting X) (hb : 0 ≤ b)
    (hn : 0 < n) (hr : 0 < r) (hN : N*(n*r) = T) (hh : 4*(n*r) ≤ h) (hw : w ≤ W)
    (hcost : ∀ j < N, ¬ DearPiece v T (j*(n*r)) (n*r) b d site offer X)
    (hwide : ¬ Wide 0 T b w (.free site) offer X)
    (hmiss : ∀ j < N, ∀ right, ¬ Miss v T (j*(n*r)) r n W d site offer right X) :
    MeetsOften T h b site offer X := by
  intro p hp right q hq x y hx hy hxy
  by_contra ha
  obtain ⟨j,hj,hl,hu⟩ := Cluster.piece (mul_pos (Nat.cast_pos.mpr hn) hr) hN hh hx hy hxy
  exact hmiss j hj right (restrict_miss hcut hb hx hy hl hu hn hr hp hq ha
    (le_of_not_gt fun hc => hcost j hj ⟨p,hp,hc⟩)
    (fun h => hwide (specialize_wide le_rfl hw h)))

end TetrominoDeposition.Mix.Meet
