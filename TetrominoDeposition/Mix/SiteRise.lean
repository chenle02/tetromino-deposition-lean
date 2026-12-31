/-
Le Chen. Units B3 and B4 of plan (c): the near sites of one source after a change of the
clocks in a box. If the best total rises, every new winner passed the box; an old near site
stays near unless its path passed the box. The cut is above the box or below it. Book, Chapter
19, L:mix-count and L:mix-pair.
-/
module

public import TetrominoDeposition.Mix.SiteMove
public import TetrominoDeposition.Mix.SlabStepProof

@[expose] public section
noncomputable section

open Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good ring)

variable {d : ℝ} {n n' : Counts} {w w' : Noise} {a b r r₀ r₁ T : Time} {x x₀ y i : ℤ}
  {W h ρ C g κ H : ℝ}

/-- The site i at the cut r is on a path from the source y within h of its best. -/
def siteNear (d : ℝ) (n : Counts) (w : Noise) (T r : Time) (y : ℤ) (h : ℝ) (i : ℤ) : Prop :=
  ((pathRest d n w T y - h : ℝ) : WithBot ℝ) ≤
    pathBest d n w r T y i + (pathRest d n w r i : WithBot ℝ)

lemma siteNear.route (hn : good n) (hi : siteNear d n w T r y h i) :
    ∃ (c : List ℤ) (v : ℝ), NoiseRoute d n w r true T y c i v ∧
      pathRest d n w T y - h ≤ v + pathRest d n w r i := by
  obtain ⟨v,ev,hv⟩ := near_value hi
  rcases best_spec hn d w r T y i with ⟨e,-⟩ | ⟨c,q,k,e,-⟩
  · rw [e] at ev; exact (WithBot.bot_ne_coe ev).elim
  · rw [e] at ev
    exact ⟨c,q,k,by rw [WithBot.coe_injective ev]; exact hv⟩

lemma siteNear_of (hn : good n) {c : List ℤ} {v : ℝ} (k : NoiseRoute d n w r true T y c i v)
    (hv : pathRest d n w T y - h ≤ v + pathRest d n w r i) : siteNear d n w T r y h i := by
  refine le_trans ?_ (add_le_add_left (best_ge hn k) _)
  rw [← WithBot.coe_add]
  exact WithBot.coe_le_coe.2 hv

lemma siteNear.mono {h' : ℝ} (hh : h ≤ h') (hi : siteNear d n w T r y h i) :
    siteNear d n w T r y h' i :=
  le_trans (WithBot.coe_le_coe.2 (by linarith)) hi

/-- There is a winner. -/
lemma winner_exists (hn : good n) (d : ℝ) (w : Noise) (hr : r ≤ T) (y : ℤ) :
    ∃ i, siteNear d n w T r y 0 i := by
  obtain ⟨c,z,q,k,e⟩ := rest_cut_le (d := d) (w := w) hn hr y
  exact ⟨z,siteNear_of hn k (by linarith)⟩

/-- A near site at the cut r lies below a near site at an earlier cut. -/
lemma siteNear.up (hn : good n) (hr : r ≤ r₁) (hT : r₁ ≤ T) (hi : siteNear d n w T r y h i) :
    ∃ (x : ℤ) (c : List ℤ) (q : ℝ), NoiseRoute d n w r true r₁ x c i q ∧
      siteNear d n w T r₁ y h x := by
  obtain ⟨c,v,k,hv⟩ := hi.route hn
  obtain ⟨x,c₁,c₂,q₁,q₂,-,rfl,k₁,k₂⟩ := k.cut_at (s := r₁) hT hr
  refine ⟨x,c₂,q₂,k₂,siteNear_of hn k₁ ?_⟩
  have := layer_ge hn k₂ (show before true r r₁ from hr)
  rw [closed_rest d n w r i] at hv
  rw [closed_rest d n w r₁ x]
  linarith

section Pair

variable (hn : good n) (hn' : good n') (hw : ∀ i, IsCadlag (w i)) (hw' : ∀ i, IsCadlag (w' i))
  (S : SameOutside a b x₀ W n n' w w')

include hw hw' S

/-- Below the box the best continuations are the same. -/
lemma SameOutside.rest_low (hr : r ≤ a) (i : ℤ) : pathRest d n' w' r i = pathRest d n w r i := by
  rw [closed_rest, closed_rest]
  unfold layerBest
  congr 1
  ext q
  exact exists_congr fun c => exists_congr fun j =>
    ⟨S.low hw hw' (e := true) (zero_le (a := r)) hr,
      S.symm.low hw' hw (e := true) (zero_le (a := r)) hr⟩

include hn hn'

/-- **New winners, box below the cut.** If the best total rises, the old clocks lead from every new
winner to the box. -/
theorem SameOutside.winner_low (hab : a ≤ b) (hb : b ≤ r) (hr : r ≤ T)
    (up : pathRest d n w T y < pathRest d n' w' T y) (hi : siteNear d n' w' T r y 0 i) :
    ∃ (s : Time) (z : ℤ) (c : List ℤ) (q : ℝ), a ≤ s ∧ s ≤ b ∧ |(z:ℝ) - x₀| ≤ W + 1 ∧
      NoiseRoute d n w s true r i c z q := by
  obtain ⟨c,v,k,hv⟩ := hi.route hn'
  obtain ⟨c',j,k'⟩ := (layer_spec hn' d w' true r i).1
  rcases S.first hw hw' (zero_le (a := b)) hb hab k' with old | ⟨s,z,c₁,q₁,h1,h2,-,h3,h4,-⟩
  · have h1 := layer_ge hn (S.high hw hw' (e := true) hr hb k) (show before true r T from hr)
    have h2 := (layer_spec hn d w true r i).2 _ _ _ old
    simp only [closed_rest] at up hv
    linarith
  · exact ⟨s,z,c₁,q₁,h1,h2,h3,h4⟩

/-- **New winners, box above the cut.** -/
theorem SameOutside.winner_high (hab : a ≤ b) (hr : r ≤ a) (hT : b ≤ T)
    (up : pathRest d n w T y < pathRest d n' w' T y) (hi : siteNear d n' w' T r y 0 i) :
    ∃ (s : Time) (f : Bool) (z : ℤ) (c : List ℤ) (q : ℝ), a ≤ s ∧ s ≤ b ∧ before f r s ∧
      |(z:ℝ) - x₀| ≤ W + 1 ∧ NoiseRoute d n w r f s z c i q := by
  obtain ⟨c,v,k,hv⟩ := hi.route hn'
  rcases S.last hw hw' hr hab hT k with old | ⟨s,f,z,c₁,q₁,h1,h2,h3,h4,h5,-⟩
  · have h1 := layer_ge hn old (show before true r T from hr.trans (hab.trans hT))
    rw [S.rest_low hw hw' hr] at hv
    simp only [closed_rest] at up hv
    linarith
  · exact ⟨s,f,z,c₁,q₁,h1,h2,h3,h4,h5⟩

omit hn

/-- **Old sites, box below the cut.** The best continuation from a site does not fall, or the old
clocks lead from the site to the box. -/
theorem SameOutside.keep_low (hn : good n) (hab : a ≤ b) (hb : b ≤ r) (i : ℤ) :
    pathRest d n w r i ≤ pathRest d n' w' r i ∨
      ∃ (s : Time) (z : ℤ) (c : List ℤ) (q : ℝ), a ≤ s ∧ s ≤ b ∧ |(z:ℝ) - x₀| ≤ W + 1 ∧
        NoiseRoute d n w s true r i c z q := by
  obtain ⟨c',j,k'⟩ := (layer_spec hn d w true r i).1
  rcases S.symm.first hw' hw (zero_le (a := b)) hb hab k' with new | ⟨s,z,c₁,q₁,h1,h2,-,h3,-,h4,-⟩
  · left
    rw [closed_rest, closed_rest]
    exact (layer_spec hn' d w' true r i).2 _ _ _ new
  · exact Or.inr ⟨s,z,c₁,q₁,h1,h2,h3,h4⟩

/-- **Old sites, box above the cut.** An old near site is near at the allowance that covers the rise
of the best total, or the old clocks lead from the box to it. -/
theorem SameOutside.keep_high (hn : good n) (hab : a ≤ b) (hr : r ≤ a) (hT : b ≤ T) {h' : ℝ}
    (hh : pathRest d n' w' T y + h ≤ pathRest d n w T y + h') (hi : siteNear d n w T r y h i) :
    siteNear d n' w' T r y h' i ∨
      ∃ (s : Time) (f : Bool) (z : ℤ) (c : List ℤ) (q : ℝ), a ≤ s ∧ s ≤ b ∧ before f r s ∧
        |(z:ℝ) - x₀| ≤ W + 1 ∧ NoiseRoute d n w r f s z c i q := by
  obtain ⟨c,v,k,hv⟩ := hi.route hn
  rcases S.symm.last hw' hw hr hab hT k with new | ⟨s,f,z,c₁,q₁,h1,h2,h3,h4,-,h5⟩
  · left
    refine siteNear_of hn' new ?_
    rw [S.rest_low hw hw' hr]
    linarith
  · exact Or.inr ⟨s,f,z,c₁,q₁,h1,h2,h3,h4,h5⟩

/-- **The rise.** A gain δ of the best continuation from a near site above the box raises the best
total by δ less the allowance. -/
theorem SameOutside.rise {δ : ℝ} (hn : good n) (hb : b ≤ r₁) (hT : r₁ ≤ T)
    (hx : siteNear d n w T r₁ y h x) (gain : pathRest d n w r₁ x + δ ≤ pathRest d n' w' r₁ x) :
    pathRest d n w T y - h + δ ≤ pathRest d n' w' T y := by
  obtain ⟨c,v,k,hv⟩ := hx.route hn
  have h1 := layer_ge hn' (S.symm.high hw' hw (e := true) hT hb k) (show before true r₁ T from hT)
  rw [← closed_rest, ← closed_rest] at h1
  linarith

end Pair

/-- The best total of one source rises by at most the level of the exclusion and the loss. -/
lemma SlabPair.rest_le (P : SlabPair d n n' w w' a b x₀ ρ W h C g κ) (hH : 0 ≤ H) (hab : a ≤ b)
    (hbT : b ≤ T) (one : ∀ s e t x c y q, ¬ HighPiece d n' w' a b x₀ W g H s e t x c y q)
    (y : ℤ) : pathRest d n' w' T y ≤ pathRest d n w T y + H + slabLoss W h C g κ := by
  rw [closed_rest, closed_rest]
  obtain ⟨c,i,k⟩ := (layer_spec P.new d w' true T y).1
  rcases P.whole hH (zero_le (a := a)) hab hbT k with low | ⟨s,e,t,x',c',z,q,hp,-⟩
  · rwa [layer_zero P.old, add_zero] at low
  · exact (one _ _ _ _ _ _ _ hp).elim

end TetrominoDeposition.Mix
