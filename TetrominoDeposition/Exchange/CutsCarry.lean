/-
Le Chen. Count moments. Paths, costs and competing scores under a translation in time and
space, and the list with one offer at each site. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.PathShift
public import TetrominoDeposition.Shells.Interior.SpatialValid
public import TetrominoDeposition.Shells.Count.Problems
public import TetrominoDeposition.Shells.Diameter.Prices

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Moments

open Shells
open Shells.Interior (shiftPath shiftDecision shift_across shift_launch shift_site shift_reward)
open Cell (AxisZ)

variable {X Y : AxisZ} {s v β : ℝ} {d : ℤ} {a b c : Layer} {p : History}

/-- The launches of Y are those of X, seen from the origin (-s,d). -/
def Rel (s : ℝ) (d : ℤ) (X Y : AxisZ) : Prop :=
  ∀ t i e, Launch Y (t+s) (i,e) ↔ Launch X t (i+d,e)

lemma Rel.symm (h : Rel s d X Y) : Rel (-s) (-d) Y X := by
  intro t i e
  have := h (t+-s) (i+-d) e
  rw [neg_add_cancel_right,neg_add_cancel_right] at this
  exact this.symm

def carry (s : ℝ) (d : ℤ) (p : History) : History := movePath s (shiftPath d p)

lemma carry_across (h : Rel s d X Y) (hp : p.Across X none a b) :
    (carry s d p).Across Y none (moveLayer s a) (moveLayer s b) :=
  movePath_across ((shift_across d).mpr hp) fun t i e _ _ => (h t i e).trans (shift_launch d i t e).symm

lemma carry_site (c : Layer) : (carry s d p).site (moveLayer s c) = p.site c - d :=
  (movePath_site c).trans (shift_site d p c)

lemma carry_reward : (carry s d p).reward = p.reward := movePath_reward.trans (shift_reward d p)

lemma time_move : time (moveLayer s c) = time c + s := rfl

lemma carry_restrict (a b : Layer) :
    (carry s d p).restrict (moveLayer s a) (moveLayer s b) = carry s d (p.restrict a b) := by
  rw [carry,movePath_restrict]
  unfold carry
  congr 1
  unfold History.restrict
  rw [shift_site]
  simp only [shiftPath,List.filter_map]
  rfl

lemma carry_cost : (carry s d p).cost v = p.cost v := by
  have : (carry s d p).duration = p.duration := by
    change time (moveLayer s p.last) - time (moveLayer s p.first) = _
    rw [time_move,time_move,History.duration]
    ring
  rw [History.cost,History.cost,carry_reward,this]

lemma carry_on (h : p.On none c) : (carry s d p).On none (moveLayer s c) :=
  ⟨moveLayer_isLayer h.1,moveLayer_le.mpr h.2.1,moveLayer_le.mpr h.2.2⟩

lemma carry_of_on (h : (carry s d p).On none c) :
    ∃ c', p.On none c' ∧ moveLayer s c' = c := by
  refine ⟨moveLayer (-s) c,⟨moveLayer_isLayer h.1,?_,?_⟩,moveLayer_neg'⟩
  · rw [← moveLayer_le (s := s),moveLayer_neg']; exact h.2.1
  · rw [← moveLayer_le (s := s),moveLayer_neg']; exact h.2.2

lemma carry_back : carry s d (carry (-s) (-d) p) = p := by
  have h : ∀ u : Decision,
      moveStep s (shiftDecision d (moveStep (-s) (shiftDecision (-d) u))) = u := by
    rintro ⟨u,_|z,m⟩ <;> simp [moveStep,shiftDecision,moveLayer_neg']
  simp only [carry,movePath,shiftPath,moveLayer_neg',List.map_map]
  have : moveStep s ∘ shiftDecision d ∘ moveStep (-s) ∘ shiftDecision (-d) = id := funext h
  simp only [this,List.map_id]
  congr 1
  omega

lemma carry_endpoints {i y : ℤ} (h : Rel s d X Y) (hp : Endpoints X none a b i y p) :
    Endpoints Y none (moveLayer s a) (moveLayer s b) (i-d) (y-d) (carry s d p) := by
  obtain ⟨h1,rfl,rfl⟩ := hp
  exact ⟨carry_across h h1,rfl,carry_site _⟩

section Scores

variable {m : ℕ} {site : Fin m → ℤ} {offer : Fin m → ℝ} {u : ℝ}

lemma carry_scores (h : Rel s d X Y)
    (hp : Scores (fun p => p.Across X none a b) (Free site offer) p u) :
    Scores (fun p => p.Across Y none (moveLayer s a) (moveLayer s b))
      (Free (fun k => site k - d) offer) (carry s d p) u := by
  obtain ⟨h1,r,⟨r1,r2,⟨k,hk,hr⟩,h2,h3⟩,rfl⟩ := hp
  refine ⟨carry_across h h1,r,⟨r1,r2,⟨k,?_,hr⟩,h2,h3⟩,by rw [carry_reward]⟩
  change site k - d = p.start - d
  rw [hk]

lemma carry_maximum (h : Rel s d X Y)
    (hm : Maximum (fun p => p.Across X none a b) (Free site offer) ↑u) :
    Maximum (fun p => p.Across Y none (moveLayer s a) (moveLayer s b))
      (Free (fun k => site k - d) offer) ↑u := by
  obtain ⟨⟨q,hq⟩,hu⟩ := Diameter.maximum_iff.mp hm
  refine Diameter.maximum_iff.mpr ⟨⟨_,carry_scores h hq⟩,fun q r hr => ?_⟩
  have := carry_scores h.symm hr
  rw [moveLayer_neg,moveLayer_neg] at this
  simp only [sub_neg_eq_add,sub_add_cancel] at this
  exact hu _ _ this

lemma carry_contender (h : Rel s d X Y)
    (hp : Contender (fun p => p.Across X none a b) (Free site offer) β p) :
    Contender (fun p => p.Across Y none (moveLayer s a) (moveLayer s b))
      (Free (fun k => site k - d) offer) β (carry s d p) := by
  obtain ⟨_,⟨_,_,h1,h2,rfl⟩,h3⟩ := hp
  exact ⟨_,⟨_,_,carry_maximum h h1,carry_scores h h2,rfl⟩,h3⟩

end Scores

lemma contender_mono {A : History → Prop} {f : Price} {β' : ℝ} (h : β ≤ β')
    (hp : Contender A f β p) : Contender A f β' p := by
  obtain ⟨x,h1,h2⟩ := hp
  exact ⟨x,h1,h2.trans h⟩

/-! ### One offer at each site -/

/-- The best offer of a list at a site. -/
def top {m : ℕ} (site : Fin m → ℤ) (offer : Fin m → ℝ) (i : ℤ) : WithBot ℝ :=
  (Finset.univ.filter fun k => site k = i).sup fun k => (offer k : WithBot ℝ)

section Top

variable {m : ℕ} {site : Fin m → ℤ} {offer : Fin m → ℝ} {A : History → Prop} {u : ℝ}

lemma top_spec {i : ℤ} {x : ℝ} (h : top site offer i = ↑x) : ∃ k, site k = i ∧ offer k = x := by
  have hn : (Finset.univ.filter fun k => site k = i).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    rw [top,hn,Finset.sup_empty] at h
    exact WithBot.bot_ne_coe h
  obtain ⟨k,hk,he⟩ := Finset.exists_mem_eq_sup _ hn fun k => (offer k : WithBot ℝ)
  exact ⟨k,(Finset.mem_filter.mp hk).2,WithBot.coe_injective (he.symm.trans h)⟩

lemma top_ge (k : Fin m) : ∃ x : ℝ, top site offer (site k) = ↑x ∧ offer k ≤ x := by
  have h : (offer k : WithBot ℝ) ≤ top site offer (site k) :=
    Finset.le_sup (f := fun k => (offer k : WithBot ℝ)) (Finset.mem_filter.mpr ⟨Finset.mem_univ k,rfl⟩)
  obtain ⟨x,hx⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_le_ne_bot WithBot.coe_ne_bot h)
  exact ⟨x,hx.symm,WithBot.coe_le_coe.mp (hx ▸ h)⟩

lemma top_scores (h : Scores A (Faces (top site offer) fun _ => ↑(0:ℝ)) p u) :
    Scores A (Free site offer) p u := by
  obtain ⟨h1,r,⟨r1,r2,h2,h3,h4⟩,rfl⟩ := h
  exact ⟨h1,r,⟨r1,r2,top_spec h2,h3,h4⟩,rfl⟩

lemma scores_top (h : Scores A (Free site offer) p u) :
    ∃ u' ≥ u, Scores A (Faces (top site offer) fun _ => ↑(0:ℝ)) p u' := by
  obtain ⟨h1,r,⟨r1,r2,⟨k,hk,rfl⟩,h3,rfl⟩,rfl⟩ := h
  obtain ⟨x,hx,hle⟩ := top_ge (site := site) (offer := offer) k
  exact ⟨x+r2+p.reward,by linarith,h1,_,⟨x,r2,hk ▸ hx,h3,rfl⟩,rfl⟩

lemma maximum_top : Maximum A (Faces (top site offer) fun _ => ↑(0:ℝ)) ↑u ↔
    Maximum A (Free site offer) ↑u := by
  rw [Diameter.maximum_iff,Diameter.maximum_iff]
  constructor
  · rintro ⟨⟨q,hq⟩,hu⟩
    refine ⟨⟨q,top_scores hq⟩,fun q' r hr => ?_⟩
    obtain ⟨r',h1,h2⟩ := scores_top hr
    exact h1.le.trans (hu _ _ h2)
  · rintro ⟨⟨q,hq⟩,hu⟩
    obtain ⟨u',h1,h2⟩ := scores_top hq
    have : u' = u := le_antisymm (hu _ _ (top_scores h2)) h1
    exact ⟨⟨q,this ▸ h2⟩,fun q' r hr => hu _ _ (top_scores hr)⟩

lemma contender_top : Contender A (Faces (top site offer) fun _ => ↑(0:ℝ)) β p ↔
    Contender A (Free site offer) β p := by
  constructor
  · rintro ⟨_,⟨_,_,h1,h2,rfl⟩,h3⟩
    exact ⟨_,⟨_,_,maximum_top.mp h1,top_scores h2,rfl⟩,h3⟩
  · rintro ⟨_,⟨_,_,h1,h2,rfl⟩,h3⟩
    obtain ⟨u',h4,h5⟩ := scores_top h2
    exact ⟨_,⟨_,_,maximum_top.mpr h1,h5,rfl⟩,by linarith⟩

end Top

end TetrominoDeposition.Exchange.Moments
