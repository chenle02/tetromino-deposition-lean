/-
Le Chen. The maxima of the price family as rewards of histories. Book, Chapter 16. The
paired single offer is a list with one entry, so each fact is proved once.
-/
module

public import TetrominoDeposition.Exchange.PathShift
public import TetrominoDeposition.Exchange.WitnessTarget
public import TetrominoDeposition.Cell.PassageValue

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Exchange

open Shells PriceSample
open Graphical (Counts good Time)

variable {n : Counts} {b : Cell.Bits} {s t r hor : Time} {i x y : ℤ} {p : History}
  {l : Ordered.Offers}

/-- The axis read by the price family. -/
def pastAxis (n : Counts) (b : Cell.Bits) : Cell.AxisZ := (0,Cell.storeField (Cell.fieldOf n b))

lemma past_regular (hn : good n) (b : Cell.Bits) : RegularAxis (pastAxis n b) := by
  refine ⟨fun _ _ => 0,n,b,b,?_,hn.1,?_⟩
  · intro a
    have hz : ∀ u : Time, leftLim (fun _ : Time => (0:ℕ)) u = 0 := fun u =>
      (monotone_const.leftLim_le le_rfl).antisymm (Nat.zero_le _)
    exact ⟨rfl,monotone_const,continuous_const.isCadlag,by simp [Graphical.ring,hz],
      fun u hu => absurd hu.2 (by simp [hz])⟩
  · refine Prod.ext ?_ rfl
    funext q u
    simp [pastAxis,Cell.storeField,Cell.fieldOf,Cell.stream,Cell.splitAt,Cell.splitCount,Cell.hits]

lemma pval_best (hn : good n) (b : Cell.Bits) (h : s ≤ t) (x i : ℤ) :
    Best (History.reward '' {p | Endpoints (pastAxis n b) none (before (-(t:ℝ)))
      (before (-(s:ℝ))) i x p}) (Cell.passage n (Cell.marks b) s t x i) :=
  (Shells.passageAgreement n hn b 0 s t h i).2 x

lemma reward_le_pval (hn : good n) (h : s ≤ t)
    (hp : Endpoints (pastAxis n b) none (before (-(t:ℝ))) (before (-(s:ℝ))) i x p) :
    ((p.reward:ℝ):WithBot ℝ) ≤ pval n b s t x i := by
  rcases pval_best hn b h x i with ⟨he,_⟩ | ⟨m,hm,he⟩
  · exact absurd (mem_image_of_mem _ hp) (he ▸ notMem_empty _)
  · unfold pval
    rw [he]
    have hle : (p.reward:ℝ) ≤ (m:ℝ) := Int.cast_le.mpr (hm.2 (mem_image_of_mem _ hp))
    exact WithBot.coe_le_coe.mpr hle

lemma pval_attained (hn : good n) (h : s ≤ t) (hb : pval n b s t x i ≠ ⊥) :
    ∃ p, Endpoints (pastAxis n b) none (before (-(t:ℝ))) (before (-(s:ℝ))) i x p ∧
      pval n b s t x i = ((p.reward:ℝ):WithBot ℝ) := by
  rcases pval_best hn b h x i with ⟨_,he⟩ | ⟨m,⟨⟨p,hp,hr⟩,_⟩,he⟩
  · exact absurd (by unfold pval; rw [he]; rfl) hb
  · exact ⟨p,hp,by unfold pval; rw [he,hr]; rfl⟩

lemma pval_finite (hn : good n) (h : s ≤ t) (i : ℤ) :
    (range fun x => pval n b s t x i).Finite := by
  refine (((Cell.starts_finite (b := Cell.marks b) (y := i) hn h).image
    fun x => pval n b s t x i).insert ⊥).subset ?_
  rintro _ ⟨x,rfl⟩
  by_cases hb : Cell.passage n (Cell.marks b) s t x i = ⊥
  · exact .inl (by simp only [pval]; rw [hb]; rfl)
  · exact .inr ⟨x,hb,rfl⟩

lemma pval_le_sMax (hn : good n) (x i : ℤ) : pval n b 0 hor x i ≤ sMax n b hor i :=
  le_csSup (pval_finite (s := 0) hn bot_le i).bddAbove (mem_range_self x)

lemma sMax_attained (hn : good n) (i : ℤ) : ∃ x, sMax n b hor i = pval n b 0 hor x i := by
  obtain ⟨x,hx⟩ := (range_nonempty _).csSup_mem (pval_finite (b := b) (s := 0) (t := hor) hn bot_le i)
  exact ⟨x,hx.symm⟩

/-- The single offer as a list. -/
def single (l : Ordered.Offers) : Ordered.Offers := ⟨1,one_pos,fun _ => l.j,fun _ => 0,l.j⟩

lemma single_dA : dA n b r hor (single l) y = dJ n b r hor l y := by
  have : Unique (Fin (single l).size) := inferInstanceAs (Unique (Fin 1))
  rw [dA,Finset.univ_unique,Finset.sup_singleton]
  exact zero_add _

lemma single_mABot : mABot n b hor (single l) = mJBot n b hor l := by
  have : Unique (Fin (single l).size) := inferInstanceAs (Unique (Fin 1))
  rw [mABot,Finset.univ_unique,Finset.sup_singleton]
  exact zero_add _

lemma single_mAVal : mAVal n b hor (single l) = mJVal n b hor l := by
  rw [mAVal,mJVal,single_mABot]

lemma single_posA : posA n b hor (single l) s = posJ n b hor l s := by
  unfold posA posJ winSitesA winSitesJ
  rw [single_mABot]
  congr 1
  ext w
  simp [single]

lemma add_reward (a : ℝ) (p : History) :
    ((a:ℝ):WithBot ℝ) + ((p.reward:ℝ):WithBot ℝ) = ((a+p.reward:ℝ):WithBot ℝ) := rfl

/-- The slab of the price family. -/
def Whole (n : Counts) (b : Cell.Bits) (hor : Time) (p : History) : Prop :=
  p.Across (pastAxis n b) none (before (-(hor:ℝ))) (before (0:ℝ))

lemma whole_iff : Whole n b hor p ↔
    p.Across (pastAxis n b) none (before (-(hor:ℝ))) (before (-((0:Time):ℝ))) := by
  simp [Whole]

lemma le_mABot (hn : good n) (hp : Whole n b hor p) {k : Fin l.size} (hk : l.site k = p.start) :
    ((l.offer k + p.reward:ℝ):WithBot ℝ) ≤ mABot n b hor l := by
  rw [← add_reward]
  refine le_trans ?_ (Finset.le_sup (f := fun k : Fin l.size =>
    ((l.offer k:ℝ):WithBot ℝ) + sMax n b hor (l.site k)) (Finset.mem_univ k))
  gcongr
  exact (reward_le_pval (s := 0) hn bot_le ⟨whole_iff.mp hp,hk.symm,rfl⟩).trans (pval_le_sMax hn _ _)

lemma mABot_attained (hn : good n) (h : mABot n b hor l ≠ ⊥) :
    ∃ k p, Whole n b hor p ∧ l.site k = p.start ∧
      mABot n b hor l = ((l.offer k + p.reward:ℝ):WithBot ℝ) := by
  have : Nonempty (Fin l.size) := ⟨⟨0,l.nonempty⟩⟩
  obtain ⟨k,-,hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k : Fin l.size => ((l.offer k:ℝ):WithBot ℝ) + sMax n b hor (l.site k))
  change mABot n b hor l = _ at hk
  obtain ⟨x,hx⟩ := sMax_attained (b := b) (hor := hor) hn (l.site k)
  have hb : pval n b 0 hor x (l.site k) ≠ ⊥ := by
    intro e
    exact h (by rw [hk,hx,e]; rfl)
  obtain ⟨p,hp,he⟩ := pval_attained (s := 0) hn bot_le hb
  exact ⟨k,p,whole_iff.mpr hp.1,hp.2.1.symm,by rw [hk,hx,he]; rfl⟩

/-- Best arrivals at a layer dominate every prefix. -/
lemma le_dA (hn : good n) (h : r ≤ hor)
    (hp : Endpoints (pastAxis n b) none (before (-(hor:ℝ))) (before (-(r:ℝ))) (l.site k) y p) :
    ((l.offer k + p.reward:ℝ):WithBot ℝ) ≤ dA n b r hor l y := by
  rw [← add_reward]
  refine le_trans ?_ (Finset.le_sup (f := fun k : Fin l.size =>
    ((l.offer k:ℝ):WithBot ℝ) + pval n b r hor y (l.site k)) (Finset.mem_univ k))
  gcongr
  exact reward_le_pval hn h hp

end TetrominoDeposition.Exchange
