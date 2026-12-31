/-
Le Chen. Translating the maximum positive score on a bounded interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RiseCover
public import TetrominoDeposition.Ages.ScoreLaw
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {b w : ℝ} {z : ℤ}

/-- The centre of a translated testing interval is itself a lattice site. -/
def riseAt (X : Diagram Ω) (u r b : ℝ) (x : ℤ) (ω : Ω) : ℝ :=
  sSup ((fun z : ℤ => max (X.score 0 r u (z+x) ω - r*X.speed u) 0) ''
    {z : ℤ | |(z:ℝ)| ≤ b})

lemma riseAt_law (X : Diagram Ω) (h : LineInput.{v}) (u r b : ℝ) (x : ℤ) :
    IdentDistrib (X.riseAt u r b x) (X.rise u r b) X.law X.law := by
  let f (z : ℤ) (S : ℝ → ℝ → ℤ → ℝ) := max (S r u z - r*X.speed u) 0
  have hm (z : ℤ) : Measurable (f z) := by
    have he : Measurable (fun S : ℝ → ℝ → ℤ → ℝ => S r u z) := measurable_id.eval.eval.eval
    exact (he.sub measurable_const).max measurable_const
  exact (X.score_field_law h 0 x).comp
    (Measurable.sSup (f := f) (Set.to_countable {z : ℤ | |(z:ℝ)| ≤ b}) (fun z _ => hm z))

private lemma rise_sites_finite (b : ℝ) : {z : ℤ | |(z:ℝ)| ≤ b}.Finite := by
  refine (finite_Icc (-⌈b⌉) ⌈b⌉).subset ?_
  intro z hz
  have h := abs_le.mp ((show |(z:ℝ)| ≤ b from hz).trans (Int.le_ceil b))
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

lemma le_riseAt (X : Diagram Ω) (u r : ℝ) (x : ℤ) (hz : |(z:ℝ)| ≤ b) (ω : Ω) :
    max (X.score 0 r u (z+x) ω - r*X.speed u) 0 ≤ X.riseAt u r b x ω :=
  le_csSup ((rise_sites_finite b).image _).bddAbove ⟨z,hz,rfl⟩

lemma rise_winner (X : Diagram Ω) (u r : ℝ) (hb : 0 ≤ b) (ω : Ω) :
    ∃ y : ℤ, |(y:ℝ)| ≤ b ∧ X.rise u r b ω = max (X.score 0 r u y ω - r*X.speed u) 0 := by
  let f (y : ℤ) := max (X.score 0 r u y ω - r*X.speed u) 0
  have hs : {y : ℤ | |(y:ℝ)| ≤ b}.Nonempty := ⟨0,by simpa using hb⟩
  obtain ⟨y,hy,he⟩ := (hs.image f).csSup_mem ((rise_sites_finite b).image f)
  exact ⟨y,hy,he.symm⟩

lemma rise_zero (X : Diagram Ω) (u r : ℝ) (ω : Ω) :
    X.rise u r 0 ω = max (X.score 0 r u 0 ω - r*X.speed u) 0 := by
  obtain ⟨y,hy,he⟩ := X.rise_winner u r le_rfl ω
  have hy' : y = 0 := by simpa using hy
  rwa [hy'] at he

lemma rise_nonneg (X : Diagram Ω) (u r : ℝ) (hb : 0 ≤ b) (ω : Ω) :
    0 ≤ X.rise u r b ω := by
  obtain ⟨_,_,he⟩ := X.rise_winner u r hb ω
  rw [he]
  exact le_max_right _ _

lemma rise_mono (X : Diagram Ω) (u r : ℝ) (hb : 0 ≤ b) (hw : b ≤ w) (ω : Ω) :
    X.rise u r b ω ≤ X.rise u r w ω := by
  obtain ⟨_,hy,he⟩ := X.rise_winner u r hb ω
  rw [he]
  exact max_le (X.score_le_rise u r (hy.trans hw) ω) (X.rise_nonneg u r (hb.trans hw) ω)

end TetrominoDeposition.Ages.Diagram
