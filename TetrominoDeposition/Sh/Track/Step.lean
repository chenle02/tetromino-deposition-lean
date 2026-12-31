/-
Le Chen. P:sh-chord A2, Chapter 20, first tracking phase. One route supplies the midpoint
lower bound and the three upper tests. Adapted from Cell/SelectedTests, PieceAdvance and
PieceProbability.
-/
module

public import TetrominoDeposition.Sh.Track.Tests

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Track

open Graphical Cell Cell.Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : TailParameters}
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r m : ℝ}

/-- The score is read at m+p, but the deterministic step tests at p.
Use the same route with real reward k + m Z in all four tests. -/
lemma reward (hn : good n) (hd : exactDepth n) (b : Marks)
    (v : ℝ → ℝ) (m : ℝ) (l : Time) (a X h w : ℝ) (y : ℤ)
    (ht : ∀ p ∈ pieceTilts v a l X h w,
      let f := laterValue n b (remainingPart l) (takenPart l) y (m+p)
      share*l*v p-share*h ≤ f ∧ f ≤ share*l*v p+share*h) :
    let p := centreTest v a l X h
    let z := y+(observe .output (m+p) (takenPart l) y
      (readScores (resumeAt (remainingPart l) (n,b)))).2
    ∃ k ∈ weightsAt n b (remainingPart l) l z y,
      fourTests v a l X h w ((k:ℝ)+m*((z:ℝ)-y)) ((z:ℝ)-y) := by
  intro p z
  let r := testRadius v a l X h
  obtain ⟨k,hk,h₁,h₂⟩ := chosen_weight hn hd b (remainingPart l) (takenPart l) y (m+p)
  rw [split_piece] at hk
  have lo := (ht p (by simp [pieceTilts,p])).1.trans_eq h₁.symm
  rw [add_mul,← add_assoc] at lo
  have up (u : ℝ) (hu : u ∈ pieceTilts v a l X h w) :
      (k:ℝ)+m*((z:ℝ)-y)+u*((z:ℝ)-y) ≤ share*l*v u+share*h := by
    rw [add_assoc,← add_mul]
    exact (h₂ _).trans (ht u hu).2
  exact ⟨k,hk,lo,up (p-r) (by simp [pieceTilts,p,r]),up (p+r) (by simp [pieceTilts,p,r]),
    up w (by simp [pieceTilts])⟩

def earlier (N : Ω → Counts) (M : Ω → Marks) (m : ℝ) (v : ℝ → ℝ) (s l : Time)
    (a e : ℝ) (x y : ℤ) :=
  winner N M (remainingPart l) (takenPart l) y
    (m + centreTest v a l ((x:ℝ)-y) (pieceTolerance s e l))

lemma step_ae (hc : Inputs μ P N M) (hv : ConvexOn ℝ univ v)
    (m : ℝ) (hw : |w| < a) (he : 0 < e) (hE : 0 ≤ E) (hl : 0 < (l:ℝ)) (hs : l ≤ s)
    (hm : atBudget v a w e E s x l y) :
    let J := earlier N M m v s l a e x y
    let V := fun r => priced m (remainingValue v a e s x r)
    ∀ᵐ ω ∂P, ω ∉ bad N M m v l a ((x:ℝ)-y) (pieceTolerance s e l) w y →
      atBudget v a w e E s x (remainingPart l) (J ω) ∧
      ∃ k ∈ weightsAt (N ω) (M ω) (remainingPart l) l (J ω) y,
        V l y ≤ (k:ℝ)+V (remainingPart l) (J ω) := by
  intro J V
  filter_upwards [search_event hc.1] with ω hn hb
  obtain ⟨k,hk,hp⟩ := reward hn.1 hn.2 (M ω) v m l a ((x:ℝ)-y)
    (pieceTolerance s e l) w y (fun _ ht => bracket _ _ _ _ _ _ _ hb ht)
  have h := advance hv hw he hE hl hs hm (p:=(k:ℝ)+m*((J ω:ℝ)-y)) (z:=J ω) hp
  refine ⟨h.1,k,hk,?_⟩
  unfold V priced
  linarith only [h.2]

def unpaid (N : Ω → Counts) (M : Ω → Marks) (m : ℝ) (v : ℝ → ℝ)
    (a w e E : ℝ) (s t l : Time) (x y : ℤ) :=
  failed N M t l (atBudget v a w e E s x t) (priced m (remainingValue v a e s x t)) y
    (priced m (remainingValue v a e s x l) y)

lemma step_le [IsProbabilityMeasure μ] (hc : Inputs μ P N M) (hH : H.Valid)
    (hr : H.τ+H.ε ≤ 1)
    (hq : 8 ≤ q) (hk : H.K ∈ markUsable P N M m H a q)
    (hw : |w| < a) (he : 0 < e) (hE : 0 ≤ E)
    (hl : 1000 ≤ (l:ℝ)) (hs : l ≤ s) (ht : t ≤ remainingPart l)
    (hd : 0 ≤ D) (x : ℤ) :
    let v := centred (velocity P N M) m
    let A := atBudget v a w e E s x
    let F := fun u z => unpaid N M m v a w e E s t u x z
    (∀ z, A (remainingPart l) z → P.real (F (remainingPart l) z) ≤ D) →
    ∀ y, A l y → P.real (F l y) ≤
      4*(pieceBound H v a w s e E*((l:ℝ)/s)^(piecePower H))^q+D := by
  intro v A F hf y hy
  let p := centreTest v a l ((x:ℝ)-y) (pieceTolerance s e l)
  obtain ⟨hi,hm⟩ := independent hc (remainingPart l) (takenPart l) y (m+p)
  have hb := bad_le hc hH hr hq hk hw he hE hl hs ((x:ℝ)-y) y hy
  have hu : remainingPart l ≤ l := le_self_add.trans_eq (split_piece l)
  exact extend hc ht hu (G:=A (remainingPart l))
    (U:=priced m (remainingValue v a e s x (remainingPart l)))
    (V:=priced m (remainingValue v a e s x t)) hi hm hd hf hb
    (step_ae hc (convex (speed_convex hc .output) m) m hw he hE (by linarith) hs hy)

end TetrominoDeposition.Sh.Link.Track
