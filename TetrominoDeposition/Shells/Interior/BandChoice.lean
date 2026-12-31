/-
Le Chen. Match every crossing at a vertex by one deterministic probe. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.BandStamp
public import TetrominoDeposition.Shells.Diameter.SpliceCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

variable {X : AxisZ} {J : Set ℤ} {c : Layer} {i : ℤ} {a b v d : ℝ}

lemma stamp_exists (h : Vertex a b J X c i) (hab : a < b) {s : Set ℝ} (hs : s.Finite) :
    ∃ r : Stamp, ProbeIn a b (stamp a b r) ∧
      ∀ u ∈ s, after u ≤ stamp a b r ↔ after u ≤ c := by
  have hl : before a ≤ after b := Prod.Lex.le_iff.mpr (.inl hab)
  have left : ProbeIn a b (before a) := ⟨.inl rfl,le_rfl,hl⟩
  have right : ProbeIn a b (after b) := ⟨.inr (.inl rfl),hl,le_rfl⟩
  rcases h.2 with rfl|rfl|⟨t,ht,_,_,_,_,rfl|rfl⟩
  · exact ⟨.inl false,left,fun _ _ => Iff.rfl⟩
  · exact ⟨.inl true,right,fun _ _ => Iff.rfl⟩
  · rcases ht.1.eq_or_lt with rfl|ha
    · exact ⟨.inl false,left,fun _ _ => Iff.rfl⟩
    · exact stamp_left hs ha ht.2
  · rcases ht.2.eq_or_lt with rfl|hb
    · exact ⟨.inl true,right,fun _ _ => Iff.rfl⟩
    · exact stamp_right hs ht.1 hb

lemma stamp_steps (l : List Decision) {x y : Layer}
    (h : ∀ u ∈ l, u.post ≤ x ↔ u.post ≤ y) :
    l.takeWhile (fun u => decide (u.post ≤ x)) = l.takeWhile (fun u => decide (u.post ≤ y)) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    have h' := ih fun _ hv => h _ (List.mem_cons_of_mem _ hv)
    simp only [List.takeWhile_cons,h',h u List.mem_cons_self]

lemma box_finite (hs : FiniteSearch X) (hx : Cutting X) (hj : J.Finite) :
    {p | BoxCrossing v a b d J X p}.Finite := by
  apply (hj.biUnion (fun i _ => hs none (before a) (after b) i)).subset
  intro p hp
  have h := hp.1.1
  have hi := hp.2 _ ⟨h.1.1,le_rfl,h.1.2.2.1⟩
  rw [← Diameter.splice_start hx h.1] at hi
  exact mem_iUnion₂.mpr ⟨_,hi,h,rfl⟩

lemma stamp_choice (h : Vertex a b J X c i) (hab : a < b) (hs : FiniteSearch X)
    (hx : Cutting X) (hj : J.Finite) (v d : ℝ) :
    ∃ r : Stamp, ProbeIn a b (stamp a b r) ∧
      ∀ p, BoxCrossing v a b d J X p → p.site (stamp a b r) = p.site c := by
  let times (p : History) := (fun u => time u.post) '' {u | u ∈ p.steps}
  have hf (p : History) : (times p).Finite := (List.finite_toSet p.steps).image _
  obtain ⟨r,hr,he⟩ := stamp_exists h hab
    ((box_finite (v := v) (a := a) (b := b) (d := d) hs hx hj).biUnion
      (fun p _ => hf p))
  refine ⟨r,hr,fun p hp => ?_⟩
  unfold History.site
  congr 2
  apply stamp_steps
  intro u hu
  obtain ⟨_,_,_,_,hs'⟩ := hp.1.1.1.2.2.2.2.1 u hu
  obtain ⟨t,_,_,_,ht,_⟩ := Diameter.splice_required.mp hs'
  rw [ht]
  exact he t (mem_iUnion₂.mpr ⟨p,hp,u,hu,congrArg time ht⟩)

end TetrominoDeposition.Shells.Interior
