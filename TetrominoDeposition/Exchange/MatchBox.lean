/-
Le Chen. The marks of `uses_all` exist: two regular axes that agree off a box differ
there at finitely many launches.
-/
module

public import TetrominoDeposition.Exchange.MatchAll
public import TetrominoDeposition.Shells.LineInput.Axis

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Cell (AxisZ Tag)
open Shells

/-- The finite set D of `uses_all`. It contains the additions Q. -/
theorem marks_box {Y Z : AxisZ} (hY : RegularAxis Y) (hZ : RegularAxis Z) {R K : ℝ}
    {Q : Set (ℝ × Tag)} (hQ : Q.Finite) (hin : ∀ q ∈ Q, |q.1| ≤ R ∧ |(q.2.1:ℝ)| ≤ K)
    (h : ∀ t z, ¬ (|t| ≤ R ∧ |(z.1:ℝ)| ≤ K) → (Launch Y t z ↔ Launch Z t z)) :
    ∃ D : Set (ℝ × Tag), D.Finite ∧ Q ⊆ D ∧ (∀ q ∈ D, |q.1| ≤ R ∧ |(q.2.1:ℝ)| ≤ K) ∧
      ∀ t z, (t,z) ∉ D → (Launch Y t z ↔ Launch Z t z) := by
  let D₀ : Set (ℝ × Tag) := {q | (|q.1| ≤ R ∧ |(q.2.1:ℝ)| ≤ K) ∧
    (Launch Y q.1 q.2 ∨ Launch Z q.1 q.2)}
  have one : ∀ {X : AxisZ}, RegularAxis X →
      {q : ℝ × Tag | (|q.1| ≤ R ∧ |(q.2.1:ℝ)| ≤ K) ∧ Launch X q.1 q.2}.Finite := by
    intro X hX
    have hs : {i : ℤ | |(i:ℝ)| ≤ K}.Finite := by
      refine (finite_Icc (-⌈K⌉) ⌈K⌉).subset fun i hi => ?_
      obtain ⟨h1,h2⟩ := abs_le.mp (show |(i:ℝ)| ≤ K from hi)
      have h3 := Int.le_ceil K
      constructor
      · exact_mod_cast (show (-(⌈K⌉:ℝ)) ≤ i by linarith)
      · exact_mod_cast (show (i:ℝ) ≤ ⌈K⌉ by linarith)
    have hf : (⋃ i ∈ {i : ℤ | |(i:ℝ)| ≤ K}, ⋃ e : Bool,
        (fun t : ℝ => (t,((i,e) : Tag))) '' {t | |t| ≤ R ∧ Launch X t (i,e)}).Finite :=
      hs.biUnion fun i _ => finite_iUnion fun e => Finite.image _ (by
        refine (TetrominoDeposition.Shells.LineInput.finite_times hX (before (-R)) (after R) i).subset fun t ht => ?_
        obtain ⟨h1,h2⟩ := abs_le.mp ht.1
        exact ⟨Interior.cyl_before h1,Interior.cyl_after h2,e,ht.2⟩)
    refine hf.subset ?_
    rintro ⟨t,i,e⟩ ⟨⟨h1,h2⟩,h3⟩
    simp only [mem_iUnion]
    exact ⟨i,h2,e,t,⟨h1,h3⟩,rfl⟩
  refine ⟨D₀ ∪ Q,(((one hY).union (one hZ)).subset ?_).union hQ,subset_union_right,?_,?_⟩
  · rintro q ⟨h1,h2 | h2⟩
    exacts [.inl ⟨h1,h2⟩,.inr ⟨h1,h2⟩]
  · rintro q (hq | hq)
    exacts [hq.1,hin q hq]
  · intro t z hn
    by_cases hb : |t| ≤ R ∧ |(z.1:ℝ)| ≤ K
    · have h1 : ¬ (Launch Y t z ∨ Launch Z t z) := fun hl => hn (.inl ⟨hb,hl⟩)
      push Not at h1
      exact iff_of_false h1.1 h1.2
    · exact h t z hb

/-- The same marks for a changed axis Y that is X with the additions Q. Its own regularity is
not needed. -/
theorem marks_added {X Y Z : AxisZ} (hX : RegularAxis X) (hZ : RegularAxis Z) {R K : ℝ}
    {Q : Set (ℝ × Tag)} (hQ : Q.Finite) (hin : ∀ q ∈ Q, |q.1| ≤ R ∧ |(q.2.1:ℝ)| ≤ K)
    (h : ∀ t z, ¬ (|t| ≤ R ∧ |(z.1:ℝ)| ≤ K) → (Launch X t z ↔ Launch Z t z))
    (hY : ∀ t z, Launch Y t z ↔ Launch X t z ∨ (t,z) ∈ Q) :
    ∃ D : Set (ℝ × Tag), D.Finite ∧ Q ⊆ D ∧ (∀ q ∈ D, |q.1| ≤ R ∧ |(q.2.1:ℝ)| ≤ K) ∧
      ∀ t z, (t,z) ∉ D → (Launch Y t z ↔ Launch Z t z) := by
  obtain ⟨D,h1,h2,h3,h4⟩ := marks_box hX hZ hQ hin h
  exact ⟨D,h1,h2,h3,fun t z hn =>
    (hY t z).trans ((or_iff_left fun hq => hn (h2 hq)).trans (h4 t z hn))⟩

end TetrominoDeposition.Exchange.Match
