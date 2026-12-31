module

public import TetrominoDeposition.Ring.Dynamics

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} {a : Letter L} {w : List (Letter L)} {x : ℤ}

lemma paths_nil (L : ℕ) (x : ℤ) : Paths (L := L) [] x = {([],x,0)} := by
  ext ⟨v,y,q⟩
  simp [Paths, Walk]

def prepend (e : ℤ × ℤ) (p : List ℤ × ℤ × ℤ) :=
  (e.1 :: p.1, p.2.1, p.2.2 + e.2)

/-- The latest letter supplies exactly one layer. Retain the predecessor
lift when reading the earlier word. -/
lemma paths_snoc (w : List (Letter L)) (a : Letter L) (x : ℤ) :
    Paths (w ++ [a]) x = ⋃ e ∈ {e : ℤ × ℤ | Edge a x e.1 e.2},
      prepend e '' Paths w e.1 := by
  ext ⟨v,y,q⟩
  simp only [Paths, List.reverse_append, List.reverse_singleton, List.singleton_append,
    mem_iUnion, mem_ofPred_eq, Walk]
  constructor
  · rintro ⟨z,r,vs,rfl,he,hp⟩
    exact ⟨(z,r),he,(vs,y,q-r),hp,by simp [prepend]⟩
  · rintro ⟨⟨z,r⟩,he,⟨vs,u,p⟩,hp,eq⟩
    simp only [prepend, Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact ⟨z,r,vs,rfl,he,by simpa using hp⟩

lemma paths_finite (w : List (Letter L)) (x : ℤ) : (Paths w x).Finite := by
  induction w using List.reverseRecOn generalizing x with
  | nil => rw [paths_nil]; exact finite_singleton _
  | append_singleton w a ih =>
    rw [paths_snoc]
    exact (finite_edges a x).biUnion fun e _ => (ih e.1).image _

lemma paths_top (hw : Fits w) (h : Surface L) (x : ℤ) :
    IsGreatest ((fun p : List ℤ × ℤ × ℤ => h p.2.1 + (p.2.2 : ℝ)) '' Paths w x)
      (run w h x) := by
  induction w using List.reverseRecOn generalizing x with
  | nil => simp [paths_nil,run]
  | append_singleton w a ih =>
    obtain ⟨h₁,h₂⟩ := fits_snoc hw
    rw [paths_snoc, run_snoc]
    constructor
    · obtain ⟨z,r,he,eq⟩ := best_edge h₂ (run w h) x
      obtain ⟨p,hp,ep⟩ := (ih h₁ z).1
      refine ⟨prepend (z,r) p, mem_iUnion₂.mpr ⟨(z,r),he,p,hp,rfl⟩,?_⟩
      simp only [prepend, Int.cast_add, ← add_assoc, eq]
      exact congrArg (· + (r : ℝ)) ep
    · rintro _ ⟨v,hv,rfl⟩
      obtain ⟨⟨z,r⟩,he,p,hp,rfl⟩ := mem_iUnion₂.mp hv
      have hey : Edge a x z r := he
      have hb := (ih h₁ z).2 (mem_image_of_mem _ hp)
      simp only [prepend, Int.cast_add, ← add_assoc]
      exact (add_le_add_left hb _).trans (hey.le h₂ (run w h))

theorem wordDynamics (hL : 3 ≤ L) : WordDynamics L := by
  refine ⟨physical_row,off_foot,single_cell hL,?_⟩
  intro w hw h
  exact ⟨run_grows hw h,run_bound hw,run_compare hw h,run_shift hw h,run_rotate hw h,
    fun v => run_append w v h,fun x => ⟨paths_finite w x,paths_top hw h x⟩⟩

end TetrominoDeposition.Ring
