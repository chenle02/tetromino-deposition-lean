/-
Le Chen. Attainment and substitution on a fixed pair of layers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Construction
public import TetrominoDeposition.Shells.Variables.Contract

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

variable {v v₁ : ℝ} {q : History}

lemma full_cut (hp : p.Valid X o) : p.restrict p.first p.last = p := by
  have h : p.steps.filter (fun z => decide (p.first < z.post ∧ z.post ≤ p.last)) =
      p.steps := List.filter_eq_self.mpr fun z hz =>
    decide_eq_true ⟨after_first hp hz,(hp.2.2.2.2.1 z hz).2.1⟩
  rw [History.restrict,h,at_first hp]

lemma empty_cut (p : History) (a : Layer) (v : ℝ) : (p.restrict a a).cost v = 0 := by
  have h : p.steps.filter (fun z => decide (a < z.post ∧ z.post ≤ a)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z _
    simp only [decide_eq_true_eq]
    exact fun hz => hz.1.not_ge hz.2
  rw [History.restrict,h]
  simp [History.cost,History.reward,History.duration]

def Optimal (X : AxisZ) (o : ZeroOption) (v : ℝ) (p : History) :=
  ∀ q : History, Endpoints X o p.first p.last p.start p.finish q → p.cost v ≤ q.cost v

lemma optimum_of_least {m : ℝ} (h : LeastCost (Endpoints X o a b x y) v ↑m) :
    ∃ p, Endpoints X o a b x y p ∧ m = p.cost v ∧ Optimal X o v p := by
  rcases h with ⟨_,h⟩|⟨p,⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩,hm,hq⟩
  · exact (WithTop.coe_ne_top h).elim
  exact ⟨p,⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩,WithTop.coe_inj.mp hm,hq⟩

/-- Rewards are integers even when an arbitrary finite list of real
offers was used elsewhere. A lower cost bound suffices for attainment. -/
lemma least_of_bound (hn : ∃ p, Endpoints X o a b x y p)
    (hl : ∀ p, Endpoints X o a b x y p → v₁ ≤ p.cost v) :
    ∃ m : ℝ, LeastCost (Endpoints X o a b x y) v ↑m := by
  let P : ℤ → Prop := fun z => ∃ p, Endpoints X o a b x y p ∧ z = p.reward
  have hb : ∃ n, ∀ z : ℤ, P z → z ≤ n := by
    refine ⟨⌊v * (time b - time a) - v₁⌋,?_⟩
    rintro z ⟨p,hp,rfl⟩
    have h := hl _ hp
    rw [History.cost,History.duration,hp.1.2.2,hp.1.2.1] at h
    exact Int.le_floor.mpr (by linarith)
  obtain ⟨q,hq⟩ := hn
  obtain ⟨_,⟨p,hp,rfl⟩,h⟩ := Int.exists_greatest_of_bdd hb ⟨_,q,hq,rfl⟩
  refine ⟨_,Or.inr ⟨p,hp,rfl,?_⟩⟩
  intro r hr
  simp only [History.cost,History.duration,hp.1.2.2,hp.1.2.1,hr.1.2.1,hr.1.2.2]
  exact sub_le_sub_left (Int.cast_le.mpr (h _ ⟨r,hr,rfl⟩)) _

end TetrominoDeposition.Shells.Variables
