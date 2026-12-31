/-
Le Chen. T:goe-flat by the short route: independent arrays of weights, each of them
equal to one common array on a set of its own.
-/
module

public import TetrominoDeposition.Goe.GeoPair

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function

namespace TetrominoDeposition.Goe
namespace Geo

/-- Countably many arrays of weights. -/
abbrev Arrays := ℕ × (ℤ × ℤ) → ℕ

/-- All weights independent with the law of the model. -/
def arrayLaw : Measure Arrays := Measure.infinitePi fun _ => geometricMeasure half

instance : IsProbabilityMeasure arrayLaw := by unfold arrayLaw; infer_instance

/-- The common array. -/
def common (θ : Arrays) : Weights := fun a => θ (0, a)

open Classical in
/-- The array i: the common one on D i, and weights of its own elsewhere. -/
def fresh (D : ℕ → Set (ℤ × ℤ)) (i : ℕ) (θ : Arrays) : Weights := fun a =>
  if a ∈ D i then θ (0, a) else θ (i + 1, a)

lemma fresh_on {D : ℕ → Set (ℤ × ℤ)} {i : ℕ} {a : ℤ × ℤ} (h : a ∈ D i) (θ : Arrays) :
    fresh D i θ a = common θ a := ite_eq_left h

lemma coordinates : iIndepFun (fun (p : ℕ × (ℤ × ℤ)) (θ : Arrays) => θ p) arrayLaw :=
  iIndepFun_infinitePi fun _ => measurable_id

lemma coordinate_law (p : ℕ × (ℤ × ℤ)) :
    HasLaw (fun θ : Arrays => θ p) (geometricMeasure half) arrayLaw :=
  ⟨(measurable_pi_apply p).aemeasurable, Measure.infinitePi_map_eval _ p⟩

lemma common_fair : FairWeights arrayLaw common where
  measurable := Measurable.of_eval fun _ => measurable_pi_apply _
  law _ := coordinate_law _
  independent := coordinates.precomp (g := fun a : ℤ × ℤ => ((0 : ℕ), a)) fun _ _ h =>
    (Prod.mk.inj h).2

open Classical in
/-- The place where the array i reads the weight a. -/
def place (D : ℕ → Set (ℤ × ℤ)) (p : ℕ × (ℤ × ℤ)) : ℕ × (ℤ × ℤ) :=
  if p.2 ∈ D p.1 then (0, p.2) else (p.1 + 1, p.2)

lemma fresh_place (D : ℕ → Set (ℤ × ℤ)) (i : ℕ) (θ : Arrays) (a : ℤ × ℤ) :
    fresh D i θ a = θ (place D (i, a)) := by
  unfold fresh place
  split_ifs <;> rfl

lemma place_injective {D : ℕ → Set (ℤ × ℤ)} (hD : Pairwise fun i j => Disjoint (D i) (D j)) :
    Injective (place D) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  unfold place at h
  split_ifs at h with h₁ h₂ h₂
  · obtain ⟨-, rfl⟩ := Prod.mk.inj h
    by_contra hn
    exact disjoint_left.1 (hD fun e => hn (by simp only at e; rw [e])) h₁ h₂
  · simp at h
  · simp at h
  · simpa using h

lemma fresh_measurable (D : ℕ → Set (ℤ × ℤ)) (i : ℕ) : Measurable (fresh D i) :=
  Measurable.of_eval fun a => by
    simp only [fresh_place]
    exact measurable_pi_apply _

lemma fresh_fair {D : ℕ → Set (ℤ × ℤ)} (hD : Pairwise fun i j => Disjoint (D i) (D j)) (i : ℕ) :
    FairWeights arrayLaw (fresh D i) where
  measurable := fresh_measurable D i
  law a := by simp only [fresh_place]; exact coordinate_law _
  independent := by
    simp only [fresh_place]
    exact coordinates.precomp ((place_injective hD).comp fun _ _ h => (Prod.mk.inj h).2)

/-- The fresh arrays are independent of each other. -/
lemma fresh_independent {D : ℕ → Set (ℤ × ℤ)}
    (hD : Pairwise fun i j => Disjoint (D i) (D j)) : iIndepFun (fresh D) arrayLaw := by
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map (fresh_measurable D)).2 ?_
  have one (i : ℕ) : arrayLaw.map (fresh D i) = Measure.infinitePi fun _ => geometricMeasure half :=
    (fresh_fair hD i).map_eq
  have all : arrayLaw.map (fun (θ : Arrays) p => θ (place D p)) =
      Measure.infinitePi fun _ => geometricMeasure half := by
    have h := (iIndepFun_iff_map_fun_eq_infinitePi_map fun p => measurable_pi_apply _).1
      (coordinates.precomp (place_injective hD))
    simp only [(coordinate_law _).map_eq] at h
    exact h
  have m : Measurable fun (θ : Arrays) p => θ (place D p) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have c := Measure.infinitePi_map_curry (ι := ℕ) (κ := ℤ × ℤ) fun _ _ => geometricMeasure half
  rw [show (fun i => arrayLaw.map (fresh D i)) = fun _ => Measure.infinitePi fun _ : ℤ × ℤ =>
    geometricMeasure half from funext one, ← c, ← all,
    Measure.map_map (MeasurableEquiv.measurable _) m]
  refine congrArg (Measure.map · arrayLaw) (funext fun θ => funext fun i => funext fun a => ?_)
  exact fresh_place D i θ a

end Geo
end TetrominoDeposition.Goe
