/-
Le Chen. All path consequences on the same assigned copies and the same support. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Variables.Polynomial

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ Copies RecordZ)
variable {X : AxisZ} {j N m : ℕ} {S : Scales} {V : ℝ → ℝ} {F : Shape}
  {D : Setup} {B₀ J σ L ρ ε M U A H K C Z gap n d e P t T : ℝ}

def OnSupport (D : Setup) (U : Readers) (G : ℝ → Set Copies) (ρ Z : ℝ) :=
  ∀ R, 1 ≤ R → ∀ j, ∀ z ∈ G R, z ∈ good U ρ Z R j → ∀ L : List ℕ,
    ∀ i, Active D j (side i (assign D.S.B R L z))

def Usable (S : Scales) (v : ℝ) (U : Readers) (G : ℝ → Set Copies) (ρ d P : ℝ) :=
  ∀ Z, 1 ≤ Z → ∃ (D : Setup) (σ : ℝ), D.S = S ∧ D.v = v ∧
    Sustained D σ d P ∧ OnSupport D U G ρ Z

theorem Usable.paths {U : Readers} {G : ℝ → Set Copies} {v : ℝ}
    (us : Usable S v U G ρ d P) (hd : 0 < d) (e : ℝ) : PathBounds S.B v U G ρ d e P := by
  intro Z H gap hZ hh hg
  obtain ⟨D,σ,rfl,rfl,s,base⟩ := us Z hZ
  obtain ⟨R,C,h₁,h₂⟩ := constants D hh hg
  refine ⟨account D (R*C),D.k+2,one_le_pow₀ h₁,?_⟩
  intro K A hk ha
  obtain ⟨w,m,ma⟩ := h₂ K A hk ha
  intro L η hη
  obtain ⟨δ,tol⟩ := accuracy s.toTuning m w hη
  have he : L = account D (R*(1+K+A)*C) := polynomial_eq _ _ _ _ _
  refine ⟨δ,tol.res.pos,?_,?_⟩
  · rw [he]
    filter_upwards [s.eventual hd m tol.res.pos tol.res.one] with n hn
    intro b hb j hj _ z hz goodz L' _ i o
    exact w.all_paths (hn j hj _ (base b hb j z hz goodz L' i)) tol ma o
  · intro h ht ht'
    filter_upwards [s.eventual hd m ht (ht'.trans tol.res.one)] with n hn
    intro b hb j hj _ z hz goodz L' _ i o
    exact (hn j hj _ (base b hb j z hz goodz L' i)).returns w.km ht' hη tol.bill tol.back o

end TetrominoDeposition.Shells.Variables
