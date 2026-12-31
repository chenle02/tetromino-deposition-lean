/-
Le Chen. From individual shell lower estimates to a uniform lower bound. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.SumUpper

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {X : AxisZ} {o : ZeroOption} {a b : Layer} {p : History}
  {S : Scales} {F : Shape} {V : ℝ → ℝ} {B₀ v ε T γ R M E U : ℝ}

def Below (F : Shape) (T γ R M v ε U : ℝ) (X : AxisZ) (o : ZeroOption) :=
  ∀ p : History, p.Valid X o → -R ≤ time p.first → time p.last ≤ R →
    p.duration ≤ T → Box p o M →
    (1-ε)*F.Φ p.duration ((p.finish:ℝ)-p.start) - U*toll T γ p.duration ≤ p.cost v

def Above (F : Shape) (T R M G v ε q U : ℝ) (X : AxisZ) (o : ZeroOption) :=
  ∀ a b, IsLayer o a → IsLayer o b → -R ≤ time a → time b ≤ R →
    time b - time a = T → ∀ x y : ℤ, |(x:ℝ)| ≤ M → |(y:ℝ)| ≤ M →
      |(y:ℝ)-x| ≤ q*T → F.Φ T ((y:ℝ)-x) ≤ G →
      ∃ p, Endpoints X o a b x y p ∧ p.cost v ≤ (1+ε)*F.Φ T ((y:ℝ)-x) + U

lemma totalCharge_ge (hg : 0 < γ) : 1 ≤ totalCharge γ := by
  unfold totalCharge
  linarith [halfCharge_ge hg]

theorem total_lower (f : F.Valid S V B₀) (ht : 1 ≤ T) (hg : 0 < γ)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hE : 0 ≤ E)
    (h0 : 2*F.slope + 2 ≤ E * toll T γ 0 ^ 2)
    (hu : E * totalCharge γ ≤ U) (hc : Cutting X)
    (low : LeafLower F T γ R M v ε E X) (o : ZeroOption) :
    Below F T γ R M v ε U X o := by
  intro p hp ha hb hh hm
  have ht' : 0 < T := by linarith
  obtain ⟨w,hw,hc'⟩ := divide ht hg hp.1 hp.2.1 hp.2.2.1 hh
  have h := sum_lower f ht' hg he he' hE h0 hc low hw ha hb le_rfl hh
    (show Endpoints X o p.first p.last p.start p.finish p from ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩) hm
  have h1 := (mul_le_mul_of_nonneg_left hc' hE).trans hu
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ toll T γ p.duration by unfold toll; positivity)
  rw [mul_right_comm] at h2
  exact (sub_le_sub_left h2 _).trans h

end TetrominoDeposition.Shells.Variables
