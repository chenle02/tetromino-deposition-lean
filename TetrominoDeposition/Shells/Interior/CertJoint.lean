/-
Le Chen. Lift two separate certificates to a common strictly ordered replay. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Interior.CertApart
public import TetrominoDeposition.Shells.Interior.CertPlace

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

variable {p q : History} {X Y Z : AxisZ} {a b ε : ℝ} {f g : ℝ → ℝ}

lemma Placed.congr (hf : Placed p Y a b f) (he : EqOn g f (certTimes p)) :
    Placed p Y a b g where
  inside t ht := (he ht).symm ▸ hf.inside t ht
  launch d hd z hz := (he (certTimes_mem hd)).symm ▸ hf.launch d hd z hz

lemma joint_placed (hd : Disjoint (certTimes p) (certTimes q))
    (hg : CertGap (certTimes p ∪ certTimes q) ε)
    (hf : Placed p Y a b f) (hh : Placed q Z a b g)
    (hf' : ∀ t ∈ certTimes p, |f t - t| ≤ ε) (hh' : ∀ t ∈ certTimes q, |g t - t| ≤ ε) :
    ∃ u, Placed p Y a b u ∧ Placed q Z a b u ∧ StrictMonoOn u (certTimes p ∪ certTimes q) := by
  classical
  let u (t : ℝ) := if t ∈ certTimes p then f t else g t
  have h₁ : EqOn u f (certTimes p) := fun _ ht => ite_eq_left ht
  have h₂ : EqOn u g (certTimes q) := fun _ ht =>
    ite_eq_right (fun h => Set.disjoint_left.mp hd h ht)
  refine ⟨u,hf.congr h₁,hh.congr h₂,hg.strict ?_⟩
  rintro t (ht|ht)
  · rw [h₁ ht]
    exact hf' t ht
  · rw [h₂ ht]
    exact hh' t ht

lemma certBox_fine (p : History) :
    ∀ᶠ n : ℕ in atTop, p.Confined none (certBox n : Set ℤ) := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Set.range p.site, i ∈ certBox n := by
    refine (cert_sites_finite p).eventually_all.mpr fun i _ => ?_
    filter_upwards [eventually_ge_atTop i.natAbs] with n hn
    exact Finset.mem_Icc.mpr (by omega)
  filter_upwards [h] with n hn
  exact fun c _ => hn _ ⟨c,rfl⟩

end TetrominoDeposition.Shells.Interior
