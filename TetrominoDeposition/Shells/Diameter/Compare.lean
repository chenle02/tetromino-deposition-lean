/-
Le Chen. The contribution of a single potential improvement. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Association

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

universe u

namespace Frame

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

def region (F : Frame) (d : ℝ) (j : ℤ) :=
  trialRegion F.u F.t F.W d (j*F.R)

def success (F : Frame) (d : ℝ) (j : ℤ) (i : ℕ × ℤ) :=
  Gain F.S F.v (F.u+i.1*F.t) F.t (j*F.R+i.2*F.W) (F.K+4) (F.K+5) d

lemma Ready.duration (hF : F.Ready) : 0 < F.t :=
  hF.s_pos.trans_le hF.t_ge

lemma Ready.increasing (hF : F.Ready) (hd : 2*d*F.W ≤ F.R) (hi : i ∈ F.tests)
    (hy : Reads (F.leads f floor j) Y) (hv : Reads (F.bridge f floor j i) V)
    (hcut : ∀ X, RegularAxis X → Cutting X) :
    (F.region d j i).Increasing (Y ∪ V) := by
  intro X X' hX hX' t ht z hz hquiet hnew hh
  obtain ⟨h₁,h₂⟩ := trial_inside (u := F.u) (z := j*F.R) hF.W_pos hF.duration hd hi
  have ht' := h₁ (Ioo_subset_Icc_self ht)
  have hz' := h₂ hz
  rcases hh with hh|hh
  · exact .inl ((hy.2 _ hX').mpr (Leads.persist ((hy.2 _ hX).mp hh)
      (hcut _ hX) (hcut _ hX') ht' hz' hquiet hnew))
  · exact .inr ((hv.2 _ hX').mpr (Bridge.persist ((hv.2 _ hX).mp hh) ht' hz' ht hnew))

lemma Ready.compare (hF : F.Ready) (hd : 2*d*F.W ≤ F.R) (hi : i ∈ F.tests)
    (hy : Reads (F.leads f floor j) Y) (hv : Reads (F.bridge f floor j i) V)
    (he : Reads (F.success d j i) E)
    (hl : (F.region d j i).Local (fun X => X ∈ E))
    (hin : (F.region d j i).Increasing E) (hp : p ≤ D.μ.real E) :
    p * D.μ.real (V \ Y) ≤ D.μ.real (E ∩ Y) - D.μ.real E * D.μ.real Y := by
  refine D.ramp (R := F.region d j i) (lt_add_of_pos_right _ hF.duration)
    (site_finite _ _) he.1 hy.1 hv.1 hl hin (hF.increasing hd hi hy hv D.cut) hp ?_
  intro X hX hE hV
  exact (hy.2 _ hX).mpr
    (Bridge.leads (D.cut X hX) ((hv.2 X hX).mp hV) ((he.2 X hX).mp hE))

end Frame

end TetrominoDeposition.Shells.Diameter
