/-
Le Chen. T:sh-order, I11c. Failing probability after one central draw on the prescribed
sample. Book, Chapter 20. Adapts Shells.Common.Change and DrawProof.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Density
public import TetrominoDeposition.Sh.UprightAddition.Mass
public import TetrominoDeposition.Sh.UprightAddition.Output
public import TetrominoDeposition.Sh.UprightAddition.Pairs

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Insertion
open Common (source single box ask actual restrictedDraw restricted_meas
  restricted_local restricted_exact good_test strip_sites)
def Change (A : Payment) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (μ : Measure AxisZ) (read : Reader) (k : Request → Rule)
    (v r B W m ξ K u y b L h : ℝ) : Prop :=
  ∃ (q : Request) (G H : Set AxisZ),
    q.band.span = b ∧ (q.band.sites : Set ℤ) = siteWindow y W ∧
    Admissible μ read q ∧ K⁻¹ ≤ (mass μ read q).toReal ∧
    LocalChange μ read q (k q) ∧ FiniteChanges P f μ read k (single q) ∧
    MeasurableSet G ∧ (box u y r W).Local (fun X => X ∈ G) ∧ 1-ξ ≤ μ.real G ∧
    Reads (Requirements A v B W m u y b L h) H ∧
    (Diameter.Region.mk u (u+b) (siteWindow y (3*W))).Local (fun X => X ∈ H) ∧
    ∀ᵐ ω ∂P, f ω ∈ G →
      1/2 ≤ (uniforms Unit).real {s |
        changed read k (single q) (source u) Finset.univ (f ω,s) ∈ H}

variable {Ω : Type*} [MeasurableSpace Ω] {D : Model Ω}
  {A : Payment} {v : ℝ} {read : Reader} {k : Request → Rule} {r u b y W L h ξ K m B : ℝ}

lemma change_at (R : Rules D v read k) (hb : 0 < b) (ht : b ≤ r/2)
    (hw : 4 ≤ W) (hm : 1 ≤ m) (hB : 0 < B) (hK : 1 ≤ K)
    (hh : 2*m*B ≤ h) (hl : h ≤ L)
    (hfit : Fit A D.μ v B W m ξ K u y b L h) :
    Change A D.P D.f D.μ read k v r B W m ξ K u y b L h := by
  have ht' := mul_pos (zero_lt_one.trans_le hm) hB
  have h₁ : 0 < h := by linarith only [ht',hh]
  have h₂ : 0 < h-m*B := by linarith only [ht',hh]
  obtain ⟨E,he⟩ := success_reads A (a := u) (b := u+b) (r := W) (y := y) R.speed h₁
  obtain ⟨H,hH,hlocal⟩ := requirements_read A (u := u) (b := b) (y := y) R.speed hw h₁ h₂
    (h₁.trans_le hl)
  obtain ⟨hbound,hr⟩ := hfit E he
  have hp := (inv_pos.mpr (zero_lt_one.trans_le hK)).trans_le hbound
  let q := ask u b y W E
  have hq : Admissible D.μ read q := R.admissible hb h₁ he hp
  obtain ⟨ha,heq,hp'⟩ := R.ask_event hb h₁ he
  have hf := R.fixed q hq
  have hmass : K⁻¹ ≤ (mass D.μ read q).toReal := by unfold q; rw [hp']; exact hbound
  let T := restrictedDraw read k u b y W E ⁻¹' Hᶜ
  have ht₀ : MeasurableSet T := (restricted_meas R.extract hb hf) hH.1.compl
  obtain ⟨hact,_,hc⟩ := fixed_props hf u
  have hag : ∀ᵐ w ∂D.P.prod (uniforms Unit),
      (D.f w.1,w.2) ∈ T ↔ actual read k q u (D.f w.1,w.2) ∉ H := by
    filter_upwards [hc] with w hw'
    exact (restricted_exact R.extract hb hlocal hw').not
  have hfail := drawn_failure hf ha hH.1 heq hp (hr H hH)
  have hsmall := same_failure ht₀ hact hH.1 hag hfail
  have hT (s) : (box u y r W).Local (fun X => (X,s) ∈ T) := by
    intro X Y hx hy he'
    exact congrArg (fun Z => Z ∈ Hᶜ) (restricted_local R.extract hb ht hw s X Y hx hy he')
  obtain ⟨G,hG,hg,hg₀,hpass⟩ := good_test ht₀ hsmall hT hag
  exact ⟨q,G,H,rfl,strip_sites _ _ _,hq,hmass,R.change q hq,hf,hG,hg,hg₀,hH,hlocal,hpass⟩

end TetrominoDeposition.Sh.A3
