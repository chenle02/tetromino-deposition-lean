/-
Le Chen. Finite endpoint times for trimmed successes. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Transfers.Trim
public import TetrominoDeposition.Shells.Interior.CertFinite
public import TetrominoDeposition.Shells.Diameter.Association

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Transfers

open Cell (AxisZ)
open Interior

variable {v a b r x y : ℝ} {X : AxisZ} {p : History}

private def launchWindow (X : AxisZ) (a b r y : ℝ) : Set ℝ :=
  ⋃ i ∈ siteWindow y r, ⋃ e, {t ∈ Icc a b | Launch X t (i,e)}

private lemma window_finite (hX : RegularAxis X) :
    (launchWindow X a b r y).Finite :=
  (Diameter.site_finite y r).biUnion (fun i _ =>
    Set.finite_iUnion fun e => cert_launch_finite hX (i,e))

private lemma window_mem (hp : Success v a b r x y X p) :
    certTimes p ⊆ launchWindow X a b r y := by
  rintro _ ⟨d,hd,rfl⟩
  obtain ⟨hv,ha,hb,hc,_⟩ := hp
  obtain ⟨hu,e,he⟩ := Selected.action_before hv d hd
  refine mem_iUnion₂.mpr ⟨_,hc _ hu,mem_iUnion.mpr ⟨e,⟨?_,?_⟩,he⟩⟩
  · exact Prod.Lex.monotone_fst _ _ (ha.trans hu.2.1)
  · exact Prod.Lex.monotone_fst _ _ (hu.2.2.trans hb)

/-- Trimming forces the velocity correction into a finite set, uniformly
over all positive thresholds. The two launch times may be equal. -/
lemma limit_durations (hX : RegularAxis X) (v a b r y : ℝ) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ {x : ℝ} {p : History}, Success v a b r x y X p →
      Tight p → v * p.duration ∈ S := by
  let T := launchWindow X a b r y
  have hT : T.Finite := window_finite hX
  refine ⟨⋃ l ∈ T, (fun u => v * (u-l)) '' T,
    hT.biUnion (fun l _ => hT.image (fun u => v * (u-l))),?_⟩
  rintro x p hp ⟨l,u,hl,hu,he,hf⟩
  rw [History.duration,he,hf]
  exact mem_iUnion₂.mpr ⟨l,window_mem hp hl,u,window_mem hp hu,rfl⟩

end TetrominoDeposition.Shells.Transfers
