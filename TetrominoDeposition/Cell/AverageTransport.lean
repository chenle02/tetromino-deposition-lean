/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RecordModel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y z p c A C S Y π : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}

variable {J : Ω → Film} {D : Ω → Catalogue} {B : Catalogue → ℝ} {X : FilmL ρ}
  {L : Film × Film → Film} {Z : Ω × Ω → ℝ}

variable (hc : MarkedClocks α ρ frames flags)

lemma pull_section (hj : MeasurePreserving J P ρ)
    (hl : MeasurePreserving L (ρ.prod ρ) ρ)
    (he : Z =ᵐ[P.prod P] fun p => X (L (J p.1,J p.2))) :
    (fun ω => ∫ ω', Z (ω,ω') ∂P) =ᵐ[P]
      (fun ω => ∫ g, X (L (J ω,g)) ∂ρ) := by
  have hi : Integrable (fun p => X (L p)) (ρ.prod ρ) :=
    ((Lp.memLp X).comp_measurePreserving hl).integrable one_le_two
  refine (section_congr he).trans ?_
  filter_upwards [hj.quasiMeasurePreserving.ae hi.prod_right_ae] with ω hw
  exact (ramp_pull hj (F:=fun g => X (L (J ω,g))) hw.aemeasurable).integral_eq

lemma RecordModel.piece (hp : RecordModel P ρ J D B X) (t s : Time) :
    pieceMean P D B t s =ᵐ[P] ⇑(projectPiece hc t s X) ∘ J := by
  have hm := refresh_mp hc t s
  have hh := hp.pull_pair hm (K:=renewPiece t s) (renew_tape t s)
  exact (pull_section hp.law hm hh).trans
    (hp.law.quasiMeasurePreserving.ae (proj_ae hc t s X).symm)

lemma RecordModel.child (hp : RecordModel P ρ J D B X) (t h l d : Time) :
    childEffect P D B t (h+l+d) h l =ᵐ[P] ⇑(oneEffect hc t h l d X) ∘ J := by
  let K := fun x y => renewPiece t (h+l+d) x (renewPiece h l y (resumeAt (t+h) x))
  have hm := preserveChild_mp hc t h l d
  have hh := hp.pull_pair hm (K:=K) (fun _ _ => rfl)
  have ha := (pull_section hp.law hm hh).trans
    (hp.law.quasiMeasurePreserving.ae (keep_ae hc t h l d X).symm)
  have hb := hp.piece hc t (h+l+d)
  have he := Lp.coeFn_sub (keepOne hc t h l d X) (projectPiece hc t (h+l+d) X)
  filter_upwards [ha,hb,hp.law.quasiMeasurePreserving.ae he] with ω hx hy hz
  exact (congrArg₂ (· - ·) hx hy).trans hz.symm

end Chord

end TetrominoDeposition.Cell
