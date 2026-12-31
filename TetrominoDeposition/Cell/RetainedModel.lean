/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ReadOnFilm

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
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable {J : Ω → Film} {Φ : Catalogue → ℝ} {X : FilmL ρ}
  {K : Catalogue → Catalogue → Catalogue} {L' : Film × Film → Film}
  (hc : MarkedClocks α ρ frames flags)

lemma RecordModel.read_mean (hp : RecordModel P ρ J D Φ X) (t s : Time) :
    RecordModel P ρ J D (intervalReadMean P D Φ t s) (projectPiece hc t s X) :=
  hp.revalue ((proj_ae hc t s X).trans
    (hp.film_read (refresh_mp hc t s) (K:=renewPiece t s) (renew_tape t s)).symm)

lemma RecordModel.keep (hp : RecordModel P ρ J D Φ X) (t h l d : Time) :
    RecordModel P ρ J D (retained P D Φ t (h+l+d) h l) (oneEffect hc t h l d X) := by
  let K := fun x y => renewPiece t (h+l+d) x (renewPiece h l y (resumeAt (t+h) x))
  have he := hp.film_read (preserveChild_mp hc t h l d) (K:=K) (fun _ _ => rfl)
  have ha := (keep_ae hc t h l d X).trans he.symm
  have hb := (hp.read_mean hc t (h+l+d)).value
  exact hp.revalue ((Lp.coeFn_sub (keepOne hc t h l d X)
    (projectPiece hc t (h+l+d) X)).trans (ha.sub hb))

omit [IsProbabilityMeasure P] in
lemma RecordModel.trim (hp : RecordModel P ρ J D Φ X) (B : ℝ) :
    RecordModel P ρ J D (trimScore B ∘ Φ) (trimL B X) :=
  hp.revalue ((trim_ae B X).trans (hp.value.mono fun _ h => congrArg (trimScore B) h))

lemma RecordModel.center (hp : RecordModel P ρ J D Φ X) (t h l d : Time) (B : ℝ) :
    RecordModel P ρ J D (clippedChild P D Φ t (h+l+d) h l B)
      (centeredChild hc t h l d B X) := by
  have hv := (hp.keep hc t h l d).trim B
  exact hp.revalue ((Lp.coeFn_sub _ _).trans
    (hv.value.sub (hv.read_mean hc t (h+l+d)).value))

end Chord

end TetrominoDeposition.Cell
