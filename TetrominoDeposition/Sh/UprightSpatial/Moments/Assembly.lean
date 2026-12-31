/-
Le Chen. I8b, Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Moments.PairClosure
public import TetrominoDeposition.Sh.UprightSpatial.Moments.GainsClosure
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Profile
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Flat
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Vacancy

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

open Upright UprightSpatial.Moments

universe u

/-- Choose the envelope for all orders, keeping the exponent of I8a. -/
lemma UprightSpatial.Moments.countBound (h : Spatial.Positions.{u}) : CountBound.{u} := by
  obtain ⟨lam,hl,hl',H⟩ := h
  choose! G hG hb using H
  exact ⟨lam,G,hl,hl',hG,hb⟩

/-- I8b uses the local tests of I5 for the short and long remaining durations. -/
theorem uprightMomentsFromPositions_of (tests : BarTestsFromScales.{u}) :
    UprightMomentsFromPositions.{u} := by
  intro g s m t e c k l hg h
  let data : Inputs.{u} := ⟨anchorLayer,g,tests g s m t e c,k,l⟩
  have hp := pairFromCount data (countBound h)
  obtain ⟨C,hC⟩ := gainsFromPair data hp (Insertion.vacancy hg)
  obtain ⟨F,hF,hflat⟩ := flat_of_gains scoreMaxima data.layer.2.2.2.1 t l.1 hC
  obtain ⟨b,hb,hprof⟩ := profile_of_flat scoreMaxima m hflat l.2.2
  refine ⟨?_,b,hb,?_⟩
  · exact fun p hq => ⟨F p,hF p hq,fun Ω _ P _ N hN T hT n hn =>
      hflat p hq n hn Ω P N hN T hT⟩
  · exact fun p hq => ⟨F p,hF p hq,fun ν hν hν' => hprof ν hν hν' p hq⟩

end TetrominoDeposition.Sh
