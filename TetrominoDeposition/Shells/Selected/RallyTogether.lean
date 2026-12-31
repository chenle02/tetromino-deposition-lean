/-
Le Chen. One rightmost winner gives the common site for every priced list. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Selected.RallyMeet
public import TetrominoDeposition.Shells.Selected.RallyBand
public import TetrominoDeposition.Shells.Selected.RallySelection
public import TetrominoDeposition.Shells.Diameter.WideProbe

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Rally

variable {X : AxisZ} {T b B z W h : ℝ} {m : ℕ} {site : Fin m → ℤ} {G : ℤ → ℝ}

lemma together (hcut : Cutting X) (hplan : Planarity X) (he : Choices T X)
    (hT : 0 < T) (hh : h ≤ 0.02*T) (hb : 0 ≤ b) (hbudget : b + 2*z ≤ B)
    (hg : ∀ x, Greatest (slab 0 T X) x (G x))
    (hz : ∀ x ∈ siteWindow 0 W, |G x - G 0| ≤ z)
    (hm : 0 < m) (hs : ListsBand W site) (hf : MeetsOften T h B site (fun _ => 0) X) :
    Together T W b X := by
  obtain ⟨q,hq⟩ := he m hm site (fun _ => 0) true
  have meet {n : ℕ} {u : Fin n → ℤ} {r : Fin n → ℝ} {p : History}
      (hu : ∀ i, u i ∈ siteWindow 0 W)
      (hp : Contender (slab 0 T X) (Free u r) b p) : Twice T p q :=
    twice hT hh hf (band_contender hs hq hbudget hg hz hu hp) hq
  have pass {n : ℕ} {u : Fin n → ℤ} {r : Fin n → ℝ} {p : History}
      (hu : ∀ i, u i ∈ siteWindow 0 W) (hp : Chosen T u r true X p) :
      p.site (centre T) = q.site (centre T) :=
    twice_chosen hcut hplan hT hp hq (meet hu (chosen_contender hp hb))
  refine ⟨q.site (centre T),?_,?_⟩
  · intro x hx
    obtain ⟨p,hp⟩ := he 1 zero_lt_one (fun _ => x) (fun _ => 0) true
    obtain ⟨_,hi⟩ := contender_start (chosen_contender hp hb)
    exact score_identity hcut hT hp hi.symm (pass (fun _ => hx) hp)
  · intro n hn u hu r
    exact ⟨fun p hp => twice_route hcut hT (contender_slab hp) hq (meet hu hp),
      he n hn u r true,fun p hp => pass hu hp⟩

end Rally

end TetrominoDeposition.Shells.Selected
