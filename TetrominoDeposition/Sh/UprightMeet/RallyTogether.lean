/-
Le Chen. I10i, P:sh-bar-count V.4. One centre site before all offers in the band. Book,
Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.RallyIdentity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Cell (AxisZ)
open Shells
open Shells.Diameter (slab)

open Selected.Rally (ListsBand Twice)

variable {X : AxisZ} {T h b L W : ℝ} {m : ℕ} {site : Fin m → ℤ} {G : ℤ → ℝ}

lemma band_near {n : ℕ} {other : Fin n → ℤ} {r : Fin n → ℝ} {p q : History}
    (hs : ListsBand W site) (hq : Chosen T site (fun _ => 0) true X q)
    (hg : ∀ x ∈ siteWindow 0 W, BestFrom (slab 0 T X) x (G x))
    (hz : ∀ x ∈ siteWindow 0 W, ∀ y ∈ siteWindow 0 W, G x - G y ≤ L - b)
    (ho : ∀ i, other i ∈ siteWindow 0 W)
    (hp : Near X 0 T (Free other r) b p) :
    Near X 0 T (Free site (fun _ => 0)) L p := by
  obtain ⟨i,hi⟩ := near_start hp
  have hx : p.start ∈ siteWindow 0 W := hi ▸ ho i
  obtain ⟨j,hj⟩ := hs.2 _ hx
  obtain ⟨hslab,s,M,hu,hm,ha⟩ := hq.1
  obtain ⟨k,hk,rfl⟩ := price_iff.mp hu
  have hy : q.start ∈ siteWindow 0 W := hk ▸ hs.1 k
  have hq' : pay q ≤ G q.start := (hg _ hy).2 ⟨q,hslab,rfl,rfl⟩
  obtain ⟨w,hw,hstart,hw'⟩ := (hg _ hx).1
  have hown := near_own hp hw hstart
  refine ⟨hp.1,pay p,M,price_iff.mpr ⟨j,hj,(zero_add _).symm⟩,hm,?_⟩
  linarith only [ha,hq',hw',hown,hz _ hy _ hx]

lemma together (hx : RegularAxis X) (hf : FiniteSearch X)
    (hT : 0 < T) (hh : h ≤ 0.02*T) (hb : 0 ≤ b)
    (hg : ∀ x ∈ siteWindow 0 W, BestFrom (slab 0 T X) x (G x))
    (hz : ∀ x ∈ siteWindow 0 W, ∀ y ∈ siteWindow 0 W, G x - G y ≤ L - b)
    (hs : ListsBand W site) (hm : MeetsOften T h L site (fun _ => 0) X) :
    Together T W b X := by
  obtain ⟨q,hq⟩ := hm.1 true
  have meet {n : ℕ} {u : Fin n → ℤ} {r : Fin n → ℝ} {p : History}
      (hu : ∀ i, u i ∈ siteWindow 0 W)
      (hp : Near X 0 T (Free u r) b p) : Twice T p q :=
    twice hT hh hm (band_near hs hq hg hz hu hp) hq
  have pass {n : ℕ} {u : Fin n → ℤ} {r : Fin n → ℝ} {p : History}
      (hu : ∀ i, u i ∈ siteWindow 0 W) (hp : Chosen T u r true X p) :
      p.site (centre T) = q.site (centre T) :=
    twice_chosen hT hp hq (meet hu (chosen_near hp hb))
  refine ⟨q.site (centre T),?_,?_⟩
  · intro x hxin
    have hu : ∀ _ : Fin 1, x ∈ siteWindow 0 W := fun _ => hxin
    obtain ⟨p,hp⟩ := chosen_exists (site := fun _ : Fin 1 => x) hx hf hg
      zero_lt_one hu (fun _ => 0)
    obtain ⟨_,hi⟩ := near_start hp.1
    exact score_identity hT hp hi.symm (pass (u := fun _ : Fin 1 => x) hu hp)
  · intro n hn u hu r
    exact ⟨fun p hp => twice_route hT hp.1 hq (meet hu hp),
      chosen_exists hx hf hg hn hu r,fun p hp => pass hu hp⟩

end TetrominoDeposition.Sh.Upright.Trace.Meet
