/-
Le Chen. Compare arbitrary offers with a single zero-offer list on the whole band. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.RallyOffers
public import TetrominoDeposition.Shells.Diameter.GridCover
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Rally

variable {X : AxisZ} {T b B z W : ℝ} {m n : ℕ} {site : Fin m → ℤ}
  {p q : History} {other : Fin n → ℤ} {r : Fin n → ℝ} {G : ℤ → ℝ}

def ListsBand (W : ℝ) (site : Fin m → ℤ) : Prop :=
  (∀ i, site i ∈ siteWindow 0 W) ∧ (∀ x ∈ siteWindow 0 W, ∃ i, site i = x)

lemma band_list (hW : 0 ≤ W) :
    ∃ m : ℕ, 0 < m ∧ ∃ site : Fin m → ℤ, ListsBand W site := by
  have he (x : ℤ) : x ∈ grid W ↔ x ∈ siteWindow 0 W := by
    rw [grid_mem,siteWindow,mem_ofPred_eq,sub_zero]
  have hz : (0:ℤ) ∈ grid W := grid_mem.mpr (by simpa using hW)
  let e := (grid W).equivFin
  refine ⟨_,Finset.card_pos.mpr ⟨_,hz⟩,fun i => (e.symm i).val,
    fun i => (he _).mp (e.symm i).property,?_⟩
  intro x hx
  let i : ↥(grid W) := ⟨x,(he _).mpr hx⟩
  exact ⟨e i,congrArg Subtype.val (e.symm_apply_apply i)⟩

lemma band_contender (hs : ListsBand W site)
    (hq : Chosen T site (fun _ => 0) true X q) (hb : b + 2*z ≤ B)
    (hg : ∀ x, Greatest (slab 0 T X) x (G x))
    (hz : ∀ x ∈ siteWindow 0 W, |G x - G 0| ≤ z)
    (ho : ∀ i, other i ∈ siteWindow 0 W)
    (hp : Contender (slab 0 T X) (Free other r) b p) :
    Contender (slab 0 T X) (Free site (fun _ => 0)) B p := by
  obtain ⟨i,hi⟩ := contender_start hp
  have hx : p.start ∈ siteWindow 0 W := hi ▸ ho i
  obtain ⟨j,hj⟩ := hs.2 _ hx
  obtain ⟨a,u,hm,hu,ha⟩ := chosen_winner hq
  obtain ⟨hslab,k,hk,rfl⟩ := scored.mp hu
  have hy : q.start ∈ siteWindow 0 W := hk ▸ hs.1 k
  have hq' : (q.reward:ℝ) ≤ G q.start := (hg q.start).2 ⟨q,hslab,rfl,rfl⟩
  obtain ⟨w,hw,hstart,hw'⟩ := (hg p.start).1
  have hown := contender_own hp hw hstart
  obtain ⟨_,⟨_,_,_,hscore,_⟩,_⟩ := hp
  refine (contender_at hm).mpr ⟨(p.reward:ℝ),scored.mpr ⟨hscore.1,j,hj,?_⟩,?_⟩
  · exact (zero_add _).symm
  · linarith only [ha,hb,hw',hown,hq',(abs_le.mp (hz _ hx)).1,(abs_le.mp (hz _ hy)).2]

end Rally

end TetrominoDeposition.Shells.Selected
