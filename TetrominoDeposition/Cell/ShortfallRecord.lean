/-
Le Chen. A rational cut below each launch of a physical path. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.ShortfallWitness
public import TetrominoDeposition.Cell.ColourJumps
public import TetrominoDeposition.Cell.Rule
public import TetrominoDeposition.Graphical.Cover

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Shortfall

variable {n : Counts} {b : Bits} {t s u : Time} {x y q i c : ℤ}
  {k : ℕ} {e : Bool} {X : ClockField} {a : ℝ} {w : Set Time} {cs : List ℤ}

lemma rational_gap (hn : regular n) (hu : 0 < u) (b : Bits) (y : ℤ) :
    ∃ r : ℚ, cut r < u ∧ ∀ v ∈ Ioo 0 u, cover n (marks b) y v → v ≤ cut r := by
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hu⟩
  obtain ⟨s,hs,hsu⟩ := ((quiet_left hn (marks b) y u).and self_mem_nhdsWithin).exists
  obtain ⟨r,hsr,hru⟩ := exists_rat_btwn (show (s:ℝ) < u from hsu)
  have he : (cut r : ℝ) = r := Real.coe_toNNReal _ (s.val_nonneg.trans hsr.le)
  have h₁ : s < cut r := by change (s:ℝ) < (cut r:ℝ); rwa [he]
  have h₂ : cut r < u := by change (cut r:ℝ) < (u:ℝ); rwa [he]
  exact ⟨r,h₂,fun v hv hc => le_of_not_gt fun h => hs v ⟨h₁.trans h,hv.2⟩ hc⟩

lemma record (hn : regular n) (hp : Route n (marks b) 0 y w cs x q)
    (ht : ∀ v ∈ w, cover n (marks b) y v → v ≤ t) :
    witness (fieldOf n b) cs.length t y q := by
  induction hp generalizing t with
  | stop => rfl
  | @step y w u a g c rest i z hu fire hit _ hc _ ih =>
    have hut := ht u hu ⟨a,g,fire,hit⟩
    obtain ⟨hr,rfl⟩ := fire
    rw [marks,(cell_data _).1,Finset.mem_singleton,sub_eq_zero] at hit
    subst y
    obtain ⟨r,hru,hquiet⟩ := rational_gap hn hr.1 b (a+c)
    let e := b (a,leftLim (n a) u)
    have hm := (((decomposition n hn b).2 e).1 a).2.1
    have hj : ring (stream e n b) a u := (stream_ring hn b e).mpr ⟨hr,rfl⟩
    refine ⟨e,c,r,hc,hru.trans_le hut,(hm.le_leftLim hru).trans_lt
      (hj.2.trans_le (hm hut)),?_⟩
    simp only [marks,sub_self,e,add_sub_cancel_left]
    exact ih hquiet

end Shortfall

end TetrominoDeposition.Cell
