/-
Le Chen. Persistence of both endpoint connections under insertion. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.Objects
public import TetrominoDeposition.Shells.Diameter.SpliceInsert

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales Shape)

open Diameter (Region)

variable {X Y : AxisZ} {t : ℝ} {z : Cell.Tag}

/-- A new launch can be taken as a rewarded stay without changing
either face of a connection. -/
private lemma bridge_insert_at (h : Cutting X) (h' : Cutting Y)
    (hquiet : ∀ u, ¬ Launch X t u)
    (hnew : ∀ s u, Launch Y s u ↔ Launch X s u ∨ (s = t ∧ u = z))
    {v A : ℝ} {a b : Layer} {i j : ℤ}
    (hp : ∃ p, Endpoints X none a b i j p ∧ p.cost v ≤ A) :
    ∃ p, Endpoints Y none a b i j p ∧ p.cost v ≤ A := by
  obtain ⟨p,⟨hp,hi,hj⟩,hs⟩ := hp
  obtain ⟨q,hq,hx,hy,hr⟩ := Diameter.splice_insert h h' hquiet hnew hp
  refine ⟨q,⟨hq,hx.trans hi,hy.trans hj⟩,le_trans ?_ hs⟩
  rw [History.cost,History.cost,History.duration,History.duration,hq.2.2,hq.2.1,
    hp.2.2,hp.2.1]
  exact sub_le_sub_left (Int.cast_le.mpr hr) _

lemma bridge_increasing (hc : ∀ X, RegularAxis X → Cutting X)
    {S : Scales} {v C a s : ℝ} {u i j : ℤ} {F : Set AxisZ}
    (hf : Reads (Bridges S v C a s u i j) F) (D : Region) : D.Increasing F := by
  intro X Y hX hY t _ z _ hq hn hx
  obtain ⟨h₁,h₂⟩ := (hf.2 X hX).mp hx
  apply (hf.2 Y hY).mpr
  exact ⟨fun l hl x hx => bridge_insert_at (hc X hX) (hc Y hY) hq hn (h₁ l hl x hx),
    fun r hr y hy => bridge_insert_at (hc X hX) (hc Y hY) hq hn (h₂ r hr y hy)⟩

end TetrominoDeposition.Shells.Free
