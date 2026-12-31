/-
Le Chen. Finite excess displacement at two ages under failure of strict drop. Book, Chapter
16. B10.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcess.Selection
public import TetrominoDeposition.Cell.PhysicalExcess.Transfer
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical PhysicalExcess

/-- Choose the ages on one model, then transfer both event probabilities
to every marked space, at every deterministic slab and real centre. -/
theorem physicalExcess.{u} : PhysicalExcess.{u} := by
  intro hmod α ha v B hB hf hshort hsp hno d₀ L D e ε ρ T hl hd he hε hρ hρ'
  obtain ⟨S,ms,Q,hQ,A,F,hA⟩ := bits_exist.{u} α
  let _ := ms
  let _ := hQ
  obtain ⟨t,s,hs,ht,hw,hw',ho⟩ := on_model hA hmod ha hB hf hshort hsp hno
    d₀ T hl hd he hε hρ hρ'
  refine ⟨t,s,hs,ht,hw,hw',?_⟩
  intro Ω _ P _ N M hm l hsel w z
  have hs₀ := zero_lt_one.trans_le ((le_max_left _ _).trans hs)
  have hpos : 0 < (l:ℝ) := by
    rcases hsel with rfl|rfl
    · rw [ht]
      positivity
    · exact hs₀
  obtain ⟨hn,heq⟩ := transfer (v := v 0) (w := w) (l := l) (z := z) (L := L)
    (D := D) (e := e) hm hA (hB.1 _ hpos)
  exact ⟨hn, heq.trans_le (ho l hsel z)⟩

end TetrominoDeposition.Cell
