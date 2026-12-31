/-
Le Chen. Strict drop of the physical inverse scale at a fixed multiple. Book, Chapter 16
(P:tt-ratios).
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDrop.Selection
public import TetrominoDeposition.Cell.PhysicalStrictDrop.Limit

@[expose] public section

namespace TetrominoDeposition.Cell

open PhysicalStrictDrop

/-- Failure of the drop forces a strict loss at one fixed tilt on every
multiple of the selected age. The inverse equation forbids that loss. -/
theorem physicalStrictDrop.{u} : PhysicalStrictDrop.{u} := by
  intro m α ha v B pb fb sf sm
  by_contra hno
  obtain ⟨t,ζ,p,l,θ,δ,r,G,ht,hz,hp,hl,hθ,hr,hr',heq,hg,loss⟩ :=
    select_age m ha pb fb sf sm hno
  obtain ⟨Ω,ms,P,mp,N,M,hm⟩ := bits_exist.{u} α
  obtain ⟨_,_,_,_,_,hf⟩ := fb.1
  have hv := (hf Ω P N M hm).1
  have hc := cell_convex hm
  rw [hv] at hc
  have hb := pb.1 t ht
  have hi := speed_bound hm hv hg (loss Ω P N M hm) ht hb hz hl hθ hr heq
  have lo := speed_lower hc ht hb (pb.2.2.2.2.1 t ht) hp
  exact (Real.log_neg hr hr').not_ge ((mul_nonneg hθ.le lo).trans hi)

end TetrominoDeposition.Cell
