/-
Le Chen. The clock law of the stored axis (H03). Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.ClockLaw.Associate

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Shells

universe u

theorem clockLawSupply : ClockLawSupply.{u} := by
  rintro ⟨C, mC, hC, hP⟩ α Ω _ P _ N B h
  refine ⟨fun ι _ D hD hd g mg hg => Fresh.separate h ι D hD hd g mg hg,
    fun D _ _ E F mE mF lE iE iF => ?_⟩
  have mS : Measurable (C (-D.lo) 0) :=
    mC.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have ms := Cell.stored_meas h
  have hS : Fresh.Moves D.lo (C (-D.lo) 0) := fun X hX => by
    refine ⟨(hC _ _ X hX).1, fun t z => ?_⟩
    simpa [sub_eq_add_neg] using (hC (-D.lo) 0 X hX).2 t z.1 z.2
  refine Fresh.associate h mS ?_ hS mE mF lE iE iF
  rw [← Measure.map_prod_map P P ms ms]
  exact (hP α Ω P N B h (-D.lo) 0).1

end TetrominoDeposition.Shells
