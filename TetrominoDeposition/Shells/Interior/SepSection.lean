/-
Le Chen. A covered first field leaves only finitely many interval tests. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.SepSingle

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Copies)
open Diameter (Data)
open MeasureTheory

lemma sep_section {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
    {M : ℕ} {a t y w d h c : ℝ} {X : AxisZ} {A : Set Copies}
    (ha : ReadsPair (fun z => Near h (Mid a t y w d z.1) (Mid a t y w d z.2)) A)
    (hs : ∀ z E, Reads (sepHit a t y w d h z) E → D.μ.real E ≤ c)
    (hx : RegularAxis X) (hc : Covered M h (Mid a t y w d X)) :
    D.μ.real {Y | (X,Y) ∈ A} ≤ M*c := by
  obtain ⟨L,hL⟩ := hc
  choose E he using fun i => sep_hit_reads a t y w d h (L i)
  have ht : D.μ.real (⋃ i, E i) ≤ M*c := by
    refine (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum fun i _ => hs _ _ (he i)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine le_trans ?_ ht
  have hm : MeasurableSet {Y | (X,Y) ∈ A} := ha.1.preimage measurable_prodMk_left
  rw [D.transport hm,
    D.transport (MeasurableSet.iUnion fun i => (he i).1)]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hy h
  obtain ⟨i,hi,j,hj,hd⟩ := (ha.2 (X,D.read ω) hx hy.1).mp h
  obtain ⟨q,hl,hr⟩ := hL i hi
  refine mem_iUnion.mpr ⟨q,(he q).2 _ hy.1 |>.mpr ⟨j,hj,?_⟩⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp hd
  rw [abs_le]
  constructor <;> linarith only [hl,hr,h₁,h₂]

end TetrominoDeposition.Shells.Interior
