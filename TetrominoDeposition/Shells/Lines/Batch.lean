/-
Le Chen. A finite batch of added launches keeps every lasting event, in particular the
cheap connections of the old clocks. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Pieces

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Common
open Insertion
open GainLinks (Links links_read links_increasing)

variable {X Y : AxisZ} {N : Set (ℝ × Tag)} {A : Set AxisZ}

/-- The added launches keep a lasting event. -/
theorem More.lasting (h : More X Y N) (hx : RegularAxis X)
    (hq : ∀ q ∈ N, ∀ z, ¬ Launch X q.1 z) (hA : Lasting A) (hX : X ∈ A) : Y ∈ A := by
  classical
  let T := h.finite.toFinset.image Prod.fst
  have hT (t : ℝ) (ht : t ∈ T) : ∃ z, (t,z) ∈ N := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨q.2,h.finite.mem_toFinset.mp hq⟩
  let e := T.orderEmbOfFin rfl
  have he (i : Fin T.card) : e i ∈ T := T.orderEmbOfFin_mem rfl i
  choose g hg using fun i : Fin T.card => hT _ (he i)
  let f : ℕ → Point := fun i => if hi : i < T.card then (e ⟨i,hi⟩,g ⟨i,hi⟩) else (0,(0,true))
  have hf (i : ℕ) (hi : i < T.card) : f i = (e ⟨i,hi⟩,g ⟨i,hi⟩) := dite_eq_left hi
  have hd : ∀ i j, i < j → j < T.card → (f i).1 < (f j).1 := by
    intro i j hij hj
    rw [hf i (hij.trans hj),hf j hj]
    exact e.strictMono hij
  have hq' : ∀ i < T.card, ∀ w, ¬ Launch X (0+(f i).1) w := by
    intro i hi w
    rw [zero_add,hf i hi]
    exact hq _ (hg ⟨i,hi⟩) w
  obtain ⟨hm,hr,hr'⟩ := hA.points (u := 0) hx hX hd hq'
  refine hA.same _ _ hr h.regular (fun t z => ?_) hm
  rw [hr',h.new]
  refine or_congr_right ⟨?_,fun hn => ⟨?_,?_⟩⟩
  · rintro ⟨-,i,hi,rfl,rfl⟩
    rw [zero_add,hf i hi]
    exact hg _
  · rintro rfl
    exact Selected.zero_quiet Y z ((h.new _ _).mpr (.inr hn))
  · have ht : t ∈ T := Finset.mem_image.mpr ⟨(t,z),h.finite.mem_toFinset.mpr hn,rfl⟩
    obtain ⟨⟨i,hi⟩,hi'⟩ : t ∈ Set.range e := by
      rw [T.range_orderEmbOfFin rfl]; exact ht
    refine ⟨i,hi,?_,?_⟩
    · rw [zero_add,hf i hi]; exact hi'.symm
    · rw [hf i hi]
      have hn' := hg ⟨i,hi⟩
      rw [hi'] at hn'
      exact congrArg Prod.snd (h.eq_of_time hn hn' rfl)

/-- Cheap connections of the old clocks stay, at no greater cost. -/
theorem More.links (h : More X Y N) (cut : ∀ X, RegularAxis X → Cutting X)
    (hx : RegularAxis X) (hq : ∀ q ∈ N, ∀ z, ¬ Launch X q.1 z) {a s v r : ℝ} {I I' J : Set ℤ}
    (hl : Links a s v r I I' J X) : Links a s v r I I' J Y := by
  obtain ⟨B,hB⟩ := links_read a s v r I I' J
  have hA : Lasting B := ⟨fun X Y hx hy he hX => (hB.2 _ hy).mpr (links_agree
    (fun u _ z _ => he u z) ((hB.2 _ hx).mp hX)),links_increasing cut hB⟩
  exact (hB.2 _ h.regular).mp (h.lasting hx hq hA ((hB.2 _ hx).mpr hl))

end TetrominoDeposition.Shells.Lines
