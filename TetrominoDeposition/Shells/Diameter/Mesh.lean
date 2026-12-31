/-
Le Chen. The all-layer diameter estimate on the original sample space. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.MeshScale
public import TetrominoDeposition.Shells.Diameter.MeshTransfer
public import TetrominoDeposition.Shells.Diameter.Data

@[expose] public section
noncomputable section

open Set Filter MeasureTheory

namespace TetrominoDeposition.Shells.Diameter.Data

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma mesh {d C : ℝ} (hd : d ∈ Ioo (0:ℝ) (min D.S.a (1/4))) (hC : 1 ≤ C) :
    ∀ᶠ M : ℝ in atTop, ∀ s : ℝ, D.S.t₀ ≤ s → ∀ a : ℝ, ∀ n : ℕ,
      ∀ l : Layout n, ∀ r : Fin n → ℝ,
      D.law.real {ω | ∃ p, Contender (slab a (s*M) (D.read ω)) (l.price r) (D.B s) p ∧
        ¬ RangeCost D.S D.v s (M^(eta D.S d)) p} ≤ M^(-1:ℝ) →
      (∀ c ∈ Icc (before a) (after (a+s*M)), IsLayer none c →
        D.law.real {ω | WideAt a (s*M) (D.B s) (M^d*D.W s) c l r (D.read ω)} ≤
          C*M^(-cutExponent D.S d)) →
      D.law.real {ω | Wide a (s*M) (D.B s)
        (M^(-meshExponent D.S d)*D.W (s*M)) l r (D.read ω)} ≤
        (1+4*C)*M^(-meshExponent D.S d) := by
  filter_upwards [mesh_ready D.physical hd] with M hr
  intro s hs a n l r hb hu
  obtain ⟨L,hl,hT,hw⟩ := hr.scale D.physical hd hs
  have hL := zero_lt_one.trans_le (D.physical.t₀_ge.trans (hs.trans hl))
  have hn := (hr.count D.physical hd).1
  let N := meshCount D.S M d
  let B := {ω | ∃ p, Contender (slab a (s*M) (D.read ω)) (l.price r) (D.B s) p ∧
    ¬ RangeCost D.S D.v s (M^(eta D.S d)) p}
  let E := fun c => {ω | WideAt a (s*M) (D.B s) (M^d*D.W s) c l r (D.read ω)}
  let F := fun j => E (meshLeft a L j) ∪ E (meshRight a L j)
  have hf : ∀ j ∈ Finset.range N, D.law.real (F j) ≤ 2*(C*M^(-cutExponent D.S d)) := by
    intro j hj
    obtain ⟨hl,hg,hu'⟩ := mesh_faces a hL hT (Finset.mem_range.mp hj)
    rw [two_mul]
    exact (measureReal_union_le _ _).trans (add_le_add
      (hu _ ⟨hl,hg.trans hu'⟩ (.inl rfl)) (hu _ ⟨hl.trans hg,hu'⟩ (.inr (.inl rfl))))
  refine le_trans (b := D.law.real (B ∪ ⋃ j ∈ Finset.range N, F j)) (measureReal_mono ?_) ?_
  · intro ω he
    by_cases h : ω ∈ B
    · exact .inl h
    · have hh (p : History) (hp : Contender (slab a (s*M) (D.read ω)) (l.price r) (D.B s) p) :
          RangeCost D.S D.v s (M^(eta D.S d)) p :=
        Classical.byContradiction fun hg => h ⟨p,hp,hg⟩
      obtain ⟨j,hj,he'⟩ := mesh_transfer hn hL hT hl hw hh he
      exact .inr (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,he'⟩)
  · refine (measureReal_union_le _ _).trans ((add_le_add hb ?_).trans (hr.loss D.physical hd hC))
    refine (measureReal_biUnion_finset_le (Finset.range N) F).trans
      ((Finset.sum_le_sum hf).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end TetrominoDeposition.Shells.Diameter.Data
