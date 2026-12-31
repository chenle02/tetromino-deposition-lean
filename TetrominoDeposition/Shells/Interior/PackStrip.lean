/-
Le Chen. Rounding within a strip with at most one active launch. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.PackOrder
public import TetrominoDeposition.Shells.Interior.PackLottery
public import TetrominoDeposition.Shells.Interior.CylConfined

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

namespace Pack

open MeasureTheory
open Cell (AxisZ)

variable {ι : Type} {X : AxisZ} {J : Set ℤ} {p : ι → History} {a b : Layer}

structure Strip (X : AxisZ) (J : Set ℤ) (p : ι → History) (a b : Layer) : Prop where
  valid : ∀ i, (p i).Valid X none
  confined : ∀ i, (p i).Confined none J
  first : IsLayer none a
  last : IsLayer none b
  span : ∀ i, (p i).Within a b

def piece (p : ι → History) (a b : Layer) (i : ι) := (p i).restrict a b

variable [Fintype ι] {m : ι → ℝ}

/-- The integral preserves cost. At each level of cumulative mass the chosen
path occupies the corresponding quantile at every layer of the strip. -/
def Round (X : AxisZ) (J : Set ℤ) (m : ι → ℝ) (p : ι → History) (v : ℝ) (a b : Layer) : Prop :=
  ∃ F : ℝ → ℝ, Integrable F ∧
    (∫ t in (0:ℝ)..(∑ i, m i), F t) = (∑ i, m i * ((p i).restrict a b).cost v) ∧
    ∀ t ∈ Ioc 0 (∑ i, m i), ∃ q : History,
      q.Across X none a b ∧ q.Confined none J ∧ F t = q.cost v ∧
      ∀ c ∈ Icc a b, Rank m (fun i => (p i).site c) t (q.site c)

lemma Strip.single (hs : Strip X J p a b) (hx : RegularAxis X) (hc : Cutting X)
    (hm : ∀ i, 0 ≤ m i) (v : ℝ) (ho : OnePost (piece p a b)) : Round X J m p v a b := by
  have hcut (i) := hc.1 (p i) none (hs.valid i) a b hs.first hs.last (hs.span i)
  obtain ⟨F,hf,he,hr⟩ := lottery hm (key_injective (piece p a b))
    (fun i => (piece p a b i).cost v)
  refine ⟨F,hf,he,fun t ht => ?_⟩
  obtain ⟨i,hi,hit⟩ := hr t ht
  refine ⟨piece p a b i,(hcut i).1,
    cyl_restrict hc (hs.valid i) (hs.confined i) hs.first hs.last (hs.span i),hit,?_⟩
  intro c hh
  have heq : (fun j => (p j).site c) = fun j => (piece p a b j).site c :=
    funext fun j => ((hcut j).2 c hh).symm
  rw [heq]
  exact Rank.push hm hi (ho.key_site hx (fun j => (hcut j).1.1) c)

end Pack

end TetrominoDeposition.Shells.Interior
