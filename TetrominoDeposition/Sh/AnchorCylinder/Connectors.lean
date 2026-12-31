/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Section

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

open AnchorPanel

namespace Bands

variable {L R : Weights} {n : Counts} {p q : History}
  {a b c d v h g : ℝ} {I J : Set ℤ}

open LocalPrice

variable {s t l r : Layer} {i j x y : ℤ} {f m : Counts}

/-- The clocks in the central third are absent from this price. -/
def links (m : Counts) (s t l r : Layer) (i j x y : ℤ) : Set ℝ :=
  {z | ∃ u w, path m s l u ∧ path m r t w ∧ u.start = i ∧ u.finish = x ∧
    w.start = y ∧ w.finish = j ∧ z = pay u + pay w}

lemma links_finite (hm : good m) : (links m s t l r i j x y).Finite := by
  refine (((paths_finite hm s l i).prod (paths_finite hm r t y)).image
    (fun z => pay z.1 + pay z.2)).subset ?_
  rintro _ ⟨u,w,hu,hw,hi,_,hy,_,rfl⟩
  exact ⟨(u,w),⟨⟨hu,hi⟩,hw,hy⟩,rfl⟩

def bestLinks (I : Set ℤ) (m : Counts) (s t l r : Layer) (i j x y : ℤ) (z : ℝ) :=
  x ∈ I ∧ y ∈ I ∧ IsGreatest (links m s t l r i j x y) z

lemma link_list (hi : I.Finite) (m : Counts) (s t l r : Layer) (i j : ℤ) :
    ∃ (k : ℕ) (e : Fin k → ℤ × ℤ) (v : Fin k → ℝ),
      (∀ u, (e u).1 ∈ I ∧ (e u).2 ∈ I) ∧ lists (bestLinks I m s t l r i j) e v :=
  finite_list _ hi (fun _ _ _ h => ⟨h.1,h.2.1⟩) (fun _ _ _ _ h h' => h.2.2.unique h'.2.2)

variable {k : ℕ} {e : Fin k → ℤ × ℤ} {π : Fin k → ℝ}

lemma priced_finite (hf : good f) (a b : ℝ) (e : Fin k → ℤ × ℤ) (π : Fin k → ℝ) :
    {z | ∃ u, Priced f a b e π u z}.Finite := by
  refine (Set.finite_iUnion (fun j => (paths_finite hf (before a) (after (a+b)) (e j).1).image
    (fun u => π j + pay u))).subset ?_
  rintro _ ⟨u,hu,j,hj,rfl⟩
  exact mem_iUnion.mpr ⟨j,u,⟨hu,congrArg Prod.fst hj⟩,rfl⟩

lemma rival (hp : Own n s t h p) (hs : Splice n m f a (a+b)) (ha : a ≤ 0)
    (hb : a+b ≤ 0) (ht : t ≤ post 0)
    (hl : lists (bestLinks I m s t (before a) (after (a+b)) p.start p.finish) e π)
    {z : ℝ} (hq : Priced f a b e π q z) : z ≤ pay p + h := by
  obtain ⟨hq,i,hi,rfl⟩ := hq
  have hz := (hl _ _ _).mpr ⟨i,hi,rfl⟩
  obtain ⟨u,w,hu,hw,hi',hx,hy,hj,hcost⟩ := hz.2.2.1
  obtain ⟨huq,hf,_⟩ := glue ((hs.front ha).mpr hu) ((hs.middle hb).mpr hq) hx
  obtain ⟨hv,hf',_⟩ := glue huq ((hs.back ht).mpr hw) (hf.trans hy.symm)
  have hu' := hp.2 _ hv hi' (hf'.trans hj)
  rw [pay_join,pay_join] at hu'
  linarith

/-- Improving the middle piece, including both exterior rewards, cannot
gain more than the original slack at the path's own endpoints. -/
theorem middle_near (hp : Own n s t h p) (hs : Splice n m f a (a+b))
    (ha : a ≤ 0) (hb : a+b ≤ 0) (ht : t ≤ post 0)
    (hl : lists (bestLinks I m s t (before a) (after (a+b)) p.start p.finish) e π)
    (h₁ : p.On none (before a)) (h₂ : p.On none (after (a+b)))
    (hle : before a ≤ after (a+b)) (hx : p.site (before a) ∈ I) (hy : p.site (after (a+b)) ∈ I) :
    ∃ w, AnchorPanel.Near f a b e π h w ∧
      ∀ c ∈ Icc (before a) (after (a+b)), w.site c = p.site c := by
  obtain ⟨u,w,z,hu,hw,hz,hu₁,hu₂,hw₁,hw₂,hz₁,hz₂,he,hc⟩ := split hp.1 h₁ h₂ hle
  have hmem : pay u + pay z ∈ links m s t (before a) (after (a+b))
      p.start p.finish w.start w.finish :=
    ⟨u,z,(hs.front ha).mp hu,(hs.back ht).mp hz,hu₁,hu₂.trans hw₁.symm,
      hz₁.trans hw₂.symm,hz₂,rfl⟩
  obtain ⟨v,hv,hmax⟩ := Set.exists_max_image _ id (links_finite hs.2.1) ⟨_,hmem⟩
  obtain ⟨i,hi,hvi⟩ := (hl w.start w.finish v).mp
    ⟨hw₁.symm ▸ hx,hw₂.symm ▸ hy,hv,fun _ hm => hmax _ hm⟩
  have hw' : Priced f a b e π w (v + pay w) :=
    ⟨(hs.middle hb).mp hw,i,hi,by rw [hvi]⟩
  obtain ⟨M,⟨q,hq⟩,hM⟩ := Set.exists_max_image _ id (priced_finite hs.2.2.1 a b e π)
    ⟨_,w,hw'⟩
  refine ⟨w,⟨_,M,hw',⟨⟨q,hq⟩,fun _ hh => hM _ hh⟩,?_⟩,hc⟩
  have hcost : pay u + pay z ≤ v := hmax _ hmem
  linarith [rival hp hs ha hb ht hl hq]

end Bands
end TetrominoDeposition.Sh.AnchorCylinder
