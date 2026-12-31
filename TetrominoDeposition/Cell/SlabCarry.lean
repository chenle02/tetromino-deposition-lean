/-
Le Chen. A path of one clock field is a path of another that has the same launches near it,
and disjoint sets of launches stay disjoint. Used for the tests of one slab, Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerDisjointConsumerTarget
public import TetrominoDeposition.Graphical.Depth
public import TetrominoDeposition.Graphical.Cover

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Cell

open Graphical DisjCert

namespace Slab

variable {n n' : Counts} {b b' : Marks} {s₀ s t : Time}

/-- The index of the launch at a site and a time. -/
def launchKey (n : Counts) (p : ℤ × Time) : Key := (p.1,leftLim (n p.1) p.2)

lemma launchKey_inj (hn : ∀ a, Monotone (n a)) {p q : ℤ × Time} (hp : ring n p.1 p.2)
    (hq : ring n q.1 q.2) (h : launchKey n p = launchKey n q) : p = q := by
  obtain ⟨a,u⟩ := p
  obtain ⟨c,v⟩ := q
  obtain ⟨rfl,h₂⟩ := Prod.mk.inj h
  dsimp only at hp hq h₂
  have hm := hn a
  rcases lt_trichotomy u v with g | rfl | g
  · have := hm.le_leftLim g
    have := hp.2
    omega
  · rfl
  · have := hm.le_leftLim g
    have := hq.2
    omega

/-- The two fields have the same launches with the same marks within r of y, at
the times in w. -/
def Alike (n n' : Counts) (b b' : Marks) (y r : ℤ) (w : Set Time) : Prop :=
  ∀ a, |a - y| ≤ r → ∀ u ∈ w, ∀ g, fires n b a u g ↔ fires n' b' a u g

lemma Alike.symm {y r : ℤ} {w : Set Time} (h : Alike n n' b b' y r w) : Alike n' n b' b y r w :=
  fun a ha u hu g => (h a ha u hu g).symm

lemma Alike.mono {y y' r r' : ℤ} {w w' : Set Time} (h : Alike n n' b b' y r w)
    (hr : |y' - y| + r' ≤ r) (hw : w' ⊆ w) : Alike n n' b b' y' r' w' := by
  intro a ha u hu g
  refine h a ?_ u (hw hu) g
  have := abs_sub_le a y' y
  linarith

lemma Alike.cover {y r x : ℤ} {w : Set Time} (h : Alike n n' b b' y r w) (hx : |x - y| + 3 ≤ r)
    {u : Time} (hu : u ∈ w) : cover n b x u ↔ cover n' b' x u := by
  have near : ∀ {a : ℤ} {g : Mark}, x - a ∈ footprint g → |a - y| ≤ r := by
    intro a g hg
    have := Finset.mem_Icc.1 (footprint_range g _ hg)
    have e : |a - x| ≤ 3 := abs_le.2 (by omega)
    have := abs_sub_le a x y
    linarith
  exact ⟨fun ⟨a,g,hf,hg⟩ => ⟨a,g,(h a (near hg) u hu g).1 hf,hg⟩,
    fun ⟨a,g,hf,hg⟩ => ⟨a,g,(h a (near hg) u hu g).2 hf,hg⟩⟩

/-- A path on w, a part of the window W of a search of depth below k. It uses a
finite set Z of launches in both fields, and k' steps of the search are left. -/
theorem used_carry {S : Finset Key} {y x q : ℤ} {cs : List ℤ} {w : Set Time}
    (h : UsedKeys n b s S y w cs x q) :
    ∀ {k : ℕ} {W : Set Time}, s₀ ≤ s → w ⊆ Ioi s → w ⊆ W → W ⊆ Ioc s₀ t →
      ¬ chain n s₀ k y W → Alike n n' b b' y (4*k) (Ioc s₀ t) →
      ∃ (Z : Finset (ℤ × Time)) (k' : ℕ),
        S = Z.image (launchKey n) ∧
        (∀ p ∈ Z, ∃ g, fires n b p.1 p.2 g ∧ fires n' b' p.1 p.2 g) ∧
        UsedKeys n' b' s (Z.image (launchKey n')) y w cs x q ∧
        |x - y| + 4*k' ≤ 4*k ∧ (∀ v ∈ W, v ≤ s → ¬ chain n s₀ k' x {v}) := by
  classical
  induction h with
  | @stop x w none =>
    intro k W _ _ hwW hW hc hal
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun g => hc (by rw [g]; trivial)
    refine ⟨∅,k,by simp,by simp,?_,by simp,fun v hv _ g => hc (chain_mono g (by simpa using hv))⟩
    rw [Finset.image_empty]
    refine .stop fun u hu g => none u hu ((hal.cover ?_ (hW (hwW hu))).2 g)
    rw [sub_self, abs_zero]; omega
  | @step x w u a g c rest y z S hu fire hit last read _ ih =>
    intro k W hs hws hwW hW hc hal
    obtain ⟨k,rfl⟩ : ∃ l, k = l + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun g => hc (by rw [g]; trivial)
    have hj := footprint_range g _ hit
    have hc' := readers_range read
    have hj' := Finset.mem_Icc.1 hj
    have hc'' := Finset.mem_Icc.1 hc'
    have near : |a - x| ≤ 4*((k+1 : ℕ):ℤ) := abs_le.2 (by push_cast; omega)
    have step : |(a + c) - x| ≤ 4 := abs_le.2 (by omega)
    have huW := hwW hu
    have hut := hW huW
    have hsu : s < u := hws hu
    have next : ¬ chain n s₀ k (a+c) (Ioo s₀ u) := by
      intro g'
      refine hc ⟨u,huW,x-a,hj,?_,c,hc',?_⟩
      · rw [sub_sub_cancel]; exact fire.1
      · rw [sub_sub_cancel]; exact g'
    obtain ⟨Z,k',hS,hZ,hU,hk,hv⟩ := ih hs (fun v hv => hv.1)
      (Ioo_subset_Ioo_left hs) (fun v hv => ⟨hv.1,hv.2.le.trans hut.2⟩) next
      (hal.mono (by push_cast; linarith) Subset.rfl)
    refine ⟨insert (a,u) Z,k',?_,?_,?_,?_,fun v hvW hvs => hv v ⟨(hW hvW).1,hvs.trans_lt hsu⟩ hvs⟩
    · rw [Finset.image_insert, ← hS]; rfl
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact ⟨g,fire,(hal a near u hut g).1 fire⟩
      · exact hZ p hp
    · rw [Finset.image_insert]
      refine .step hu ((hal a near u hut g).1 fire) hit (fun v hv hcov => ?_) read hU
      exact last v hv ((hal.cover (by rw [sub_self, abs_zero]; push_cast; omega)
        (hW (hwW hv))).2 hcov)
    · have := abs_sub_le y (a+c) x
      push_cast; linarith

/-- Disjoint sets of launches stay disjoint. -/
lemma carry_disjoint (hn' : ∀ a, Monotone (n' a)) {Z₁ Z₂ : Finset (ℤ × Time)}
    (h₁ : ∀ p ∈ Z₁, ∃ g, fires n b p.1 p.2 g ∧ fires n' b' p.1 p.2 g)
    (h₂ : ∀ p ∈ Z₂, ∃ g, fires n b p.1 p.2 g ∧ fires n' b' p.1 p.2 g)
    (hd : Disjoint (Z₁.image (launchKey n)) (Z₂.image (launchKey n))) :
    Disjoint (Z₁.image (launchKey n')) (Z₂.image (launchKey n')) := by
  classical
  rw [Finset.disjoint_left] at hd ⊢
  intro κ hκ₁ hκ₂
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.1 hκ₁
  obtain ⟨q,hq,e⟩ := Finset.mem_image.1 hκ₂
  obtain ⟨_,_,f₁⟩ := h₁ p hp
  obtain ⟨_,_,f₂⟩ := h₂ q hq
  have := launchKey_inj hn' f₂.1 f₁.1 e
  subst this
  exact hd (Finset.mem_image_of_mem _ hp) (Finset.mem_image_of_mem _ hq)

end Slab

end TetrominoDeposition.Cell
