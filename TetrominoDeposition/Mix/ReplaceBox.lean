/-
Le Chen. The replacement of a box changes every continuation
value by at most the size of the tests, and keeps a contact at a larger allowance. The box may
end below the cut of the contact. Book, Chapter 19, proof of L:mix-a14, "Replay a winner up to
just before its first removed launch".

Ages run backwards along a path. The box is the ages [a,b] and the sites within W of x₀. The tests
are read down to an age A ≤ a, where the best continuations are smooth in space.
-/
module

public import TetrominoDeposition.Mix.SlabRoutes
public import TetrominoDeposition.Mix.TouchTarget

@[expose] public section
noncomputable section

open Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good ring)

variable {d : ℝ} {n n' : Counts} {w w' : Noise} {A a b r t T : Time} {e : Bool} {x x₀ y : ℤ}
  {c : List ℤ} {q W K G h p : ℝ} {m : ℕ}

/-- Two inputs that differ in a box only. From the sites of the box no path of either input moves
or earns more than K down to the age A, and there the best old rewards vary by at most G. -/
structure BoxPair (d : ℝ) (n n' : Counts) (w w' : Noise) (A a b : Time) (x₀ : ℤ) (W K G : ℝ) :
    Prop where
  old : good n
  new : good n'
  oldPath : ∀ i, IsCadlag (w i)
  newPath : ∀ i, IsCadlag (w' i)
  below : A ≤ a
  size : 0 ≤ K
  same : SameOutside a b x₀ W n n' w w'
  oldTest : ∀ x : ℤ, |(x:ℝ) - x₀| ≤ W → ∀ t ∈ Icc A b, ∀ (e : Bool) (c : List ℤ) (y : ℤ) (q : ℝ),
    NoiseRoute d n w A e t x c y q → |(y:ℝ) - x| ≤ K ∧ |q| ≤ K
  newTest : ∀ x : ℤ, |(x:ℝ) - x₀| ≤ W → ∀ t ∈ Icc A b, ∀ (e : Bool) (c : List ℤ) (y : ℤ) (q : ℝ),
    NoiseRoute d n' w' A e t x c y q → |(y:ℝ) - x| ≤ K ∧ |q| ≤ K
  range : ∀ y z : ℤ, |(y:ℝ) - x₀| ≤ W + K → |(z:ℝ) - x₀| ≤ W + K →
    layerBest d n w true A y ≤ layerBest d n w true A z + G

lemma SameOutside.symm (h : SameOutside a b x₀ W n n' w w') : SameOutside a b x₀ W n' n w' w :=
  ⟨fun z v hv => (h.1 z v hv).symm,fun z s t hst hv => (h.2 z s t hst hv).symm⟩

/-- Below the box the best rewards are the same. -/
lemma BoxPair.low (P : BoxPair d n n' w w' A a b x₀ W K G) (ht : t ≤ a) (hb : before e 0 t)
    (x : ℤ) : layerBest d n' w' e t x = layerBest d n w e t x := by
  unfold layerBest
  congr 1
  ext q
  refine exists_congr fun c => exists_congr fun i => ⟨fun k => ?_,fun k => ?_⟩
  · exact k.same P.newPath P.oldPath
      (fun z v _ hv => (P.same.1 z v (Or.inr (Or.inl hv))).symm)
      (fun z s t _ hst ht => (P.same.2 z s t hst (Or.inr (Or.inl ht))).symm) hb ht
  · exact k.same P.oldPath P.newPath (fun z v _ hv => P.same.1 z v (Or.inr (Or.inl hv)))
      (fun z s t _ hst ht => P.same.2 z s t hst (Or.inr (Or.inl ht))) hb ht

/-- The roles of the two inputs can be exchanged. -/
lemma BoxPair.symm (P : BoxPair d n n' w w' A a b x₀ W K G) :
    BoxPair d n' n w' w A a b x₀ W K G where
  old := P.new
  new := P.old
  oldPath := P.newPath
  newPath := P.oldPath
  below := P.below
  size := P.size
  same := P.same.symm
  oldTest := P.newTest
  newTest := P.oldTest
  range y z hy hz := by
    rw [P.low (e := true) P.below (zero_le (a := A)) y,
      P.low (e := true) P.below (zero_le (a := A)) z]
    exact P.range y z hy hz

/-- From a site of the box: down to A both inputs earn at most K, and there the best rewards
differ by at most G. -/
lemma BoxPair.inside (P : BoxPair d n n' w w' A a b x₀ W K G) (hx : |(x:ℝ) - x₀| ≤ W)
    (hAt : A < t) (ht : t ≤ b) (k : NoiseRoute d n' w' 0 e t x c y q) :
    q ≤ layerBest d n w e t x + (2*K + G) := by
  have hK := P.size
  have hb := before_lt (e := e) hAt
  obtain ⟨z,c₁,c₂,q₁,q₂,rfl,rfl,h₁,h₂⟩ := k.cut_at hb (zero_le (a := A))
  obtain ⟨hz,hq₁⟩ := P.newTest x hx t ⟨hAt.le,ht⟩ e c₁ z q₁ h₁
  have h3 := (layer_spec P.new d w' true A z).2 _ _ _ h₂
  rw [P.low (e := true) P.below (zero_le (a := A))] at h3
  obtain ⟨c',i,h4⟩ := (layer_spec P.old d w e t x).1
  obtain ⟨z',c₃,c₄,q₃,q₄,-,-,h5,-⟩ := h4.cut_at hb (zero_le (a := A))
  obtain ⟨hz',hq₃⟩ := P.oldTest x hx t ⟨hAt.le,ht⟩ e c₃ z' q₃ h5
  have h6 := layer_ge P.old h5 hb
  have near : ∀ v : ℤ, |(v:ℝ) - x| ≤ K → |(v:ℝ) - x₀| ≤ W + K := fun v hv => by
    calc |(v:ℝ) - x₀| = |((x:ℝ) - x₀) + (v - x)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hx hv)
  have h7 := P.range z z' (near z hz) (near z' hz')
  linarith [(abs_le.1 hq₁).2, (abs_le.1 hq₃).1]

/-- A path of the new input earns at most 2K + G more than the best of the old one. -/
lemma BoxPair.route (P : BoxPair d n n' w w' A a b x₀ W K G) (hG : 0 ≤ G)
    (k : NoiseRoute d n' w' 0 e t x c y q) (hb : before e 0 t) (ht : t ≤ b) :
    q ≤ layerBest d n w e t x + (2*K + G) := by
  have hK := P.size
  induction k with
  | @stop e t x no =>
    rcases le_or_gt t a with hta | hat
    · have h1 := (layer_spec P.new d w' e t x).2 _ _ _ (.stop no)
      rw [P.low hta hb] at h1
      linarith
    by_cases hx : |(x:ℝ) - x₀| ≤ W
    · exact P.inside hx (P.below.trans_lt hat) ht (.stop no)
    · have h1 : topValue e (w' x) t - w' x 0 = topValue e (w x) t - w x 0 :=
        (top_same (P.oldPath x) (P.newPath x) hb fun v hv _ =>
          P.same.2 x 0 v hv (Or.inl (not_le.1 hx))).symm
      have h2 := (layer_spec P.old d w e t x).2 _ _ _ (.stop fun v hv hr => no v hv
        ((P.same.1 x v (Or.inl (not_le.1 hx))).1 hr))
      rw [h1]
      linarith
  | @step e t x u i rest y q hu hit last hi tail ih =>
    have hu' := window_bounds hu
    rcases le_or_gt t a with hta | hat
    · have h1 := (layer_spec P.new d w' e t x).2 _ _ _ (.step hu hit last hi tail)
      rw [P.low hta hb] at h1
      linarith
    by_cases hx : |(x:ℝ) - x₀| ≤ W
    · exact P.inside hx (P.below.trans_lt hat) ht (.step hu hit last hi tail)
    · have hr : ∀ v, ring n x v ↔ ring n' x v := fun v => P.same.1 x v (Or.inl (not_le.1 hx))
      have h1 : topValue e (w' x) t - w' x u = topValue e (w x) t - w x u :=
        (top_same (P.oldPath x) (P.newPath x) (window_before hu) fun v hv _ =>
          P.same.2 x u v hv (Or.inl (not_le.1 hx))).symm
      have h2 := layer_step P.old (d := d) (w := w) hu ((hr u).2 hit)
        (fun v hv hg => last v hv ((hr v).1 hg)) hi
      have h3 := ih hu'.1 (hu'.2.trans ht)
      rw [h1]
      linarith

/-- **The replacement of a box moves every best continuation by at most 2K + G.** -/
theorem BoxPair.best_near (P : BoxPair d n n' w w' A a b x₀ W K G) (hG : 0 ≤ G)
    (hb : before e 0 t) (ht : t ≤ b) (x : ℤ) :
    |layerBest d n' w' e t x - layerBest d n w e t x| ≤ 2*K + G := by
  obtain ⟨c,i,h⟩ := (layer_spec P.new d w' e t x).1
  obtain ⟨c',i',h'⟩ := (layer_spec P.old d w e t x).1
  have h1 := P.route hG h hb ht
  have h2 := P.symm.route hG h' hb ht
  rw [abs_le]
  constructor <;> linarith

/-- Above the box the paths are the same. The cut r is at the top of the box or above it. -/
lemma BoxPair.above (P : BoxPair d n n' w w' A a b x₀ W K G) (hr : b ≤ r) (hT : r ≤ T) (x i : ℤ) :
    pathBest d n' w' r T x i = pathBest d n w r T x i := by
  have h : pathRewards d n' w' r T x i = pathRewards d n w r T x i := by
    ext q
    refine exists_congr fun c => ⟨fun k => ?_,fun k => ?_⟩
    · exact NoiseRoute.same P.newPath P.oldPath
        (fun z v hv _ => (P.same.1 z v (Or.inr (Or.inr (hr.trans_lt hv)))).symm)
        (fun z s t hs hst _ => (P.same.2 z s t hst (Or.inr (Or.inr (hr.trans hs)))).symm)
        k (e := true) hT le_rfl
    · exact NoiseRoute.same P.oldPath P.newPath
        (fun z v hv _ => P.same.1 z v (Or.inr (Or.inr (hr.trans_lt hv))))
        (fun z s t hs hst _ => P.same.2 z s t hst (Or.inr (Or.inr (hr.trans hs))))
        k (e := true) hT le_rfl
  unfold pathBest
  rw [h]

/-- The change of colour at a cut above the box does not move. -/
lemma BoxPair.cut (P : BoxPair d n n' w w' A a b x₀ W K G) (hr : b ≤ r) (hT : r ≤ T) :
    pathCut d n' w' T r m p = pathCut d n w T r m p := by
  unfold pathCut pathLeft
  simp only [P.above hr hT]

/-- The best reward from the output is the best over the sites at the cut b. -/
lemma rest_cut_le (hn : good n) (hT : b ≤ T) (x : ℤ) :
    ∃ (c : List ℤ) (z : ℤ) (q : ℝ), NoiseRoute d n w b true T x c z q ∧
      pathRest d n w T x = q + pathRest d n w b z := by
  obtain ⟨c,i,h⟩ := (layer_spec hn d w true T x).1
  obtain ⟨z,c₁,c₂,q₁,q₂,-,hq,h₁,h₂⟩ := h.cut_at (s := b) hT (zero_le (a := b))
  refine ⟨c₁,z,q₁,h₁,?_⟩
  have h3 := (layer_spec hn d w true b z).2 _ _ _ h₂
  have h4 := layer_ge hn h₁ hT
  rw [closed_rest, closed_rest]
  linarith

/-- The best reward from the output moves by at most 2K + G. -/
lemma BoxPair.top_near (P : BoxPair d n n' w w' A a b x₀ W K G) (hG : 0 ≤ G) (hT : b ≤ T)
    (x : ℤ) : pathRest d n' w' T x ≤ pathRest d n w T x + (2*K + G) := by
  obtain ⟨c,z,q,h,hq⟩ := rest_cut_le (d := d) (w := w') P.new hT x
  have h1 : NoiseRoute d n w b true T x c z q :=
    NoiseRoute.same P.newPath P.oldPath
      (fun z v hv _ => (P.same.1 z v (Or.inr (Or.inr hv))).symm)
      (fun z s t hs hst _ => (P.same.2 z s t hst (Or.inr (Or.inr hs))).symm)
      h (e := true) hT le_rfl
  have h2 := layer_ge P.old h1 hT
  have h3 := P.best_near hG (e := true) (zero_le (a := b)) le_rfl z
  rw [hq, closed_rest, closed_rest]
  linarith [(abs_le.1 h3).2]

/-- The best reward from any site above the box moves by at most 2K + G, in both directions. -/
lemma BoxPair.rest_near (P : BoxPair d n n' w w' A a b x₀ W K G) (hG : 0 ≤ G) (hr : b ≤ r)
    (x : ℤ) : |pathRest d n' w' r x - pathRest d n w r x| ≤ 2*K + G := by
  have h1 := P.top_near hG hr x
  have h2 := P.symm.top_near hG hr x
  rw [abs_le]
  constructor <;> linarith

/-- **A contact at a cut above the box is kept, with a larger allowance.** -/
theorem BoxPair.contact (P : BoxPair d n n' w w' A a b x₀ W K G) (hG : 0 ≤ G) (hr : b ≤ r)
    (hT : r ≤ T) (hc : PathContact d n w T r m p h) :
    PathContact d n' w' T r m p (h + 2*(2*K + G)) := by
  have near : ∀ i, pathNear d n w T r m p h i → pathNear d n' w' T r m p (h + 2*(2*K + G)) i := by
    intro i hi
    have h0 := P.top_near hG (hr.trans hT) 0
    have h1 := P.top_near hG (hr.trans hT) m
    have h2 := P.rest_near hG hr i
    have hj : pathJoint d n' w' T r m p i = pathJoint d n w T r m p i := by
      unfold pathJoint
      rw [P.above hr hT, P.above hr hT]
    unfold pathNear at hi ⊢
    rw [hj]
    induction hv : pathJoint d n w T r m p i using WithBot.recBotCoe with
    | bot => rw [hv, WithBot.bot_add] at hi; exact absurd hi (by simp)
    | coe v =>
      rw [hv, ← WithBot.coe_add, WithBot.coe_le_coe] at hi
      rw [← WithBot.coe_add, WithBot.coe_le_coe]
      have h3 : max (pathRest d n' w' T 0) (p + pathRest d n' w' T m) ≤
          max (pathRest d n w T 0) (p + pathRest d n w T m) + (2*K + G) :=
        max_le (h0.trans (add_le_add (le_max_left _ _) le_rfl))
          (by linarith [le_max_right (pathRest d n w T 0) (p + pathRest d n w T m)])
      linarith [(abs_le.1 h2).1]
  unfold PathContact at hc ⊢
  rw [P.cut hr hT]
  exact ⟨near _ hc.1,near _ hc.2⟩

end TetrominoDeposition.Mix
