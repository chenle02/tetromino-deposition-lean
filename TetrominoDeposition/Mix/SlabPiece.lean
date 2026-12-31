/-
Le Chen. A path of the changed input that beats the old best reward has a
high piece in the slab. Book, Chapter 19, proof of L:mix-a19: from the first to the last visit
of the changed sites the path is replaced by an old one.
-/
module

public import TetrominoDeposition.Mix.SlabRoutes

@[expose] public section
noncomputable section

open Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good ring)

/-- The standing facts: two good inputs that differ in a good slab only. -/
structure SlabPair (d : ℝ) (n n' : Counts) (w w' : Noise) (a b : Time) (x₀ : ℤ)
    (ρ W h C g κ : ℝ) : Prop where
  low : 0 ≤ d
  high : d ≤ 1
  old : good n
  new : good n'
  oldPath : ∀ i, IsCadlag (w i)
  newPath : ∀ i, IsCadlag (w' i)
  width : 0 ≤ W
  room : W + 1 ≤ ρ
  slack : 0 ≤ h
  rate : 0 ≤ C
  speed : 0 ≤ g
  tol : 0 ≤ κ
  same : SameOutside a b x₀ W n n' w w'
  slab : GoodSlab d n w a b x₀ ρ W h C g κ

variable {d : ℝ} {n n' : Counts} {w w' : Noise} {a b s t u₀ T : Time} {e : Bool} {x x₀ y : ℤ}
  {c : List ℤ} {q ρ W h C g κ G : ℝ}

/-- Below the slab the paths are the same. -/
lemma SlabPair.route_low (P : SlabPair d n n' w w' a b x₀ ρ W h C g κ) (ht : t ≤ a)
    (hb : before e s t) : NoiseRoute d n' w' s e t x c y q ↔ NoiseRoute d n w s e t x c y q :=
  ⟨fun k => k.same P.newPath P.oldPath
      (fun z v _ hv => (P.same.1 z v (Or.inr (Or.inl hv))).symm)
      (fun z s t _ hst ht => (P.same.2 z s t hst (Or.inr (Or.inl ht))).symm) hb ht,
    fun k => k.same P.oldPath P.newPath (fun z v _ hv => P.same.1 z v (Or.inr (Or.inl hv)))
      (fun z s t _ hst ht => P.same.2 z s t hst (Or.inr (Or.inl ht))) hb ht⟩

/-- Above the slab the paths are the same. -/
lemma SlabPair.route_high (P : SlabPair d n n' w w' a b x₀ ρ W h C g κ) (hs : b ≤ s)
    (hb : before e s t) : NoiseRoute d n' w' s e t x c y q ↔ NoiseRoute d n w s e t x c y q :=
  ⟨fun k => k.same P.newPath P.oldPath
      (fun z v hv _ => (P.same.1 z v (Or.inr (Or.inr (hs.trans_lt hv)))).symm)
      (fun z r t hr hrt _ => (P.same.2 z r t hrt (Or.inr (Or.inr (hs.trans hr)))).symm) hb le_rfl,
    fun k => k.same P.oldPath P.newPath
      (fun z v hv _ => P.same.1 z v (Or.inr (Or.inr (hs.trans_lt hv))))
      (fun z r t hr hrt _ => P.same.2 z r t hrt (Or.inr (Or.inr (hs.trans hr)))) hb le_rfl⟩

lemma SlabPair.rest_low (P : SlabPair d n n' w w' a b x₀ ρ W h C g κ) (ht : t ≤ a) (x : ℤ) :
    layerBest d n' w' true t x = layerBest d n w true t x := by
  unfold layerBest
  congr 1
  ext q
  exact exists_congr fun c => exists_congr fun i => P.route_low ht (zero_le (a := t))

/-- At a site that is not changed the first part of a path is one of the old input. -/
lemma SlabPair.stop_off (P : SlabPair d n n' w w' a b x₀ ρ W h C g κ) (hx : ¬ |(x:ℝ) - x₀| ≤ W)
    (hb : before e s t) : topValue e (w' x) t - w' x s = topValue e (w x) t - w x s :=
  (top_same (P.oldPath x) (P.newPath x) hb fun v hv _ =>
    P.same.2 x s v hv (Or.inl (not_le.1 hx))).symm

/-- A changed path that ends below the slab, read from the old best rewards there. -/
lemma SlabPair.low_part (P : SlabPair d n n' w w' a b x₀ ρ W h C g κ) (ht : t ≤ a)
    (hb : before e u₀ t) (k : NoiseRoute d n' w' u₀ e t x c y q) :
    q + layerBest d n w true u₀ y ≤ layerBest d n w e t x :=
  layer_ge P.old ((P.route_low ht hb).1 k) hb

/-- The first part of the path at an unchanged site, then the best old rewards. -/
lemma SlabPair.step_off (P : SlabPair d n n' w w' a b x₀ ρ W h C g κ) (hx : ¬ |(x:ℝ) - x₀| ≤ W)
    {u : Time} {i : ℤ} (hu : u ∈ window e u₀ t) (hit : ring n' x u)
    (last : ∀ v ∈ window e u₀ t, ring n' x v → v ≤ u) (hi : i = -1 ∨ i = 0 ∨ i = 1) :
    topValue e (w' x) t - w' x u + (if i = 0 then d else 0) + layerBest d n w false u (x + i) ≤
      layerBest d n w e t x := by
  have hr : ∀ v, ring n x v ↔ ring n' x v := fun v => P.same.1 x v (Or.inl (not_le.1 hx))
  rw [P.stop_off hx (window_before hu)]
  refine layer_step P.old (window_lower (zero_le (a := u₀)) hu) ((hr u).2 hit)
    (fun v hv hg => ?_) hi
  rcases le_or_gt v u with k | k
  · exact k
  · exact last v (window_raise hv ((window_bounds hu).1.trans k)) ((hr v).1 hg)

/-- **The last visit.** A changed path from the slab down to u₀ earns no more than the old best, or
it has a last age s in the slab at a changed site, and below it earns no more than the old best. -/
lemma SlabPair.last_visit (P : SlabPair d n n' w w' a b x₀ ρ W h C g κ) (hu₀ : u₀ ≤ a)
    (k : NoiseRoute d n' w' u₀ e t x c y q) (hb : before e u₀ t) (ht : t ≤ b) :
    q + layerBest d n w true u₀ y ≤ layerBest d n w e t x ∨
      ∃ (s : Time) (z : ℤ) (c₁ c₂ : List ℤ) (q₁ q₂ : ℝ), c = c₁ ++ c₂ ∧ q = q₁ + q₂ ∧ a ≤ s ∧
        before e s t ∧ |(z:ℝ) - x₀| ≤ W ∧ NoiseRoute d n' w' s e t x c₁ z q₁ ∧
        NoiseRoute d n' w' u₀ true s z c₂ y q₂ ∧
        q₂ + layerBest d n w true u₀ y ≤ layerBest d n w true s z + h + 1 := by
  have hh := P.slack
  -- the path stays at a changed site down to the bottom of the slab
  have bottom : ∀ {e t x c y q}, NoiseRoute d n' w' u₀ e t x c y q → a < t → |(x:ℝ) - x₀| ≤ W →
      (∀ v ∈ window e a t, ¬ ring n' x v) →
      ∃ (s : Time) (z : ℤ) (c₁ c₂ : List ℤ) (q₁ q₂ : ℝ), c = c₁ ++ c₂ ∧ q = q₁ + q₂ ∧ a ≤ s ∧
        before e s t ∧ |(z:ℝ) - x₀| ≤ W ∧ NoiseRoute d n' w' s e t x c₁ z q₁ ∧
        NoiseRoute d n' w' u₀ true s z c₂ y q₂ ∧
        q₂ + layerBest d n w true u₀ y ≤ layerBest d n w true s z + h + 1 := by
    intro e t x c y q k hat hx no
    obtain ⟨k₁,k₂⟩ := k.rest_cut (before_lt hat) hu₀ no
    refine ⟨a,x,[],c,_,_,rfl,(add_sub_cancel _ _).symm,le_rfl,before_lt hat,hx,k₁,k₂,?_⟩
    linarith [P.low_part (e := true) le_rfl hu₀ k₂]
  induction k with
  | @stop e t x no =>
    rcases le_or_gt t a with hta | hat
    · exact Or.inl (P.low_part hta hb (.stop no))
    by_cases hx : |(x:ℝ) - x₀| ≤ W
    · exact Or.inr (bottom (.stop no) hat hx fun v hv => no v (window_lower hu₀ hv))
    · refine Or.inl ?_
      rw [P.stop_off hx hb]
      exact layer_ge P.old (.stop fun v hv hr => no v hv
        ((P.same.1 x v (Or.inl (not_le.1 hx))).1 hr)) hb
  | @step e t x u i rest y q hu hit last hi tail ih =>
    have hu' := window_bounds hu
    rcases le_or_gt t a with hta | hat
    · exact Or.inl (P.low_part hta hb (.step hu hit last hi tail))
    have ih' := ih hu'.1 (hu'.2.trans ht)
    -- a last visit below the ring is one of the whole path
    have lift : (∃ (s : Time) (z : ℤ) (c₁ c₂ : List ℤ) (q₁ q₂ : ℝ), rest = c₁ ++ c₂ ∧
        q = q₁ + q₂ ∧ a ≤ s ∧ before false s u ∧ |(z:ℝ) - x₀| ≤ W ∧
        NoiseRoute d n' w' s false u (x+i) c₁ z q₁ ∧ NoiseRoute d n' w' u₀ true s z c₂ y q₂ ∧
        q₂ + layerBest d n w true u₀ y ≤ layerBest d n w true s z + h + 1) →
      ∃ (s : Time) (z : ℤ) (c₁ c₂ : List ℤ) (q₁ q₂ : ℝ), i :: rest = c₁ ++ c₂ ∧
        topValue e (w' x) t - w' x u + (if i = 0 then d else 0) + q = q₁ + q₂ ∧ a ≤ s ∧
        before e s t ∧ |(z:ℝ) - x₀| ≤ W ∧ NoiseRoute d n' w' s e t x c₁ z q₁ ∧
        NoiseRoute d n' w' u₀ true s z c₂ y q₂ ∧
        q₂ + layerBest d n w true u₀ y ≤ layerBest d n w true s z + h + 1 := by
      rintro ⟨s,z,c₁,c₂,q₁,q₂,rfl,rfl,h₁,h₂,h₃,h₄,h₅,h₆⟩
      have hsu : s < u := h₂
      exact ⟨s,z,i :: c₁,c₂,_,q₂,rfl,(add_assoc _ _ _).symm,h₁,before_lt (hsu.trans_le hu'.2),h₃,
        .step (window_raise hu hsu) hit (fun v hv => last v (window_lower (hu₀.trans h₁) hv)) hi h₄,
        h₅,h₆⟩
    by_cases hx : |(x:ℝ) - x₀| ≤ W
    · right
      rcases le_or_gt u a with hua | hau
      · exact bottom (.step hu hit last hi tail) hat hx fun v hv hr =>
          (window_bounds hv).1.not_ge ((last v (window_lower hu₀ hv) hr).trans hua)
      rcases ih' with low | vis
      · obtain ⟨k₁,k₂⟩ := (NoiseRoute.step hu hit last hi tail).rest_cut (window_before hu) hu'.1.le
          fun v hv hr => (window_bounds hv).1.not_ge (last v (window_lower hu'.1.le hv) hr)
        refine ⟨u,x,[],_,_,_,rfl,(add_sub_cancel _ _).symm,hau.le,window_before hu,hx,k₁,k₂,?_⟩
        have hi' : |(i:ℝ)| ≤ 1 := by rcases hi with rfl | rfl | rfl <;> simp
        have near : |((x+i : ℤ):ℝ) - x₀| ≤ ρ := by
          push_cast
          calc |(x:ℝ) + i - x₀| = |((x:ℝ) - x₀) + i| := by ring_nf
            _ ≤ _ := (abs_add_le _ _).trans (by linarith [P.room])
        have sp := P.slab.space u ⟨hau.le,hu'.2.trans ht⟩ false true (x+i) x near
          (by linarith [P.room])
        have one : (if i = 0 then d else 0) + |((x+i : ℤ):ℝ) - x| ≤ 1 := by
          rcases hi with rfl | rfl | rfl
          · simp
          · simpa using P.high
          · simp
        linarith
      · exact lift vis
    · rcases ih' with low | vis
      · left
        have := P.step_off hx hu hit last hi
        linarith
      · exact Or.inr (lift vis)

/-- **The piece between the first and the last visit.** A changed path from an age of the slab down
to u₀ earns at most the old best, the level G and the loss, or it has a high piece. -/
lemma SlabPair.piece (P : SlabPair d n n' w w' a b x₀ ρ W h C g κ) (hG : 0 ≤ G) (hu₀ : u₀ ≤ a)
    (k : NoiseRoute d n' w' u₀ e t x c y q) (hb : before e u₀ t) (ht : t ≤ b) :
    q + layerBest d n w true u₀ y ≤ layerBest d n w e t x + G + slabLoss W h C g κ ∨
      ∃ s e' t' x' c' y' q', HighPiece d n' w' a b x₀ W g G s e' t' x' c' y' q' ∧
        ∀ v z, Visits d n' w' s e' t' x' c' y' q' v z → Visits d n' w' u₀ e t x c y q v z := by
  have hW := P.width
  have hh := P.slack
  have hg := P.speed
  have hκ := P.tol
  have hC := P.rate
  have g1 : 0 ≤ g * κ := mul_nonneg hg hκ
  have g2 : 0 ≤ C * κ := mul_nonneg hC hκ
  have g3 : 0 ≤ C * h := mul_nonneg hC hh
  have loss : slabLoss W h C g κ = C*κ + g*κ + κ + C*h + 2*W + 2*h + 1 := by
    unfold slabLoss; ring
  -- the path starts at a changed site in the slab
  have entry : ∀ {e t x c y q}, NoiseRoute d n' w' u₀ e t x c y q → before e u₀ t → t ≤ b →
      |(x:ℝ) - x₀| ≤ W →
      q + layerBest d n w true u₀ y ≤ layerBest d n w e t x + G + slabLoss W h C g κ ∨
      ∃ s e' t' x' c' y' q', HighPiece d n' w' a b x₀ W g G s e' t' x' c' y' q' ∧
        ∀ v z, Visits d n' w' s e' t' x' c' y' q' v z → Visits d n' w' u₀ e t x c y q v z := by
    intro e t x c y q k hb ht hx
    rcases P.last_visit hu₀ k hb ht with low | ⟨s,z,c₁,c₂,q₁,q₂,rfl,rfl,h₁,h₂,h₃,h₄,h₅,h₆⟩
    · left; linarith
    by_cases hq : g * ((t:ℝ) - s) + G ≤ q₁
    · exact Or.inr ⟨s,e,t,x,c₁,z,q₁,⟨h₁,ht,h₂,hx,h₃,h₄,hq⟩,fun v z' hv =>
        hv.below (hu₀.trans h₁) h₅⟩
    left
    have hq := not_le.1 hq
    have hst : (s:ℝ) ≤ t := by exact_mod_cast before_le h₂
    rcases le_or_gt κ ((t:ℝ) - s) with long | short
    · obtain ⟨c',q',hk,hq'⟩ := P.slab.joined e s t h₁ ht h₂ long x z hx h₃
      have := layer_ge P.old hk h₂
      linarith
    · have ti := (abs_le.1 (P.slab.time s t h₁ (before_le h₂) ht e true x
        (by linarith [P.room]))).1
      have sp := P.slab.space s ⟨h₁,(before_le h₂).trans ht⟩ true true z x
        (by linarith [P.room]) (by linarith [P.room])
      have far : |(z:ℝ) - x| ≤ 2*W := by
        calc |(z:ℝ) - x| = |((z:ℝ) - x₀) - ((x:ℝ) - x₀)| := by ring_nf
          _ ≤ _ := (abs_sub _ _).trans (by linarith)
      have m1 : C * ((t:ℝ) - s + h) ≤ C*κ + C*h := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hC
      have m2 : g * ((t:ℝ) - s) ≤ g*κ := mul_le_mul_of_nonneg_left short.le hg
      linarith
  induction k with
  | @stop e t x no =>
    by_cases hx : |(x:ℝ) - x₀| ≤ W
    · exact entry (.stop no) hb ht hx
    left
    rw [P.stop_off hx hb]
    have := layer_ge (d := d) P.old (.stop (w := w) fun v hv hr => no v hv
        ((P.same.1 x v (Or.inl (not_le.1 hx))).1 hr)) hb
    linarith
  | @step e t x u i rest y q hu hit last hi tail ih =>
    have hu' := window_bounds hu
    by_cases hx : |(x:ℝ) - x₀| ≤ W
    · exact entry (.step hu hit last hi tail) hb ht hx
    rcases ih hu'.1 (hu'.2.trans ht) with low | ⟨s,e',t',x',c',y',q',hp,hv⟩
    · left
      have := P.step_off hx hu hit last hi
      linarith
    · exact Or.inr ⟨s,e',t',x',c',y',q',hp,fun v z k => (hv v z k).step hu hit last hi⟩

/-- The same for a path from an output above the slab. -/
lemma SlabPair.whole (P : SlabPair d n n' w w' a b x₀ ρ W h C g κ) (hG : 0 ≤ G) (hu₀ : u₀ ≤ a)
    (hab : a ≤ b) (hbT : b ≤ T) (k : NoiseRoute d n' w' u₀ true T x c y q) :
    q + layerBest d n w true u₀ y ≤ layerBest d n w true T x + G + slabLoss W h C g κ ∨
      ∃ s e' t' x' c' y' q', HighPiece d n' w' a b x₀ W g G s e' t' x' c' y' q' ∧
        ∀ v z, Visits d n' w' s e' t' x' c' y' q' v z → Visits d n' w' u₀ true T x c y q v z := by
  obtain ⟨z,c₁,c₂,q₁,q₂,rfl,rfl,h₁,h₂⟩ := k.cut_at (s := b) hbT (hu₀.trans hab)
  have top := layer_ge P.old ((P.route_high (e := true) le_rfl hbT).1 h₁) hbT
  rcases P.piece hG hu₀ h₂ (hu₀.trans hab) le_rfl with low | ⟨s,e',t',x',c',y',q',hp,hv⟩
  · left; linarith
  · exact Or.inr ⟨s,e',t',x',c',y',q',hp,fun v z k => (hv v z k).above hbT h₁⟩

end TetrominoDeposition.Mix
