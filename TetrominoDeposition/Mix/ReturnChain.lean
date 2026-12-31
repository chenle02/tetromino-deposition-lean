/-
Le Chen. Proof of `UniformReturnSupply`, first part: tests in successive
slabs are independent, and pairs of paths out and back join to one path that returns. Book,
Chapter 19, L:mix-n-f08, "Return".
-/
module

public import TetrominoDeposition.Mix.GoodChangeGiven
public import TetrominoDeposition.Mix.SlabRoutes

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)
open Ages (Diagram)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

lemma fieldLaw_prob : IsProbabilityMeasure (fieldLaw X) :=
  (Measure.isProbabilityMeasure_map_iff (given_field_meas X).aemeasurable).mpr inferInstance

/-- A box below the redrawn slab shows the old clocks. -/
lemma fieldBox_below (y : ℤ) (R : ℝ) {s l A B : Time} (h : s + l ≤ A) (hAB : A ≤ B) (p : S × S) :
    fieldBox y R s l (swapped X univ A B p) = fieldBox y R s l (field X p.1) := by
  have hs : s ≤ s + l := le_self_add
  funext z t
  have h₁ : clampTime A B (clampTime s (s+l) t) = A := clamp_low hAB ((min_le_right _ _).trans h)
  have h₂ : clampTime A B s = A := clamp_low hAB (hs.trans h)
  simp only [fieldBox, boxInput, swapped, field, swapCounts_in (mem_univ _),
    swapNoise_in (mem_univ _), h₁, h₂]
  refine Prod.ext ?_ ?_
  · dsimp only; omega
  · dsimp only; ring

/-- Tests in two slabs, one below the other, are independent. -/
theorem slab_product (y y' : ℤ) (R R' : ℝ) {s l A m : Time} (h : s + l ≤ A)
    {F : Set (closeSites y R → Time → ℕ × ℝ)} {G : Set (closeSites y' R' → Time → ℕ × ℝ)}
    (mF : MeasurableSet F) (mG : MeasurableSet G) :
    fieldLaw X ({p | fieldBox y R s l p ∈ F} ∩ {p | fieldBox y' R' A m p ∈ G}) =
      fieldLaw X {p | fieldBox y R s l p ∈ F} * fieldLaw X {p | fieldBox y' R' A m p ∈ G} := by
  have hA : A ≤ A + m := le_self_add
  have mF' : MeasurableSet {p | fieldBox y R s l p ∈ F} := fieldBox_meas y R s l mF
  have mG' : MeasurableSet {p | fieldBox y' R' A m p ∈ G} := fieldBox_meas y' R' A m mG
  have e {E : Set (Counts × Noise)} (hE : MeasurableSet E) :
      fieldLaw X E = X.law (field X ⁻¹' E) := Measure.map_apply (given_field_meas X) hE
  rw [e mF', e mG', ← Measure.prod_prod, ← swapped_law X univ hA,
    Measure.map_apply (swapped_meas X univ A (A+m)) (mF'.inter mG')]
  refine measure_congr ?_
  have mono := clocks_mono X
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae mono,
    Measure.quasiMeasurePreserving_snd.ae mono] with p h₁ h₂
  have b := fieldBox_below X y R h hA p
  have t : fieldBox y' R' A m (swapped X univ A (A+m) p) = fieldBox y' R' A m (field X p.2) := by
    rw [fieldBox_swapped X y' R' A m h₁ h₂]
    funext z
    simp [merge]
  change (fieldBox y R s l (swapped X univ A (A+m) p) ∈ F ∧
    fieldBox y' R' A m (swapped X univ A (A+m) p) ∈ G) ↔ _
  rw [b,t]
  rfl

/-- The box of a part of the region and of the slab, read from the whole box. -/
def subRead {Y : Set ℤ} {y : ℤ} {R : ℝ} (h : closeSites y R ⊆ Y) (s l : Time)
    (u : Y → Time → ℕ × ℝ) (z : closeSites y R) (t : Time) : ℕ × ℝ :=
  ((u ⟨z,h z.2⟩ (clampTime s (s+l) t)).1 - (u ⟨z,h z.2⟩ s).1,
    (u ⟨z,h z.2⟩ (clampTime s (s+l) t)).2 - (u ⟨z,h z.2⟩ s).2)

lemma subRead_meas {Y : Set ℤ} {y : ℤ} {R : ℝ} (h : closeSites y R ⊆ Y) (s l : Time) :
    Measurable (subRead h s l) := by
  refine Measurable.of_eval fun z => Measurable.of_eval fun t => ?_
  unfold subRead
  fun_prop

/-- A test of the part is almost surely a test of the whole box. The clocks are monotone only
almost surely, and the set of monotone clocks is not measurable; the equivalence itself is. -/
lemma sub_test {x₀ y : ℤ} {w R : ℝ} (h : closeSites y R ⊆ closeSites x₀ w) {s l s' l' : Time}
    (hs : s ≤ s') (hl : s' + l' ≤ s + l) {F : Set (closeSites y R → Time → ℕ × ℝ)}
    (mF : MeasurableSet F) : ∀ᵐ p ∂fieldLaw X,
      (subRead h s' l' (fieldBox x₀ w s l p) ∈ F ↔ fieldBox y R s' l' p ∈ F) := by
  have m₁ : MeasurableSet {p | subRead h s' l' (fieldBox x₀ w s l p) ∈ F} :=
    ((subRead_meas h s' l').comp (fieldBox_meas x₀ w s l)) mF
  have m₂ : MeasurableSet {p | fieldBox y R s' l' p ∈ F} := fieldBox_meas y R s' l' mF
  refine (ae_map_iff (given_field_meas X).aemeasurable (m₁.iff m₂)).mpr ?_
  filter_upwards [clocks_mono X] with ω hω
  have e : subRead h s' l' (fieldBox x₀ w s l (field X ω)) = fieldBox y R s' l' (field X ω) := by
    have h' : s' ≤ s' + l' := le_self_add
    funext z t
    have k₁ : s' ≤ clampTime s' (s'+l') t := le_min (le_max_left _ _) h'
    have k₂ : clampTime s' (s'+l') t ≤ s + l := (min_le_right _ _).trans hl
    have c₁ : clampTime s (s+l) (clampTime s' (s'+l') t) = clampTime s' (s'+l') t :=
      clamp_mid (hs.trans k₁) k₂
    have c₂ : clampTime s (s+l) s' = s' := clamp_mid hs (h'.trans hl)
    have a₁ := hω z hs
    have a₂ := hω z k₁
    simp only [subRead, fieldBox, boxInput, field, c₁, c₂]
    refine Prod.ext ?_ ?_
    · dsimp only; omega
    · dsimp only; ring
  change subRead h s' l' (fieldBox x₀ w s l (field X ω)) ∈ F ↔ _
  rw [e]

/-- One more slab on top: both tests together are one test, and the chances multiply. -/
theorem add_slab {x₀ y : ℤ} {w R : ℝ} (h : closeSites y R ⊆ closeSites x₀ w) (s l m : Time)
    {F : Set (closeSites x₀ w → Time → ℕ × ℝ)} {G : Set (closeSites y R → Time → ℕ × ℝ)}
    (mF : MeasurableSet F) (mG : MeasurableSet G) :
    ∃ F' : Set (closeSites x₀ w → Time → ℕ × ℝ), MeasurableSet F' ∧
      (fieldLaw X).real {p | fieldBox x₀ w s (l+m) p ∈ F'} =
        (fieldLaw X).real {p | fieldBox x₀ w s l p ∈ F} *
          (fieldLaw X).real {p | fieldBox y R (s+l) m p ∈ G} ∧
      ∀ᵐ p ∂fieldLaw X, fieldBox x₀ w s (l+m) p ∈ F' ↔
        fieldBox x₀ w s l p ∈ F ∧ fieldBox y R (s+l) m p ∈ G := by
  have r₁ := sub_test X (Subset.refl (closeSites x₀ w)) (le_refl s) (l := l+m) (l' := l)
    (add_le_add le_rfl le_self_add) mF
  have r₂ := sub_test X h (s := s) (s' := s+l) le_self_add (l := l+m) (l' := m)
    (add_assoc s l m).le mG
  have both : ∀ᵐ p ∂fieldLaw X, fieldBox x₀ w s (l+m) p ∈
      subRead (Subset.refl (closeSites x₀ w)) s l ⁻¹' F ∩ subRead h (s+l) m ⁻¹' G ↔
        fieldBox x₀ w s l p ∈ F ∧ fieldBox y R (s+l) m p ∈ G := by
    filter_upwards [r₁,r₂] with p h₁ h₂ using and_congr h₁ h₂
  refine ⟨_,(subRead_meas _ s l mF).inter (subRead_meas h (s+l) m mG),?_,both⟩
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul,
    ← slab_product X x₀ y w R le_rfl mF mG]
  exact congrArg _ (measure_congr (by filter_upwards [both] with p hp using hp))

/-- An entry of the list: at every start, in every slab of length m and for both signs, a test of
the sites within R that gives a path with the displacement x and a score at least z. -/
def Entry (R : ℝ) (m : Time) (π : ℝ) (z x : ℤ) : Prop :=
  ∀ e : ℤ, e = 1 ∨ e = -1 → ∀ (s : Time) (y : ℤ),
    ∃ F : Set (closeSites y R → Time → ℕ × ℝ), MeasurableSet F ∧
      π ≤ (fieldLaw X).real {p | fieldBox y R s m p ∈ F} ∧
      ∀ᵐ p ∂fieldLaw X, fieldBox y R s m p ∈ F → ∃ (c : List ℤ) (q : ℝ),
        NoiseRoute X.d p.1 p.2 s true (s + m) y c (y + e * x) q ∧ (z : ℝ) ≤ q

/-- **Out and back.** The first n entries, each followed by its mirror image, give a path that
returns, in a slab of length 2 n m. -/
theorem out_back (x₀ : ℤ) {w R : ℝ} (m s : Time) {π : ℕ → ℝ} {z x : ℕ → ℤ} (hπ : ∀ i, 0 ≤ π i)
    (hx : ∀ i, |(x i : ℝ)| + R ≤ w) (n : ℕ) (ent : ∀ i < n, Entry X R m (π i) (z i) (x i)) :
    ∃ F : Set (closeSites x₀ w → Time → ℕ × ℝ), MeasurableSet F ∧
      ∏ i ∈ Finset.range n, π i ^ 2 ≤
        (fieldLaw X).real {p | fieldBox x₀ w s (n * (m + m)) p ∈ F} ∧
      ∀ᵐ p ∂fieldLaw X, fieldBox x₀ w s (n * (m + m)) p ∈ F → ∃ (c : List ℤ) (q : ℝ),
        NoiseRoute X.d p.1 p.2 s true (s + n * (m + m)) x₀ c x₀ q ∧
          2 * ∑ i ∈ Finset.range n, (z i : ℝ) ≤ q := by
  have := fieldLaw_prob X
  induction n with
  | zero =>
    refine ⟨univ,MeasurableSet.univ,by simp,Filter.Eventually.of_forall fun p _ => ?_⟩
    have e : s + ((0:ℕ):Time) * (m + m) = s := by simp
    rw [e]
    refine ⟨[],_,NoiseRoute.stop fun v hv => ((window_bounds hv).1.not_ge
      (window_bounds hv).2).elim,?_⟩
    rw [top_closed]
    simp
  | succ n ih =>
    obtain ⟨F,mF,pF,hF⟩ := ih fun i hi => ent i (hi.trans n.lt_succ_self)
    set L : Time := n * (m + m) with hL
    obtain ⟨G₁,m₁,p₁,h₁⟩ := ent n n.lt_succ_self (-1) (Or.inr rfl) (s + L) (x₀ + 1 * x n)
    obtain ⟨G₂,m₂,p₂,h₂⟩ := ent n n.lt_succ_self 1 (Or.inl rfl) (s + (L + m)) x₀
    have i₁ : closeSites (x₀ + 1 * x n) R ⊆ closeSites x₀ w := fun u hu => by
      have hu' : |(u:ℝ) - ((x₀ + 1 * x n : ℤ) : ℝ)| ≤ R := hu
      change |(u:ℝ) - x₀| ≤ w
      have t := abs_add_le ((u:ℝ) - ((x₀ + 1 * x n : ℤ) : ℝ)) (x n)
      have e : (u:ℝ) - ((x₀ + 1 * x n : ℤ) : ℝ) + x n = u - x₀ := by push_cast; ring
      rw [e] at t
      linarith [hx n]
    have i₂ : closeSites x₀ R ⊆ closeSites x₀ w := fun u hu =>
      (show |(u:ℝ) - x₀| ≤ R from hu).trans (by linarith [hx n, abs_nonneg (x n : ℝ)])
    obtain ⟨F₁,mF₁,pF₁,hF₁⟩ := add_slab X i₁ s L m mF m₁
    obtain ⟨F₂,mF₂,pF₂,hF₂⟩ := add_slab X i₂ s (L + m) m mF₁ m₂
    have e : ((n+1 : ℕ) : Time) * (m + m) = L + m + m := by rw [hL]; push_cast; ring
    rw [e]
    refine ⟨F₂,mF₂,?_,?_⟩
    · rw [pF₂,pF₁,Finset.prod_range_succ,mul_assoc,sq]
      exact mul_le_mul pF (mul_le_mul p₁ p₂ (hπ n) measureReal_nonneg)
        (mul_nonneg (hπ n) (hπ n)) measureReal_nonneg
    · filter_upwards [hF,h₁,h₂,hF₁,hF₂] with p k k₁ k₂ j₁ j₂ hp
      obtain ⟨hp₁,g₂⟩ := j₂.mp hp
      obtain ⟨g,g₁⟩ := j₁.mp hp₁
      obtain ⟨c,q,r,hq⟩ := k g
      obtain ⟨c₁,q₁,r₁,hq₁⟩ := k₁ g₁
      obtain ⟨c₂,q₂,r₂,hq₂⟩ := k₂ g₂
      have back : x₀ + 1 * x n + -1 * x n = x₀ := by ring
      rw [back, add_assoc] at r₁
      rw [add_assoc] at r₂
      have t₁ : s + L ≤ s + (L + m) := add_le_add le_rfl le_self_add
      have t₂ : s + (L + m) ≤ s + (L + m + m) := add_le_add le_rfl le_self_add
      have a := r₂.append (show before true (s + (L+m)) (s + (L+m+m)) from t₂) t₁ r₁
      have b := a.append (show before true (s + L) (s + (L+m+m)) from t₁.trans t₂)
        (le_self_add : s ≤ s + L) r
      refine ⟨_,_,b,?_⟩
      rw [Finset.sum_range_succ]
      linarith

end TetrominoDeposition.Mix
