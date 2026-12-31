/-
Le Chen. The tests for the slab from the two uniform tests of A4. If no
test fails near a site, one slab is found. Book, Chapter 19, L:mix-a19.
-/
module

public import TetrominoDeposition.Mix.SlabTestsSupply
public import TetrominoDeposition.Mix.SlabMesh
public import TetrominoDeposition.Mix.MotionFamilies
public import TetrominoDeposition.Mix.SlabToolsProof

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Graphical (Time Counts good)
open Ages (Diagram)
open Cell (ClockField clocksOf)
open Cell.SpatialTest Cell.BoxRedraw Cell.Competition

universe v

/-- A family of local tests has the form of `FailedTests`. -/
theorem Tests.boxes {S : Type v} [MeasurableSpace S] {X : Diagram S} {om h ρ K c₀ : ℝ} {r : Time}
    {n : ℕ} {Q : ℤ → S → Prop} (hT : Tests X om h r ρ K c₀ n Q) :
    ∃ (ι : Type) (I : ℕ → Finset ι) (x : ι → ℤ) (v : ι → Time)
      (F : (L : ℕ) → ι → (i : ℤ) → Set (closeSites i ((2 ^ L : Time) : ℝ) → Time → ℕ × ℝ)),
      (∀ L, ∀ j ∈ I L, ρ * h ≤ 2 ^ L ∧ v j ≤ r) ∧
      (∀ L, ((I L).card : ℝ) ≤ K * (2 ^ L) ^ n) ∧
      (∀ L j i, MeasurableSet (F L j i)) ∧
      (∀ L, ∀ j ∈ I L, ∀ i, X.law.real (boxFails X (2 ^ L) (r - v j) (F L j) i) ≤
        K * Real.exp (-c₀ * (2:ℝ) ^ ((L:ℝ) * (1 - om)))) ∧
      ∀ᵐ ω ∂X.law, ∀ k : ℤ,
        (∀ L, ∀ j ∈ I L, ω ∉ boxFails X (2 ^ L) (r - v j) (F L j) (k + x j)) → Q k ω := by
  obtain ⟨ι,I,x,v,G,h1,h2,h3,h4,h5⟩ := hT
  choose F f1 f2 using fun L j i => slabFieldBox S X (closeSites i ((2 ^ L : Time) : ℝ))
    (r - v j - 2 ^ L) (r - v j) tsub_le_self (G L j i) (h3 L j i)
  refine ⟨ι,I,x,v,F,h1,h2,f1,fun L j hj i => ?_,?_⟩
  · refine le_trans (le_of_eq (measureReal_congr ?_)) (h4 L j hj i)
    filter_upwards [f2 L j i] with ω g
    exact g
  · have all : ∀ᵐ ω ∂X.law, ∀ L, ∀ j ∈ I L, ∀ i, boxInput (eClocks X) (sNoise X)
        (closeSites i ((2 ^ L : Time) : ℝ)) (r - v j - 2 ^ L) (r - v j) ω ∈ F L j i ↔
          clocksOf X.N X.B ω ∈ G L j i := by
      refine ae_all_iff.2 fun L => ?_
      rw [Filter.eventually_all_finset]
      exact fun j _ => ae_all_iff.2 fun i => f2 L j i
    filter_upwards [all, h5] with ω g1 g2 k hk
    exact g2 k fun L j hj hG => hk L j hj ((g1 L j hj _).2 hG)

lemma OldPath.loosen {d : ℝ} {n : Counts} {w : Noise} {a b r₀ r : Time} {x₀ k : ℤ}
    {g lam μ μ' : ℝ} (h : OldPath d n w a b r₀ r x₀ k g lam μ) (hμ : μ ≤ μ') :
    OldPath d n w a b r₀ r x₀ k g lam μ' := by
  obtain ⟨h1,c,c',j,q,q',p1,p2,p3,p4,p5⟩ := h
  exact ⟨h1,c,c',j,q,q',p1,p2,p3,p4.trans hμ,by linarith⟩

variable {γ : ℝ} {P : ℕ} {B A a om D C c V : ℝ} {E : ℕ}
variable {T : (Z : SlabCase.{v} γ P B A a) → Time → Time → ℤ → ℕ → Set ClockField}

/-- Where the tests of large radius and one slab pass, all motion in this slab is steady. -/
lemma slab_steady (hT : Chosen om D C c V T) (Z : SlabCase.{v} γ P B A a) :
    ∀ᵐ ω ∂Z.X.law, ∀ k : ℤ,
      (∀ i < Z.N, ∀ p ∈ Z.pieces, Z.Piece i p → ∀ y : ℤ, |(y:ℝ) - k| ≤ Z.Λ → ∀ e : ℕ,
        Z.h ^ E ≤ 2 ^ e * Z.pieceLen p →
          clocksOf Z.X.N Z.X.B ω ∉ T Z (Z.pieceTop i p) (Z.pieceLen p) y e) →
      ∀ i < Z.N, clocksOf Z.X.N Z.X.B ω ∉ Z.block T E k i →
        SteadySlab Z.X.d (eClocks Z.X ω) (sNoise Z.X ω) k Z.r₀ Z.σ Z.h Z.Λ (Z.X.speed 0) Z.δ
          (slabTop Z.r₀ Z.l (i+1)) (slabTop Z.r₀ Z.l i) := by
  have st : ∀ᵐ ω ∂Z.X.law, ∀ i : ℕ, ∀ p : ℕ × ℕ, ∀ y : ℤ, i < Z.N → Z.Piece i p →
      (∀ e, clocksOf Z.X.N Z.X.B ω ∉ T Z (Z.pieceTop i p) (Z.pieceLen p) y e) →
        SlabSteady Z.X.d (eClocks Z.X ω) (sNoise Z.X ω) (Z.X.speed 0) Z.δ
          (Z.pieceTop i p - Z.pieceLen p) (Z.pieceTop i p) y := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun p => ae_all_iff.2 fun y => ?_
    by_cases hi : i < Z.N
    · by_cases hp : Z.Piece i p
      · obtain ⟨a1,a2,-⟩ := SlabCase.piece_facts (Z := Z) i hi p hp
        filter_upwards [(hT Z _ _ y (Z.one.trans a1) a2).steady] with ω g _ _
        exact g
      · exact ae_of_all _ fun ω _ h => (hp h).elim
    · exact ae_of_all _ fun ω h => (hi h).elim
  filter_upwards [st] with ω st k high i hi pass
  have all (p : ℕ × ℕ) (hp : p ∈ Z.pieces) (hpi : Z.Piece i p) (y : ℤ) (hy : |(y:ℝ) - k| ≤ Z.Λ) :
      SlabSteady Z.X.d (eClocks Z.X ω) (sNoise Z.X ω) (Z.X.speed 0) Z.δ
        (Z.pieceTop i p - Z.pieceLen p) (Z.pieceTop i p) y := by
    refine st i p y hi hpi fun e he => ?_
    rcases le_or_gt (Z.h ^ E) (2 ^ e * (Z.pieceLen p : ℝ)) with big | small
    · exact high i hi p hp hpi y hy e big he
    · refine pass (Or.inr ?_)
      refine mem_iUnion₂.2 ⟨p,hp,mem_iUnion.2 ⟨hpi,mem_iUnion₂.2 ⟨y - k,Z.mem_offs hy,
        mem_iUnion.2 ⟨e,mem_iUnion.2 ⟨small,?_⟩⟩⟩⟩⟩
      rwa [show k + (y - k) = y by ring]
  have Mc0 : 0 < Z.Mc := Nat.succ_pos _
  refine ⟨fun y hy => ?_,fun m u h1 h2 h3 y hy => ?_⟩
  · have g := all (0,0) (Finset.mem_product.2 ⟨Finset.mem_range.2 Mc0,Finset.mem_range.2 Mc0⟩)
      (Or.inl rfl) y hy
    have e1 : slabTop Z.r₀ Z.l (i+1) = slabTop Z.r₀ Z.l i - Z.l := by
      rw [slabTop, slabTop, tsub_tsub]; push_cast; rw [add_mul, one_mul]
    simp only [SlabCase.pieceTop, SlabCase.pieceLen, ↓reduceIte] at g
    rw [e1]
    exact g
  · have hu : u ≠ 0 := by
      rintro rfl
      rw [Nat.cast_zero, zero_mul] at h3
      linarith [Z.h_pos]
    have hp : Z.Piece i (m,u) := Or.inr ⟨h1,h2,h3⟩
    have hm := SlabCase.piece_mesh (Z := Z) i hi (m,u) hp hu
    have g := all (m,u) (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
      Finset.mem_range.2 (by omega)⟩) hp y hy
    have e1 : meshAge Z.r₀ Z.σ (m+u) = meshAge Z.r₀ Z.σ m - u * Z.σ := by
      rw [meshAge, meshAge, tsub_tsub]; push_cast; rw [add_mul]
    simp only [SlabCase.pieceTop, SlabCase.pieceLen, hu, ↓reduceIte] at g
    rw [e1]
    exact g

/-- The speed at slope zero, uniformly in the fraction. -/
lemma speed_range {S : Type v} [MeasurableSpace S] (X : Diagram S) :
    0 ≤ X.speed 0 ∧ X.speed 0 ≤ 31 := by
  obtain ⟨-,-,h1,h2⟩ := sticky_speed X
  have h3 := (h1 0).2
  rw [abs_zero] at h3
  exact ⟨h3,h2.trans (by linarith [Real.exp_one_lt_d9])⟩

/-- **The slab is found where the tests pass.** -/
lemma slab_found (hT : Chosen om D C c V T) (Z : SlabCase.{v} γ P B A a) {W : ℝ}
    (hW : W + 1 ≤ 1/100 * Z.b * Z.h) :
    ∀ᵐ ω ∂Z.X.law, ∀ k : ℤ,
      MeshFacts Z.X.d (eClocks Z.X ω) (sNoise Z.X ω) k Z.r₀ Z.r Z.σ Z.h Z.len Z.Λ →
      (∀ i < Z.N, ∀ p ∈ Z.pieces, Z.Piece i p → ∀ y : ℤ, |(y:ℝ) - k| ≤ Z.Λ → ∀ e : ℕ,
        Z.h ^ E ≤ 2 ^ e * Z.pieceLen p →
          clocksOf Z.X.N Z.X.B ω ∉ T Z (Z.pieceTop i p) (Z.pieceLen p) y e) →
      (∃ i < Z.N, clocksOf Z.X.N Z.X.B ω ∉ Z.block T E k i) →
        SlabFound Z.X Z.r Z.h Z.b W B Z.l Z.N Z.G k ω := by
  have loc := ae_all_iff.2 fun i : ℕ => ae_all_iff.2 fun y : ℤ =>
    box_local Z.X (closeSites y (B * Z.l)) (show slabTop Z.r₀ Z.l (i+1) ≤ slabTop Z.r₀ Z.l i from
      tsub_le_tsub_left (mul_le_mul' (by exact_mod_cast Nat.le_succ i) le_rfl) _)
  filter_upwards [loc, slab_steady (E := E) hT Z,
    (Cell.search_event (Bridge.noise_law Z.X).clocks).mono fun _ g => g.1]
    with ω loc steady hn k facts high ⟨i,hi,pass⟩
  have M := steady k high i hi pass
  have hh := Z.h_pos
  have hd := (unit_pos Z.X).le
  have hσ := Z.σ_cast
  have hroom := Z.r₀_room
  have hlen := Z.len_low
  have hone := Z.one
  have hreach := Z.reach_eq
  have hΛ : Z.Λ = 102 * slabReach Z.h Z.N Z.l := rfl
  have t1 := SlabCase.slab_cast (Z := Z) hi.le
  have t2 := SlabCase.slab_cast (Z := Z) (Nat.succ_le_of_lt hi)
  have t3 := SlabCase.slab_room (Z := Z) (Nat.succ_le_of_lt hi)
  push_cast at t2 t3
  have dur : (slabTop Z.r₀ Z.l i : ℝ) - slabTop Z.r₀ Z.l (i+1) = Z.l := by rw [t1, t2]; ring
  have ha : (Z.r₀:ℝ) - Z.len ≤ slabTop Z.r₀ Z.l (i+1) := by rw [t2]; linarith
  have hb : slabTop Z.r₀ Z.l i ≤ Z.r₀ := tsub_le_self
  have hab : slabTop Z.r₀ Z.l (i+1) ≤ slabTop Z.r₀ Z.l i :=
    tsub_le_tsub_left (mul_le_mul' (by exact_mod_cast Nat.le_succ i) le_rfl) _
  have loss : Z.δ * (Z.l:ℝ) = Z.b * Z.l / 10^12 := by unfold SlabCase.δ; ring
  have hbl : 0 ≤ Z.b * (Z.l:ℝ) := by linarith [Z.low]
  obtain ⟨x₀,hx₀,old⟩ := facts.old_path hn hσ hone Z.r₀_le (by rw [hΛ, hreach]; linarith)
    hab ha hb M
  have hWh : W ≤ Z.h / 100 := by
    have := mul_le_mul_of_nonneg_right Z.gain1 hh.le
    linarith
  obtain ⟨s1,s2⟩ := speed_range Z.X
  refine ⟨i,hi,x₀,by rw [hreach]; linarith,?_,?_,?_⟩
  · refine facts.good_slab hn hd hσ hh (by linarith) ha hb (by rw [hΛ, hreach]; linarith) hWh
      (by rw [hreach]; linarith) s1 s2 Z.δ_pos.le ?_ ?_ M
    · rw [dur, loss, div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith [Z.high]
    · rw [le_div_iff₀ (by linarith)]
      have : 120 * Z.h * (10^5 * (Z.X.speed 0 + 500)) ≤ 120 * Z.h * (10^5 * 531) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith [Z.low]
  · refine old.loosen ?_
    rw [dur, loss]
    exact div_le_div_of_nonneg_left hbl (by norm_num) (by norm_num)
  · intro hG
    refine pass (Or.inl (mem_iUnion₂.2 ⟨x₀ - k,Z.mem_offs (by rw [hΛ, hreach]; linarith),?_⟩))
    rw [show k + (x₀ - k) = x₀ by ring]
    exact (loc i x₀ _).2 hG

/-- **Unit A5.** -/
theorem slabTests_supply : SlabTestsSupply.{v} := by
  classical
  intro hS hM
  obtain ⟨D,hD,hM⟩ := motion_sets hM
  refine ⟨min 1 (1/(4*D)),1/100,lt_min one_pos (by positivity),by norm_num,by norm_num,
    fun γ _ hγ' om h0 h1 => ?_⟩
  have hγ : γ ≤ 1 := hγ'.trans (min_le_left _ _)
  have hγD : γ * D ≤ 1/4 := by
    have := mul_le_mul_of_nonneg_right (hγ'.trans (min_le_right _ _)) hD.le
    refine this.trans (le_of_eq ?_)
    field_simp
  obtain ⟨C,c,V,hC,hc,hV,hM⟩ := hM om h0 h1
  let E : ℕ := ⌈2 * (γ * D) / om⌉₊ + 1
  have hE : γ * D ≤ E * (om/2) := by
    have g1 : 2 * (γ * D) / om ≤ E := by
      simp only [E]; push_cast; linarith [Nat.le_ceil (2 * (γ * D) / om)]
    rw [div_le_iff₀ h0] at g1
    linarith
  refine ⟨⌈((E:ℝ) + 2) / om⌉₊,fun P hP B A a hB hA ha => ?_⟩
  have hP1 : (E:ℝ) + 2 ≤ P * om := by
    rw [← div_le_iff₀ h0]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hP)
  have hEP : E ≤ P := by
    have g1 : (P:ℝ) * om ≤ P := mul_le_of_le_one_right (Nat.cast_nonneg _) h1.le
    exact_mod_cast (show (E:ℝ) ≤ P by linarith)
  have ex : ∃ T : (Z : SlabCase.{v} γ P B A a) → Time → Time → ℤ → ℕ → Set ClockField,
      Chosen om D C c V T := by
    have : ∀ (Z : SlabCase.{v} γ P B A a) (t s : Time) (y : ℤ), ∃ T : ℕ → Set ClockField,
        1 ≤ (s:ℝ) → s ≤ t → MotionSets Z.X D om C c V Z.δ t s y T := by
      intro Z t s y
      by_cases h : 1 ≤ (s:ℝ) ∧ s ≤ t
      · obtain ⟨T,hT⟩ := hM Z.S Z.X Z.δ Z.δ_pos Z.δ_le t s y h.1 h.2
        exact ⟨T,fun _ _ => hT⟩
      · exact ⟨fun _ => ∅,fun h' h'' => (h ⟨h',h''⟩).elim⟩
    choose T hT using this
    exact ⟨T,hT⟩
  obtain ⟨T,hT⟩ := ex
  obtain ⟨ρ,K,c₀,H,n,e1,e2,e3,e4,e5⟩ := (paid_mesh (P := P) (B := B) (A := A) (a := a) reachTest hS
    hγ h0 h1).and ((paid_high hT hγ h0 h1 hD hC hc hV (Nat.le_add_left 1 _) hE).and
      (paid_block blockTests hT hγ h0 h1 hD hC hc hV hγD (by linarith) hA ha hEP hP1))
  refine ⟨ρ,K,c₀,H,n,e1,e2,e3,e4,?_⟩
  intro S _ X h b W l r hh gain gain1 low high _ hW N room G meas rare
  let Z : SlabCase.{v} γ P B A a :=
    ⟨S,inferInstance,X,h,b,l,r,e4.trans hh,gain,gain1,low,high,room,G,meas,rare⟩
  have found := slab_found (E := E) hT Z (W := W) hW
  refine ((e5 Z hh).imp (Q' := fun k ω => SlabFound X r h b W B l N G k ω) ?_).boxes
  filter_upwards [found] with ω g k hk
  exact g k hk.1 hk.2.1 hk.2.2

end TetrominoDeposition.Mix
