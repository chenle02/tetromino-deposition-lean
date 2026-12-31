/-
Le Chen. The deterministic part: when the tests on a mesh pass, a slab is
good and carries the old continuation. Book, Chapter 19, L:mix-a19 ("A mesh for the whole
region" and "Finding the slab"). No probability here. The tests are hypotheses.
-/
module

public import TetrominoDeposition.Mix.CalmTest
public import TetrominoDeposition.Mix.SlabRoutes

@[expose] public section
noncomputable section

open Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)

variable {d g h len Λ δ W κ : ℝ} {n : Counts} {w : Noise} {a b t s r₀ r σ : Time} {e e' : Bool}
  {x y z k : ℤ} {c : List ℤ} {q : ℝ}

/-- A path without reward is a path with the reward d for each stay. -/
lemma NoiseRoute.paid (hd : 0 ≤ d) (h : NoiseRoute 0 n w a e t x c y q) :
    ∃ q', NoiseRoute d n w a e t x c y q' ∧ q ≤ q' := by
  induction h with
  | stop no => exact ⟨_,.stop no,le_rfl⟩
  | step hu hit last hc tail ih =>
    obtain ⟨q',h1,h2⟩ := ih
    refine ⟨_,.step hu hit last hc h1,?_⟩
    split_ifs <;> linarith

/-- The test of `RedrawBound` for routes with rewards, from any age down to any age. -/
lemma RedrawTest.calmer {R : ℝ} {Y : Finset ℤ} (h : RedrawTest R a b Y n w) (hd : 0 ≤ d)
    (hd1 : d ≤ 1) (hx : x ∈ Y) (ht : t ∈ Icc a b) (hs : s ∈ Icc a t)
    (k : NoiseRoute d n w s e t x c y q) : |(y:ℝ) - x| ≤ 30 * R ∧ |q| ≤ 50 * R := by
  obtain ⟨q',k',h1,h2⟩ := k.free hd
  obtain ⟨a1,a2,a3⟩ := h x hx t ht s hs e c y q' k'
  have h0 : (0:ℝ) ≤ c.length := Nat.cast_nonneg _
  have h3 : d * c.length ≤ c.length := mul_le_of_le_one_left h0 hd1
  have h4 := abs_le.1 a3
  exact ⟨a2,abs_le.2 ⟨by linarith,by linarith⟩⟩

/-- The mesh of ages below r₀. -/
def meshAge (r₀ σ : Time) (m : ℕ) : Time := r₀ - m * σ

lemma meshAge_cast {m : ℕ} (h : (m:ℝ) * σ ≤ r₀) : (meshAge r₀ σ m : ℝ) = r₀ - m * σ := by
  have h' : (m:Time) * σ ≤ r₀ := by exact_mod_cast h
  rw [meshAge, NNReal.coe_sub h']
  push_cast; rfl

/-- What the tests give near the site k, for the ages from r₀ - len to r₀ and at the cut r. -/
structure MeshFacts (d : ℝ) (n : Counts) (w : Noise) (k : ℤ) (r₀ r σ : Time) (h len Λ : ℝ) :
    Prop where
  calm : ∀ m : ℕ, (m:ℝ) * σ ≤ len + σ → ∀ x : ℤ, |(x:ℝ) - k| ≤ Λ →
    ∀ t ∈ Icc (meshAge r₀ σ (m+1)) (meshAge r₀ σ m), ∀ a ∈ Icc (meshAge r₀ σ (m+1)) t,
      ∀ (e : Bool) (c : List ℤ) (y : ℤ) (q : ℝ), NoiseRoute d n w a e t x c y q →
        |(y:ℝ) - x| ≤ 30 * σ ∧ |q| ≤ 50 * σ
  space : ∀ m : ℕ, (m:ℝ) * σ ≤ len + 2 * σ → ∀ y z : ℤ, |(y:ℝ) - k| ≤ Λ → |(z:ℝ) - k| ≤ Λ →
    layerBest d n w true (meshAge r₀ σ m) y ≤
      layerBest d n w true (meshAge r₀ σ m) z + |(y:ℝ) - z| + σ
  wide : ∀ m : ℕ, ((m + 500 : ℕ):ℝ) * σ ≤ len + σ → ∀ x : ℤ, |(x:ℝ) - k| ≤ Λ →
    ∀ (c : List ℤ) (y : ℤ) (q : ℝ),
      NoiseRoute d n w (meshAge r₀ σ (m+500)) true (meshAge r₀ σ m) x c y q → |q| ≤ 13 * h
  reach : ∀ m : ℕ, ((m + 500 : ℕ):ℝ) * σ ≤ len + σ → ∀ x : ℤ, |(x:ℝ) - k| ≤ Λ →
    ∀ z : ℤ, |(z:ℝ) - x| ≤ h / 5 → ∃ (c : List ℤ) (q : ℝ),
      NoiseRoute d n w (meshAge r₀ σ (m+500)) true (meshAge r₀ σ m) x c z q
  long : ∀ s : Time, (r₀:ℝ) - len ≤ s → s ≤ r₀ → ∀ (c : List ℤ) (y : ℤ) (q : ℝ),
    NoiseRoute d n w s true r₀ k c y q → |(y:ℝ) - k| ≤ 15 * len
  top : ∀ i : ℤ, i = k ∨ i = k + 1 → ∀ (c : List ℤ) (y : ℤ) (q : ℝ),
    NoiseRoute d n w r₀ true r i c y q → |(y:ℝ) - i| ≤ 15 * h ∧ |q| ≤ 25 * h
  next : ∀ i : ℤ, i = k ∨ i = k + 1 → ∃ (c : List ℤ) (q : ℝ), NoiseRoute d n w r₀ true r i c k q

/-- A best path from (t,y) moves by at most δ of the duration, and earns the speed g up to δ. -/
def SlabSteady (d : ℝ) (n : Counts) (w : Noise) (g δ : ℝ) (s t : Time) (y : ℤ) : Prop :=
  ∀ (c : List ℤ) (z : ℤ) (q : ℝ), NoiseRoute d n w s true t y c z q →
    q + layerBest d n w true s z = layerBest d n w true t y →
      |(z:ℝ) - y| ≤ δ * ((t:ℝ) - s) ∧ |q - ((t:ℝ) - s) * g| ≤ δ * ((t:ℝ) - s)

/-- What the tests give in the slab [a,b]. -/
structure SteadySlab (d : ℝ) (n : Counts) (w : Noise) (k : ℤ) (r₀ σ : Time) (h Λ g δ : ℝ)
    (a b : Time) : Prop where
  whole : ∀ y : ℤ, |(y:ℝ) - k| ≤ Λ → SlabSteady d n w g δ a b y
  part : ∀ m u : ℕ, a ≤ meshAge r₀ σ (m+u) → meshAge r₀ σ m ≤ b → 100 * h ≤ u * σ →
    ∀ y : ℤ, |(y:ℝ) - k| ≤ Λ → SlabSteady d n w g δ (meshAge r₀ σ (m+u)) (meshAge r₀ σ m) y

/-- A best path, cut at an earlier age. -/
lemma best_cut (hn : good n) (hst : before e s t) (y : ℤ) : ∃ (c : List ℤ) (z : ℤ) (q : ℝ),
    NoiseRoute d n w s e t y c z q ∧ q + layerBest d n w true s z = layerBest d n w e t y := by
  obtain ⟨c,i,p⟩ := (layer_spec hn d w e t y).1
  obtain ⟨z,c₁,c₂,q₁,q₂,-,hq,h₁,h₂⟩ := p.cut_at hst (zero_le (a := s))
  have g1 := (layer_spec hn d w true s z).2 _ _ _ h₂
  have g2 := layer_ge hn h₁ hst
  exact ⟨c₁,z,q₁,h₁,by linarith⟩

namespace MeshFacts

variable (F : MeshFacts d n w k r₀ r σ h len Λ)
include F

/-- The best reward at an age against the one at the mesh age below. -/
lemma close (hn : good n) {m : ℕ} (hm : (m:ℝ) * σ ≤ len + σ)
    (h1 : meshAge r₀ σ (m+1) < t) (h2 : t ≤ meshAge r₀ σ m) (hy : |(y:ℝ) - k| + 30 * σ ≤ Λ) :
    |layerBest d n w e t y - layerBest d n w true (meshAge r₀ σ (m+1)) y| ≤ 81 * σ := by
  have hσ : (0:ℝ) ≤ σ := σ.coe_nonneg
  obtain ⟨c,z,q,p,eq⟩ := best_cut (d := d) (w := w) hn (before_lt (e := e) h1) y
  obtain ⟨g1,g2⟩ := F.calm m hm y (by linarith) t ⟨h1.le,h2⟩ _ ⟨le_rfl,h1.le⟩ e c z q p
  have hz : |(z:ℝ) - k| ≤ Λ := by linarith [abs_sub_le (z:ℝ) y k]
  have hm' : ((m+1 : ℕ):ℝ) * σ ≤ len + 2 * σ := by push_cast; linarith
  have k1 := F.space (m+1) hm' y z (by linarith) hz
  have k2 := F.space (m+1) hm' z y hz (by linarith)
  rw [abs_sub_comm] at k1
  rw [← eq]
  have g3 := abs_le.1 g2
  exact abs_le.2 ⟨by linarith,by linarith⟩

omit F in
/-- The mesh interval of an age. -/
lemma place (hσ : 0 < σ) (hr : len + 3 * σ ≤ r₀) (h1 : (r₀:ℝ) - len ≤ t) (h2 : t ≤ r₀) :
    ∃ m : ℕ, (m:ℝ) * σ ≤ len ∧ (m:ℝ) * σ ≤ r₀ - t ∧ meshAge r₀ σ (m+1) < t ∧
      t ≤ meshAge r₀ σ m := by
  have hσ' : (0:ℝ) < σ := hσ
  have h2' : (t:ℝ) ≤ r₀ := h2
  let m := ⌊((r₀:ℝ) - t) / σ⌋₊
  have m1 : (m:ℝ) * σ ≤ r₀ - t := (le_div_iff₀ hσ').1
    (Nat.floor_le (div_nonneg (by linarith) hσ'.le))
  have m2 : (r₀:ℝ) - t < (m+1) * σ := (div_lt_iff₀ hσ').1 (Nat.lt_floor_add_one _)
  have h0 := t.coe_nonneg
  refine ⟨m,by linarith,m1,?_,?_⟩
  · rw [← NNReal.coe_lt_coe, meshAge_cast (by push_cast; linarith)]
    push_cast; linarith
  · rw [← NNReal.coe_le_coe, meshAge_cast (by linarith)]
    linarith

/-- The best rewards along the mesh change at most at the rate 81. -/
lemma chain (hr : len + 3 * σ ≤ r₀) (hσ : 0 < σ) (hn : good n) {m : ℕ}
    (hy : |(y:ℝ) - k| + 30 * σ ≤ Λ) :
    ∀ j : ℕ, ((m + j : ℕ):ℝ) * σ ≤ len + 2 * σ →
      |layerBest d n w true (meshAge r₀ σ m) y - layerBest d n w true (meshAge r₀ σ (m+j)) y| ≤
        81 * (j * σ)
  | 0, _ => by simp
  | j+1, hj => by
    have hσ' : (0:ℝ) < σ := hσ
    have hj' : ((m + j : ℕ):ℝ) * σ ≤ len + σ := by push_cast at hj ⊢; linarith
    have ih := chain hr hσ hn (m := m) hy j (by linarith)
    have lt : meshAge r₀ σ (m+j+1) < meshAge r₀ σ (m+j) := by
      rw [← NNReal.coe_lt_coe, meshAge_cast (by push_cast at hj ⊢; linarith),
        meshAge_cast (by linarith)]
      push_cast; linarith
    have g := F.close (e := true) hn hj' lt le_rfl hy
    have := abs_sub_le (layerBest d n w true (meshAge r₀ σ m) y)
      (layerBest d n w true (meshAge r₀ σ (m+j)) y)
      (layerBest d n w true (meshAge r₀ σ (m+(j+1))) y)
    push_cast
    rw [← add_assoc] at this ⊢
    linarith

/-- **The good slab.** -/
theorem good_slab (hn : good n) (hd : 0 ≤ d) (hσ : (σ:ℝ) = h / 1000) (hh : 0 < h)
    (hr : len + 3 * σ ≤ r₀) (ha : (r₀:ℝ) - len ≤ a) (hb : b ≤ r₀) {x₀ : ℤ} {ρ : ℝ}
    (hρ : |(x₀:ℝ) - k| + ρ + h ≤ Λ) (hWh : W ≤ h / 100) (hWρ : W ≤ ρ)
    (hg : 0 ≤ g) (hg1 : g ≤ 31) (hδ : 0 ≤ δ) (hδb : δ * ((b:ℝ) - a) ≤ h / 10) (hκ : 120 * h ≤ κ)
    (M : SteadySlab d n w k r₀ σ h Λ g δ a b) :
    GoodSlab d n w a b x₀ ρ W h 100 g κ := by
  have hσ0 : (0:ℝ) < σ := by rw [hσ]; positivity
  have hσ1 : 0 < σ := hσ0
  have near {y : ℤ} (hy : |(y:ℝ) - x₀| ≤ ρ) : |(y:ℝ) - k| + 30 * σ ≤ Λ := by
    have := abs_sub_le (y:ℝ) x₀ k
    rw [hσ]; linarith
  refine ⟨fun t ht e e' y z hy hz => ?_,fun s t has hst htb e e' y hy => ?_,
    fun e s t has htb hst hκ' y z hy hz => ?_⟩
  · have t1 : (a:ℝ) ≤ t := ht.1
    obtain ⟨m,m1,-,m2,m3⟩ := place hσ1 hr (t := t) (by linarith) (ht.2.trans hb)
    have g1 := abs_le.1 (F.close (e := e) hn (by linarith) m2 m3 (near hy))
    have g2 := abs_le.1 (F.close (e := e') hn (by linarith) m2 m3 (near hz))
    have g3 := F.space (m+1) (by push_cast; linarith) y z (by linarith [near hy])
      (by linarith [near hz])
    linarith
  · have t1 : (a:ℝ) ≤ s := has
    have t2 : (s:ℝ) ≤ t := hst
    have tb := htb.trans hb
    obtain ⟨m,m1,m1',m2,m3⟩ := place hσ1 hr (t := t) (by linarith) tb
    obtain ⟨m',n1,n1',n2,n3⟩ := place hσ1 hr (t := s) (by linarith) (hst.trans tb)
    have hmm : m ≤ m' := by
      by_contra hlt
      have hlt' : ((m'+1 : ℕ):ℝ) ≤ m := by exact_mod_cast not_le.1 hlt
      have l1 : (meshAge r₀ σ (m'+1) : ℝ) < s := n2
      rw [meshAge_cast (by push_cast; linarith)] at l1
      have := mul_le_mul_of_nonneg_right hlt' hσ0.le
      push_cast at l1 this
      linarith
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hmm
    have g1 := abs_le.1 (F.close (e := e) hn (by linarith) m2 m3 (near hy))
    have g2 := abs_le.1 (F.close (e := e') hn (by linarith) n2 n3 (near hy))
    have g3 := abs_le.1 (F.chain hr hσ1 hn (m := m+1) (near hy) j
      (by push_cast at n1 ⊢; linarith))
    rw [show m + 1 + j = m + j + 1 by ring] at g3
    have l2 : (t:ℝ) - s ≥ j * σ - σ := by
      have l1 : (meshAge r₀ σ (m+1) : ℝ) < t := m2
      rw [meshAge_cast (by push_cast; linarith)] at l1
      push_cast at l1 n1'
      linarith
    exact abs_le.2 ⟨by linarith,by linarith⟩
  · -- two sites are joined at the speed g
    have t1 : (a:ℝ) ≤ s := has
    have t2 := before_le hst
    have t3 : (t:ℝ) ≤ b := htb
    have tb := htb.trans hb
    obtain ⟨m,m1,m1',m2,m3⟩ := place hσ1 hr (t := t) (by linarith) tb
    obtain ⟨m',n1,n1',n2,n3⟩ := place hσ1 hr (t := s) (by linarith) (t2.trans tb)
    have l1 : (meshAge r₀ σ (m+1) : ℝ) < t := m2
    have l2 : (t:ℝ) ≤ meshAge r₀ σ m := m3
    have l3 : (meshAge r₀ σ (m'+1) : ℝ) < s := n2
    have l4 : (s:ℝ) ≤ meshAge r₀ σ m' := n3
    rw [meshAge_cast (by push_cast; linarith)] at l1 l3
    rw [meshAge_cast (by linarith)] at l2 l4
    push_cast at l1 l3
    -- the number of mesh steps of the winner
    have big : ((m + 1 + 500 : ℕ):ℝ) + 100000 ≤ m' := by
      have : (100501 + (m:ℝ)) * σ ≤ m' * σ := by
        have : (100501:ℝ) * σ ≤ 119 * h - 2 * σ := by rw [hσ]; linarith
        linarith
      push_cast
      linarith [le_of_mul_le_mul_right this hσ0]
    obtain ⟨u,hu⟩ : ∃ u : ℕ, m' = m + 1 + u + 500 := ⟨m' - (m + 1 + 500),by
      have : m + 1 + 500 + 100000 ≤ m' := by exact_mod_cast big
      omega⟩
    subst hu
    have hu0 : (100000:ℝ) ≤ u := by push_cast at big; linarith
    push_cast at n1 n1' l3 l4
    have c1 : (meshAge r₀ σ (m+1) : ℝ) = r₀ - (m+1) * σ := by
      rw [meshAge_cast (by push_cast; linarith)]; push_cast; ring
    have c2 : (meshAge r₀ σ (m+1+u) : ℝ) = r₀ - (m+1+u) * σ := by
      rw [meshAge_cast (by push_cast; linarith)]; push_cast; ring
    have c3 : (meshAge r₀ σ (m+1+u+500) : ℝ) = r₀ - (m+1+u+500) * σ := by
      rw [meshAge_cast (by push_cast; linarith)]; push_cast; ring
    have uσ : 100 * h ≤ u * σ := by
      have := mul_le_mul_of_nonneg_right hu0 hσ0.le
      rw [hσ] at this ⊢; linarith
    have hyk := near (hy.trans hWρ)
    -- from t to the mesh
    obtain ⟨c₁,y₁,q₁,p₁,-⟩ := best_cut (d := d) (w := w) hn (before_lt (e := e) m2) y
    obtain ⟨a1,a2⟩ := F.calm m (by linarith) y (by linarith) t ⟨m2.le,m3⟩ _ ⟨le_rfl,m2.le⟩
      e _ _ _ p₁
    have hy₁ : |(y₁:ℝ) - k| ≤ Λ := by linarith [abs_sub_le (y₁:ℝ) y k]
    -- a best path in the slab
    have o1 : meshAge r₀ σ (m+1+u) ≤ meshAge r₀ σ (m+1) := by
      rw [← NNReal.coe_le_coe, c1, c2]; linarith
    obtain ⟨c₂,y₂,q₂,p₂,eq₂⟩ := best_cut (d := d) (w := w) (e := true) hn o1 y₁
    have lo : a ≤ meshAge r₀ σ (m+1+u) := by
      rw [← NNReal.coe_le_coe, c2]; linarith
    obtain ⟨b1,b2⟩ := M.part (m+1) u lo (m2.le.trans htb) uσ y₁ hy₁ _ _ _ p₂ eq₂
    rw [c1, c2] at b1 b2
    have len₂ : δ * ((r₀ - (m+1) * σ : ℝ) - (r₀ - (m+1+u) * σ)) ≤ h / 10 :=
      (mul_le_mul_of_nonneg_left (by linarith [show (0:ℝ) ≤ m * σ by positivity]) hδ).trans hδb
    have hzy : |(z:ℝ) - y₂| ≤ h / 5 := by
      have i1 := abs_sub_le (z:ℝ) x₀ y₂
      have i2 := abs_sub_le (x₀:ℝ) y y₂
      have i3 := abs_sub_le (y:ℝ) y₁ y₂
      rw [abs_sub_comm (x₀:ℝ) y] at i2
      rw [abs_sub_comm (y:ℝ) y₁, abs_sub_comm (y₁:ℝ) y₂] at i3
      have : 30 * (σ:ℝ) = 3 * h / 100 := by rw [hσ]; ring
      linarith
    have hzk := near (hz.trans hWρ)
    have hy₂ : |(y₂:ℝ) - k| ≤ Λ := by
      have i1 := abs_sub_le (y₂:ℝ) y₁ k
      have i2 := abs_sub_le (y₁:ℝ) y k
      have i3 := abs_sub_le (y:ℝ) x₀ k
      have : 30 * (σ:ℝ) = 3 * h / 100 := by rw [hσ]; ring
      linarith
    -- the last part joins the end to z
    obtain ⟨c₃,q₃,p₃⟩ := F.reach (m+1+u) (by push_cast; linarith) y₂ hy₂ z hzy
    have a3 := F.wide (m+1+u) (by push_cast; linarith) y₂ hy₂ _ _ _ p₃
    obtain ⟨j,q₄,p₄⟩ := stay_path hn.1 w s z true (meshAge r₀ σ (m+1+u+500))
    obtain ⟨q₅,p₅,-⟩ := p₄.paid hd
    obtain ⟨-,a5⟩ := F.calm (m+1+u+500) (by push_cast; linarith) z (by linarith) _
      ⟨n2.le.trans n3,le_rfl⟩ s ⟨n2.le,n3⟩ true _ _ _ p₅
    have o2 : meshAge r₀ σ (m+1+u+500) ≤ meshAge r₀ σ (m+1+u) := by
      rw [← NNReal.coe_le_coe, c2, c3]; linarith
    have r1 := p₃.append (T := meshAge r₀ σ (m+1+u)) (show _ ≤ _ from o2) n3 p₅
    have r2 := p₂.append (show _ ≤ _ from o1) (n3.trans o2) r1
    have r3 := p₁.append (before_lt m2) (n3.trans (o2.trans o1)) r2
    refine ⟨_,_,r3,?_⟩
    have f1 := (abs_le.1 a2).1
    have f2 := (abs_le.1 b2).1
    have f3 := (abs_le.1 a3).1
    have f5 := (abs_le.1 a5).1
    have dur : (t:ℝ) - s ≤ u * σ + 502 * σ := by linarith
    have f6 : g * ((t:ℝ) - s) ≤ (u * σ) * g + 31 * (502 * σ) := by
      have i1 := mul_le_mul_of_nonneg_left dur hg
      have i2 := mul_le_mul_of_nonneg_right hg1 (show (0:ℝ) ≤ 502 * σ by positivity)
      linarith
    have f7 : (r₀ - (m+1) * σ - (r₀ - (m+1+u) * σ) : ℝ) * g = (u * σ) * g := by ring
    rw [f7] at f2
    have f8 : (σ:ℝ) = h / 1000 := hσ
    linarith

/-- **The old continuation.** The centre is the place of a best path from k at the top of the
slab. -/
theorem old_path (hn : good n) (hσ : (σ:ℝ) = h / 1000) (hh : 1 ≤ h) (hr : r₀ ≤ r)
    (hΛ : 16 * h + 15 * len + 1 ≤ Λ) (hab : a ≤ b)
    (ha : (r₀:ℝ) - len ≤ a) (hb : b ≤ r₀) (M : SteadySlab d n w k r₀ σ h Λ g δ a b) :
    ∃ x₀ : ℤ, |(x₀:ℝ) - k| ≤ 15 * len ∧ OldPath d n w a b r₀ r x₀ k g (300 * h)
      (δ * ((b:ℝ) - a)) := by
  have ha' : (a:ℝ) ≤ b := hab
  have hb' : (b:ℝ) ≤ r₀ := hb
  have hlen : 0 ≤ len := by linarith
  obtain ⟨c,x₀,q,p,eq⟩ := best_cut (d := d) (w := w) (e := true) hn hb k
  have hx₀ := F.long b (by linarith) hb _ _ _ p
  obtain ⟨c',j,q',p',eq'⟩ := best_cut (d := d) (w := w) (e := true) hn hab x₀
  obtain ⟨m1,m2⟩ := M.whole x₀ (by linarith) _ _ _ p' eq'
  refine ⟨x₀,hx₀,⟨fun i hi => ?_,c,c',j,q,q',p,p',?_,m1,?_⟩⟩
  · obtain ⟨c₁,z,q₁,p₁,eq₁⟩ := best_cut (d := d) (w := w) (e := true) hn hr i
    obtain ⟨c₂,q₂,p₂⟩ := F.next i hi
    obtain ⟨a1,a2⟩ := F.top i hi _ _ _ p₁
    obtain ⟨-,a3⟩ := F.top i hi _ _ _ p₂
    have ik : |(i:ℝ) - k| ≤ 1 := by
      rcases hi with rfl | rfl
      · simp
      · push_cast; simp
    have zk : |(z:ℝ) - k| ≤ 15 * h + 1 := by linarith [abs_sub_le (z:ℝ) i k]
    have m0 : meshAge r₀ σ 0 = r₀ := by simp [meshAge]
    have sp := F.space 0 (by rw [Nat.cast_zero, zero_mul]; positivity) z k (by linarith)
      (by simp; linarith)
    rw [m0] at sp
    refine ⟨c₂,q₂,p₂,?_⟩
    rw [closed_rest, closed_rest, ← eq₁]
    have := (abs_le.1 a2).2
    have := (abs_le.1 a3).1
    rw [hσ] at sp
    linarith
  · rw [closed_rest, closed_rest]
    linarith
  · have := (abs_le.1 m2).2
    linarith

end MeshFacts

end TetrominoDeposition.Mix
