/-
Le Chen. The choice of the levels along the panels. The comparison of the least cost with
the target is one test of Reach, so it is measurable, and it reads the earlier panels only, so
that a consistent choice exists. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Step
public import TetrominoDeposition.Shells.Lines.Tracking

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ)

variable {X Y : AxisZ} {a s v : ℝ} {J : ℕ → Set ℤ} {x₀ : ℤ} {n : ℕ} {y k : ℤ}

/-- A rule that reads the earlier choices only has a consistent list of choices. -/
theorem consistent {β : Type*} (F : ℕ → (ℕ → β) → β) [Nonempty β]
    (hF : ∀ j e e', (∀ i < j, e i = e' i) → F j e = F j e') : ∃ e, ∀ j, e j = F j e := by
  classical
  let z : β := Classical.arbitrary β
  let step (j : ℕ) (g : ∀ i < j, β) : β := F j fun i => if h : i < j then g i h else z
  let e (j : ℕ) : β := Nat.strongRecOn j step
  have he (j : ℕ) : e j = step j fun i _ => e i := Nat.strongRecOn_eq step j
  refine ⟨e,fun j => ?_⟩
  rw [he]
  exact hF j _ _ fun i hi => dite_eq_left hi

/-- The greatest reward through n panels in the tube. -/
def Best (a s v : ℝ) (J : ℕ → Set ℤ) (x₀ : ℤ) (n : ℕ) (y k : ℤ) (X : AxisZ) : Prop :=
  Reach a s v J x₀ n y k X ∧ ∀ i, Reach a s v J x₀ n y i X → i ≤ k

theorem best_exists {B : ℤ} (h : Reach a s v J x₀ n y k X)
    (hB : ∀ i, Reach a s v J x₀ n y i X → i ≤ B) : ∃ i, Best a s v J x₀ n y i X := by
  obtain ⟨i,hi,hm⟩ := Int.exists_greatest_of_bdd ⟨B,hB⟩ ⟨k,h⟩
  exact ⟨i,hi,hm⟩

/-- The least cost is at most T exactly when the reward ⌈v n s - T⌉ is reached. -/
theorem test_iff (h : Best a s v J x₀ n y k X) (T : ℝ) :
    Reach a s v J x₀ n y ⌈v*(n*s)-T⌉ X ↔ v*(n*s)-k ≤ T := by
  constructor
  · intro hr
    have := Int.ceil_le.mp (h.2 _ hr)
    linarith
  · intro hT
    exact reach_down (Int.ceil_le.mpr (by linarith)) h.1

theorem best_zero : Best a s v J x₀ 0 x₀ 0 X := ⟨⟨rfl,le_rfl⟩,fun _ hi => hi.2⟩

/-- The least cost is a lower bound for every path in the tube. -/
theorem Best.le (h : Best a s v J x₀ n y k X) (cut : Cutting X) (hs : 0 ≤ s) {p : History}
    (hp : Tubed a s J n X p) (hi : p.start = x₀) (hf : p.finish = y) :
    v*(n*s)-k ≤ p.cost v := by
  rw [tubed_cost hp]
  have := h.2 _ ((reach_iff cut hs).mpr ⟨p,hp,hi,hf,le_rfl⟩)
  have : (p.reward:ℝ) ≤ k := by exact_mod_cast this
  linarith

/-- It is attained. -/
theorem Best.path (h : Best a s v J x₀ n y k X) (cut : Cutting X) (hs : 0 ≤ s) :
    ∃ p, Tubed a s J n X p ∧ p.start = x₀ ∧ p.finish = y ∧ p.cost v = v*(n*s)-k := by
  obtain ⟨p,hp,hi,hf,hk⟩ := (reach_iff cut hs).mp h.1
  have := h.2 _ ((reach_iff cut hs).mpr ⟨p,hp,hi,hf,le_rfl⟩)
  exact ⟨p,hp,hi,hf,by rw [tubed_cost hp,le_antisymm this hk]⟩

theorem Best.agree (he : ∀ m < n, ∀ u ∈ Icc (a+m*s) (a+m*s+s), ∀ z : Cell.Tag, z.1 ∈ J m →
      (Launch X u z ↔ Launch Y u z)) (h : Best a s v J x₀ n y k X) :
    Best a s v J x₀ n y k Y :=
  ⟨reach_agree he h.1,fun i hi => h.2 i (reach_agree (fun m hm u hu z hz =>
    (he m hm u hu z hz).symm) hi)⟩

/-- E:tt-track for the least costs in the tube. The level of panel j+1 is one exactly when
the test at panel j holds. -/
theorem tracked {y : ℕ → ℤ} {k : ℕ → ℤ} {T : ℕ → ℝ} {R₁ R₂ b : ℝ} {K : ℕ}
    (hR : 0 ≤ R₁) (hR₂ : 20*R₁ ≤ R₂) (hb : 0 ≤ b) (hy : y 0 = x₀) (hT₀ : T 0 = 0)
    (h : ∀ j ≤ K, Best a s v J x₀ j (y j) (k j) X)
    (hT : ∀ j < K, 3*R₁*b ≤ T j-T (j+1) ∧ T j-T (j+1) ≤ 5*R₁*b)
    (h₁ : ∀ j < K, Reach a s v J x₀ j (y j) ⌈v*(j*s)-T j⌉ X →
      v*(j*s)-k j-2*R₁*b ≤ v*((j+1:ℕ)*s)-k (j+1) ∧ v*((j+1:ℕ)*s)-k (j+1) ≤ v*(j*s)-k j)
    (h₂ : ∀ j < K, ¬ Reach a s v J x₀ j (y j) ⌈v*(j*s)-T j⌉ X →
      v*(j*s)-k j-2*R₂*b ≤ v*((j+1:ℕ)*s)-k (j+1) ∧
        v*((j+1:ℕ)*s)-k (j+1) ≤ v*(j*s)-k j-10*R₁*b) :
    ∀ j ≤ K, |v*(j*s)-k j-T j| ≤ 3*R₂*b := by
  have h₀ : k 0 = 0 := by
    have hh := h 0 K.zero_le
    rw [hy] at hh
    exact le_antisymm hh.1.2 (hh.2 0 ⟨rfl,le_rfl⟩)
  refine track (U := fun j => v*(j*s)-k j) hR hR₂ hb (by simp [h₀,hT₀]) hT ?_ ?_
  · intro j hj hu
    obtain ⟨hl,hr⟩ := h₁ j hj ((test_iff (h j hj.le) _).mpr hu)
    exact ⟨by linarith,by linarith⟩
  · intro j hj hu
    obtain ⟨hl,hr⟩ := h₂ j hj fun ht => hu.not_ge ((test_iff (h j hj.le) _).mp ht)
    exact ⟨by linarith,by linarith⟩

end TetrominoDeposition.Shells.Lines
