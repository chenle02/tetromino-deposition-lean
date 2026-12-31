/-
Le Chen. Proof. The finite graph of L:tt-repeat: heights by the largest subcost, and the
certificate exposed between two heights. No clocks occur here. Book, Chapter 16.
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Find
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Shells.Repeat

open Finset

/-- The state at a site decides the allowed steps and their costs. A larger
state keeps each allowed step and does not raise its cost. -/
structure Graph (V T : Type*) [LE T] where
  ok : T → V → V → Prop
  w : T → V → V → ℝ
  keep : ∀ {s t i j}, s ≤ t → ok s i j → ok t i j
  less : ∀ {s t i j}, s ≤ t → ok s i j → w t i j ≤ w s i j

namespace Graph

variable {V T : Type*} [LE T] (G : Graph V T)

def Follows (x : ℕ → V → T) (p : ℕ → V) (m n : ℕ) : Prop :=
  ∀ l, m ≤ l → l < n → G.ok (x l (p l)) (p l) (p (l+1))

def cost (x : ℕ → V → T) (p : ℕ → V) (m n : ℕ) : ℝ :=
  ∑ l ∈ Ico m n, G.w (x l (p l)) (p l) (p (l+1))

/-- All subcosts between m and n are at most r. -/
def Peak (x : ℕ → V → T) (p : ℕ → V) (m n : ℕ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ a b, m ≤ a → a ≤ b → b ≤ n → G.cost x p a b ≤ r

/-- The charged height of (m,y) is at most r. -/
def Low (x : ℕ → V → T) (c : V → ℝ) (r : ℝ) (m : ℕ) (y : V) : Prop :=
  ∃ p, G.Follows x p 0 m ∧ p m = y ∧ ∃ ρ, G.Peak x p 0 m ρ ∧ c (p 0) + ρ ≤ r

/-- A confined connection from A to B in M steps with all subcosts at most r. -/
def Box (x : ℕ → V → T) (M : ℕ) (A B J : Set V) (r : ℝ) : Prop :=
  ∃ p, G.Follows x p 0 M ∧ (∀ l ≤ M, p l ∈ J) ∧ p 0 ∈ A ∧ p M ∈ B ∧ G.Peak x p 0 M r

variable {G} {x x' : ℕ → V → T} {c : V → ℝ} {p q : ℕ → V} {r t b h ρ : ℝ} {m n M : ℕ} {y : V}

lemma Low.mono (h : G.Low x c r m y) (hr : r ≤ t) : G.Low x c t m y := by
  obtain ⟨p, h1, h2, ρ, h3, h4⟩ := h
  exact ⟨p, h1, h2, ρ, h3, h4.trans hr⟩

/-- The largest subcost of concatenated paths is at most the sum. -/
lemma Low.join (h : G.Low x c r m (q m)) (hmn : m ≤ n) (hq : G.Follows x q m n)
    (hp : G.Peak x q m n ρ) : G.Low x c (r+ρ) n (q n) := by
  classical
  obtain ⟨p, hf, he, σ, hσ, hr⟩ := h
  let z : ℕ → V := fun l => if l ≤ m then p l else q l
  have z1 : ∀ l, l ≤ m → z l = p l := fun l hl => ite_eq_left hl
  have z2 : ∀ l, m ≤ l → z l = q l := fun l hl => by
    rcases hl.eq_or_lt with rfl | hl
    · rw [z1 _ le_rfl, he]
    · exact ite_eq_right (not_le.2 hl)
  have c1 : ∀ a b, b ≤ m → G.cost x z a b = G.cost x p a b := fun a b hb =>
    sum_congr rfl fun l hl => by
      have := (mem_Ico.1 hl).2
      rw [z1 l (by omega), z1 (l+1) (by omega)]
  have c2 : ∀ a b, m ≤ a → G.cost x z a b = G.cost x q a b := fun a b ha =>
    sum_congr rfl fun l hl => by
      have := (mem_Ico.1 hl).1
      rw [z2 l (by omega), z2 (l+1) (by omega)]
  refine ⟨z, fun l _ hl => ?_, z2 n hmn, σ+ρ, ⟨add_nonneg hσ.1 hp.1, fun a b _ hab hb => ?_⟩, ?_⟩
  · by_cases hm : l < m
    · rw [z1 l hm.le, z1 (l+1) hm]; exact hf l (Nat.zero_le _) hm
    · rw [z2 l (by omega), z2 (l+1) (by omega)]; exact hq l (by omega) hl
  · rcases le_total b m with h1 | h1
    · rw [c1 a b h1]; linarith [hσ.2 a b (Nat.zero_le _) hab h1, hp.1]
    rcases le_total m a with h2 | h2
    · rw [c2 a b h2]; linarith [hp.2 a b h2 hab hb, hσ.1]
    have : G.cost x z a b = G.cost x z a m + G.cost x z m b :=
      (sum_Ico_consecutive _ h2 h1).symm
    rw [this, c1 a m le_rfl, c2 m b le_rfl]
    exact add_le_add (hσ.2 a m (Nat.zero_le _) h2 le_rfl) (hp.2 m b le_rfl h1 hb)
  · rw [z1 0 (Nat.zero_le _)]; linarith

/-- The states at the sources of height in (b-h, b+2h] certify that no confined
connection has all subcosts at most 2h: neither lowering these states nor any
change elsewhere creates one. -/
theorem exposed {A B J : Set V} (hb : 0 ≤ b) (hh : 0 ≤ h) (hbt : b + 2*h ≤ t)
    (start : ∀ y ∈ A, G.Low x c 0 0 y) (stop : ∀ y ∈ B, ¬ G.Low x c t M y)
    (next : ∀ m < M, ∀ y ∈ J, ∀ z ∈ J, (∃ s, G.ok s y z) → ∀ r ≤ t,
      G.Low x c r m y → G.Low x c (r+h) (m+1) z)
    (hx : ∀ m < M, ∀ y ∈ J, G.Low x c (b+2*h) m y → ¬ G.Low x c (b-h) m y → x' m y ≤ x m y) :
    ¬ G.Box x' M A B J (2*h) := by
  classical
  rintro ⟨p, hf, hJ, hA, hB, hp⟩
  have hex : ∃ m, m ≤ M ∧ ¬ G.Low x c (b+2*h) m (p m) :=
    ⟨M, le_rfl, fun hl => stop _ hB (hl.mono hbt)⟩
  obtain ⟨n, ⟨hn, hhigh⟩, hmin⟩ : ∃ n, (n ≤ M ∧ ¬ G.Low x c (b+2*h) n (p n)) ∧
      ∀ l < n, G.Low x c (b+2*h) l (p l) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun l hl => by
      have h1 := Nat.find_min hex hl
      have h2 : l ≤ M := hl.le.trans (Nat.find_spec hex).1
      by_contra h3
      exact h1 ⟨h2, h3⟩⟩
  let Q : ℕ → Prop := fun l => G.Low x c b l (p l)
  have h0 : Q 0 := (start _ hA).mono hb
  obtain ⟨m, hmn, hm, hlast⟩ : ∃ m ≤ n, Q m ∧ ∀ l, m < l → l ≤ n → ¬ Q l :=
    ⟨Nat.findGreatest Q n, Nat.findGreatest_le n, Nat.findGreatest_spec (Nat.zero_le n) h0,
      fun l h1 h2 => Nat.findGreatest_is_greatest h1 h2⟩
  have hmn' : m < n := lt_of_le_of_ne hmn fun he => hhigh (he ▸ hm.mono (by linarith))
  have hle : ∀ l, m ≤ l → l < n → x' l (p l) ≤ x l (p l) := by
    intro l h1 h2
    refine hx l (by omega) _ (hJ l (by omega)) (hmin l h2) fun hl => ?_
    rcases h1.eq_or_lt with rfl | h1
    · have := next m (by omega) _ (hJ m (by omega)) _ (hJ (m+1) (by omega))
        ⟨_, hf m (Nat.zero_le _) (by omega)⟩ (b-h) (by linarith) hl
      exact hlast (m+1) (by omega) (by omega) (this.mono (by linarith))
    · exact hlast l h1 h2.le (hl.mono (by linarith))
  refine hhigh (hm.join hmn (fun l h1 h2 => G.keep (hle l h1 h2) (hf l (Nat.zero_le _) (by omega)))
    ⟨hp.1, fun a d h1 h2 h3 => ?_⟩)
  refine le_trans (sum_le_sum fun l hl => ?_) (hp.2 a d (Nat.zero_le _) h2 (h3.trans hn))
  have := mem_Ico.1 hl
  exact G.less (hle l (by omega) (by omega)) (hf l (Nat.zero_le _) (by omega))

end Graph

end TetrominoDeposition.Shells.Repeat
