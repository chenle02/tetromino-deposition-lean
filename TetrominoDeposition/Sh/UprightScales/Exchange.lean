/-
Le Chen. T:sh-order, I4a, following SQ1 Q4. Exchange preserving the sum of the two word
rewards, Chapter 20. Adapted from Exchange/Proof.lean, including its private route induction.
At a shared launch exchange the two reader offsets as well as the tails. Adapted from
Sh/Scales/Exchange.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.Words
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical

private lemma reward_cons (ρ : ℝ) (c : ℤ) (xs : List ℤ) :
    reward ρ (c :: xs) = reward ρ [c] + reward ρ xs :=
  reward_append ρ [c] xs

-- Every column strictly between the output and the reader is written.
-- An edge reader can equal the first unwritten column on either side.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private lemma between_written : ∀ g : Mark, ∀ j ∈ footprint g, ∀ c ∈ readers g,
    (∀ k ∈ Finset.Ioo j c, k ∈ footprint g) ∧
    (∀ k ∈ Finset.Ioo c j, k ∈ footprint g) := by
  decide

variable {n : Counts} {b : Marks} {s u : Time} {w : Set Time}
  {x a r z : ℤ} {g : Mark} {cs : List ℤ}

-- At an untouched column, cutting off the interval from u onwards
-- preserves exactly the same routes, including stays and empty lists.
private lemma cut (sub : Ioo s u ⊆ w) (lo : ∀ v ∈ w, s < v)
    (quiet : ∀ v ∈ w, cover n b x v → v < u) :
    Route n b s x w cs r z ↔ Route n b s x (Ioo s u) cs r z := by
  constructor
  · intro h
    cases h with
    | stop none => exact .stop fun v hv => none v (sub hv)
    | step hv fire hit last read tail =>
      exact .step ⟨lo _ hv, quiet _ hv ⟨_, _, fire, hit⟩⟩ fire hit
        (fun v hv' => last v (sub hv')) read tail
  · intro h
    cases h with
    | stop none => exact .stop fun v hv hc => none v ⟨lo v hv, quiet v hv hc⟩ hc
    | step hv fire hit last read tail =>
      exact .step (sub hv) fire hit
        (fun v hv' hc => last v ⟨lo v hv', quiet v hv' hc⟩ hc) read tail

private lemma split (hn : regular n) (l : Last n b x w u a g)
    (h : Route n b s x w cs r z) :
    ∃ c ∈ readers g, ∃ ds v, cs = c :: ds ∧ z = weight g (x-a) c + v ∧
      Route n b s (a+c) (Ioo s u) ds r v := by
  obtain ⟨c, hc, ⟨ds, r', v⟩, tail, e⟩ := l.split_path hn (p := (cs, r, z)) (s := s) h
  simp only [extend, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact ⟨c, hc, ds, v, rfl, rfl, tail⟩

-- At each stage w is (s,t] or (s,t). Induct on the lengths of the two
-- given routes, without bounding the depth of any other route.
private lemma exchange_window (ρ : ℝ) (hn : regular n) (b : Marks) (s : Time) (k : ℕ) :
    ∀ {t : Time} {w : Set Time}, Ioo s t ⊆ w → w ⊆ Ioc s t →
    ∀ {x y : ℤ}, x ≤ y →
    ∀ {xs ys : List ℤ} {p q i j : ℤ}, xs.length + ys.length < k →
      Route n b s x w xs p i → Route n b s y w ys q j → p ≥ q →
      ∃ xs' ys' i' j', Route n b s x w xs' q i' ∧
        Route n b s y w ys' p j' ∧ reward ρ xs' + reward ρ ys' = reward ρ xs + reward ρ ys := by
  classical
  induction k with
  | zero =>
    intros
    omega
  | succ k ih =>
    intro t w inner outer x y hxy xs ys p q i j size hx hy hpq
    -- At a shared column, exchange the entire remaining routes.
    rcases hxy.eq_or_lt with rfl | lt
    · exact ⟨ys, xs, j, i, hy, hx, add_comm _ _⟩
    -- Take the latest launch covering either column.
    let S := {v | v ∈ w ∧ (cover n b x v ∨ cover n b y v)}
    have fin : S.Finite := by
      apply ((cover_finite hn b x t).union (cover_finite hn b y t)).subset
      rintro v ⟨hv, hit | hit⟩
      · exact .inl ⟨(outer hv).2, hit⟩
      · exact .inr ⟨(outer hv).2, hit⟩
    have nonempty : fin.toFinset.Nonempty := by
      by_contra empty
      have no : ∀ v ∈ w, ¬(cover n b x v ∨ cover n b y v) :=
        fun v hv h => empty ⟨v, fin.mem_toFinset.mpr ⟨hv, h⟩⟩
      -- If neither column was written, both routes have to be empty.
      have px : p = x := by
        cases hx with
        | stop => rfl
        | step hv fire hit => exact (no _ hv (.inl ⟨_, _, fire, hit⟩)).elim
      have qy : q = y := by
        cases hy with
        | stop => rfl
        | step hv fire hit => exact (no _ hv (.inr ⟨_, _, fire, hit⟩)).elim
      omega
    obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image _ id nonempty
    obtain ⟨mem, hit⟩ := fin.mem_toFinset.mp hu
    have lastX : ∀ v ∈ w, cover n b x v → v ≤ u :=
      fun v hv h => hmax v (fin.mem_toFinset.mpr ⟨hv, .inl h⟩)
    have lastY : ∀ v ∈ w, cover n b y v → v ≤ u :=
      fun v hv h => hmax v (fin.mem_toFinset.mpr ⟨hv, .inr h⟩)
    have sub : Ioo s u ⊆ w := fun _ hv => inner ⟨hv.1, hv.2.trans_le (outer mem).2⟩
    have lo : ∀ v ∈ w, s < v := fun _ hv => (outer hv).1
    by_cases cx : cover n b x u
    · obtain ⟨a, g, fire, jx⟩ := cx
      obtain ⟨c, read, cs, v, rfl, rfl, tx⟩ := split hn ⟨mem, fire, jx, lastX⟩ hx
      by_cases cy : cover n b y u
      · -- Common launch. Each output can read the other input.
        obtain ⟨a', g', fire', jy⟩ := cy
        obtain ⟨rfl, rfl⟩ := same_launch hn fire fire'
        obtain ⟨d, read', ds, z, rfl, rfl, ty⟩ := split hn ⟨mem, fire, jy, lastY⟩ hy
        refine ⟨_, _, _, _, .step mem fire jx lastX read' ty,
          .step mem fire jy lastY read tx, ?_⟩
        exact add_comm _ _
      -- Only x steps. Its reader may reach y, but cannot pass it.
      have order : a+c ≤ y := by
        by_contra! h
        exact cy ⟨a, g, fire, (between_written g _ jx c read).1 (y-a)
          (Finset.mem_Ioo.mpr (by omega))⟩
      have quiet : ∀ v ∈ w, cover n b y v → v < u := fun v hv h =>
        (lastY v hv h).lt_of_ne fun e => cy (e ▸ h)
      obtain ⟨cs', ys', v', j', tx', hy', sum⟩ :=
        ih (t := u) Subset.rfl Ioo_subset_Ioc_self order
          (by simp only [List.length_cons] at size; omega) tx ((cut sub lo quiet).mp hy) hpq
      exact ⟨_, _, _, _, .step mem fire jx lastX read tx', (cut sub lo quiet).mpr hy', by
        rw [reward_cons ρ c cs', reward_cons ρ c cs]
        linarith only [sum]⟩
    · -- Only y steps. Its reader stays weakly to the right of x.
      obtain ⟨a, g, fire, jy⟩ := hit.resolve_left cx
      obtain ⟨d, read, ds, z, rfl, rfl, ty⟩ := split hn ⟨mem, fire, jy, lastY⟩ hy
      have order : x ≤ a+d := by
        by_contra! h
        exact cx ⟨a, g, fire, (between_written g _ jy d read).2 (x-a)
          (Finset.mem_Ioo.mpr (by omega))⟩
      have quiet : ∀ v ∈ w, cover n b x v → v < u := fun v hv h =>
        (lastX v hv h).lt_of_ne fun e => cx (e ▸ h)
      obtain ⟨xs', ds', i', z', hx', ty', sum⟩ :=
        ih (t := u) Subset.rfl Ioo_subset_Ioc_self order
          (by simp only [List.length_cons] at size; omega) ((cut sub lo quiet).mp hx) ty hpq
      exact ⟨_, _, _, _, (cut sub lo quiet).mpr hx', .step mem fire jy lastY read ty', by
        rw [reward_cons ρ d ds', reward_cons ρ d ds]
        linarith only [sum]⟩

lemma exchange_moves {ρ f g' : ℝ} {t : Time} {b : Cell.Bits} {i j y : ℤ} {ds : List ℤ}
    (hn : regular n) (hij : i ≤ j) (hyx : y ≤ x)
    (h₁ : moves ρ n b s i (Ioc s t) cs x f) (h₂ : moves ρ n b s j (Ioc s t) ds y g') :
    ∃ c e, c ∈ valuesAt ρ n b s t y i ∧ e ∈ valuesAt ρ n b s t x j ∧ c + e = f + g' := by
  obtain ⟨⟨a,ha⟩,rfl⟩ := h₁
  obtain ⟨⟨d,hd⟩,rfl⟩ := h₂
  obtain ⟨us,vs,u,v,hu,hv,he⟩ :=
    exchange_window ρ hn (Cell.marks b) s (cs.length + ds.length + 1) (t := t) (w := Ioc s t)
      Ioo_subset_Ioc_self Subset.rfl hij (xs := cs) (ys := ds) (i := a) (j := d)
      (Nat.lt_succ_self _) ha hd hyx
  exact ⟨_, _, ⟨us, ⟨u,hu⟩, rfl⟩, ⟨vs, ⟨v,hv⟩, rfl⟩, he⟩

end TetrominoDeposition.Sh.UprightScales
