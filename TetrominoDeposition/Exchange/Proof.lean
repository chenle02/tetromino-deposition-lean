/-
L:exchange-starts on the integer line (Book, Chapter 10). The statement is in StartsTarget.lean.
-/
module

public import TetrominoDeposition.Exchange.StartsTarget
import TetrominoDeposition.Graphical.Paths

open Set TetrominoDeposition.Graphical

namespace TetrominoDeposition.Exchange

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
private lemma exchange_window (hn : regular n) (b : Marks) (s : Time) (k : ℕ) :
    ∀ {t : Time} {w : Set Time}, Ioo s t ⊆ w → w ⊆ Ioc s t →
    ∀ {x y : ℤ}, x ≤ y →
    ∀ {xs ys : List ℤ} {p q i j : ℤ}, xs.length + ys.length < k →
      Route n b s x w xs p i → Route n b s y w ys q j → p ≥ q →
      ∃ xs' ys' i' j', Route n b s x w xs' q i' ∧
        Route n b s y w ys' p j' ∧ i' + j' = i + j := by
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
        unfold weight
        omega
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
      exact ⟨_, _, _, _, .step mem fire jx lastX read tx', (cut sub lo quiet).mpr hy', by omega⟩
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
      exact ⟨_, _, _, _, (cut sub lo quiet).mpr hx', .step mem fire jy lastY read ty', by omega⟩

/-- Reversed endpoints on the line, for the proposition in StartsTarget.lean. -/
public theorem exchangeStarts : ExchangeStarts := by
  intro n b hn s t _ x y hxy xs ys p q i j hx hy hpq
  exact exchange_window hn b s (xs.length + ys.length + 1) (t := t) (w := Ioc s t)
    Ioo_subset_Ioc_self Subset.rfl hxy.le (xs := xs) (ys := ys) (i := i) (j := j)
    (Nat.lt_succ_self _) hx hy hpq

end TetrominoDeposition.Exchange
