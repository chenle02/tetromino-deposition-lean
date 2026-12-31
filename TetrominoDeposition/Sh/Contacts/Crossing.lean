/-
Le Chen. T:sh-order. Book, Chapter 20. Adapted from
TetrominoDeposition/Exchange/Proof.lean (L:exchange-starts). For the square each launch earns
one, so we track the total word length.
-/
module

public import TetrominoDeposition.Sh.AnchorContactsTarget
import TetrominoDeposition.Graphical.Paths
import TetrominoDeposition.Cell.RouteSize

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Contacts

open Graphical Set

variable {n : Counts} {b : Marks} {s u : Time} {w : Set Time}
  {x a r z : ℤ} {g : Mark} {cs : List ℤ}

-- At an untouched column, cutting off the interval from u onwards
-- preserves exactly the same routes, including stays and empty lists.
private lemma cut_quiet (sub : Ioo s u ⊆ w) (lo : ∀ v ∈ w, s < v)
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

private lemma split_latest (hn : regular n) (l : Last n b x w u a g)
    (h : Route n b s x w cs r z) :
    ∃ c ∈ readers g, ∃ ds v, cs = c :: ds ∧ z = weight g (x-a) c + v ∧
      Route n b s (a+c) (Ioo s u) ds r v := by
  obtain ⟨c, hc, ⟨ds, r', v⟩, tail, e⟩ := l.split_path hn (p := (cs, r, z)) (s := s) h
  simp only [extend, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact ⟨c, hc, ds, v, rfl, rfl, tail⟩

-- At each stage w is (s,t] or (s,t). Induct on the lengths of the two
-- given routes, without bounding the depth of any other route.
private lemma exchange_length_window (hn : regular n)
    (fit : Cell.offsetsFit b {0} {-1, 0, 1}) (s : Time) (k : ℕ) :
    ∀ {t : Time} {w : Set Time}, Ioo s t ⊆ w → w ⊆ Ioc s t →
    ∀ {x y : ℤ}, x ≤ y →
    ∀ {xs ys : List ℤ} {p q i j : ℤ}, xs.length + ys.length < k →
      Route n b s x w xs p i → Route n b s y w ys q j → q ≤ p →
      ∃ xs' ys' i' j', Route n b s x w xs' q i' ∧
        Route n b s y w ys' p j' ∧ xs'.length + ys'.length = xs.length + ys.length := by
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
      obtain ⟨c, read, cs, v, rfl, rfl, tx⟩ := split_latest hn ⟨mem, fire, jx, lastX⟩ hx
      -- Single-site marks cannot cover both columns. The reader can
      -- reach the other column but cannot pass it.
      obtain ⟨hx₀, hc⟩ := Cell.fits_launch fit fire jx read
      simp only [Finset.mem_singleton, Finset.mem_insert] at hx₀ hc
      have cy : ¬cover n b y u := by
        rintro ⟨a', g', fire', jy⟩
        obtain ⟨rfl, rfl⟩ := same_launch hn fire fire'
        have hy₀ := (Cell.fits_launch fit fire jy read).1
        simp only [Finset.mem_singleton] at hy₀
        omega
      have order : a+c ≤ y := by omega
      have quiet : ∀ v ∈ w, cover n b y v → v < u := fun v hv h =>
        (lastY v hv h).lt_of_ne fun e => cy (e ▸ h)
      obtain ⟨cs', ys', v', j', tx', hy', sum⟩ :=
        ih (t := u) Subset.rfl Ioo_subset_Ioc_self order
          (by
            simp only [List.length_cons] at size
            omega) tx ((cut_quiet sub lo quiet).mp hy) hpq
      refine ⟨c :: cs', ys', _, _, .step mem fire jx lastX read tx',
        (cut_quiet sub lo quiet).mpr hy', ?_⟩
      simp only [List.length_cons]
      omega
    · -- Only y steps. Its reader stays weakly to the right of x.
      obtain ⟨a, g, fire, jy⟩ := hit.resolve_left cx
      obtain ⟨d, read, ds, z, rfl, rfl, ty⟩ := split_latest hn ⟨mem, fire, jy, lastY⟩ hy
      obtain ⟨hy₀, hd⟩ := Cell.fits_launch fit fire jy read
      simp only [Finset.mem_singleton, Finset.mem_insert] at hy₀ hd
      have order : x ≤ a+d := by omega
      have quiet : ∀ v ∈ w, cover n b x v → v < u := fun v hv h =>
        (lastX v hv h).lt_of_ne fun e => cx (e ▸ h)
      obtain ⟨xs', ds', i', z', hx', ty', sum⟩ :=
        ih (t := u) Subset.rfl Ioo_subset_Ioc_self order
          (by
            simp only [List.length_cons] at size
            omega) ((cut_quiet sub lo quiet).mp hx) ty hpq
      refine ⟨xs', d :: ds', _, _, (cut_quiet sub lo quiet).mpr hx',
        .step mem fire jy lastY read ty', ?_⟩
      simp only [List.length_cons]
      omega

/-- Two square routes with reversed endpoints can exchange tails while
preserving the total number of launches, including stays. -/
lemma exchange_length {n : Counts} {s t : Time} {x y p q i j : ℤ} {xs ys : List ℤ}
    (hn : regular n) (hxy : x < y)
    (hx : Route n (Cell.marks full) s x (Ioc s t) xs p i)
    (hy : Route n (Cell.marks full) s y (Ioc s t) ys q j) (hpq : q ≤ p) :
    ∃ xs' ys' i' j', Route n (Cell.marks full) s x (Ioc s t) xs' q i' ∧
      Route n (Cell.marks full) s y (Ioc s t) ys' p j' ∧
      xs'.length + ys'.length = xs.length + ys.length :=
  exchange_length_window hn (Cell.cell_fit full) s (xs.length + ys.length + 1)
    (t := t) (w := Ioc s t) Ioo_subset_Ioc_self Subset.rfl hxy.le
    (xs := xs) (ys := ys) (i := i) (j := j) (Nat.lt_succ_self _) hx hy hpq

end TetrominoDeposition.Sh.Contacts
