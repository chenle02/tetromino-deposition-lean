/- Le Chen. Read the two variational problems on centered lattice labels.
The backward problem takes the negative of the minimum. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Expected

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set
namespace TetrominoDeposition.Goe.Geo.Tilt

def window (L : ℕ) (rev : Bool) (x : ℤ) :=
  if rev then Icc (x - ray L) (x + L - ray L) else Icc (x + ray L - L) (x + ray L)

lemma self_window (L : ℕ) (rev : Bool) (x : ℤ) : x ∈ window L rev x := by
  unfold window ray; split <;> simp only [mem_Icc] <;> omega

instance (L : ℕ) (rev : Bool) (x : ℤ) : Finite (window L rev x) := by
  unfold window; split <;> infer_instance

instance (L : ℕ) (rev : Bool) (x : ℤ) : Nonempty (window L rev x) := ⟨⟨x,self_window ..⟩⟩

def bill (n L : ℕ) (rev : Bool) (w : Weights) (x k : ℤ) : ℝ :=
  if rev then scaled n w L x (k + ray L) + ((w (x,0):ℝ) - w (k + ray L,L)) / height n
  else scaled n w L k (x + ray L)

def offer (n L : ℕ) (rev : Bool) (w : Weights) (u : Row) (x k : ℤ) :=
  (if rev then -u k else u k) + bill n L rev w x k

def best (n L : ℕ) (rev : Bool) (w : Weights) (u : Row) (x : ℤ) :=
  ⨆ k : window L rev x, offer n L rev w u x k

lemma best_spec (n L : ℕ) (rev : Bool) (w : Weights) (u : Row) (x : ℤ) :
    IsGreatest (offer n L rev w u x '' window L rev x) (best n L rev w u x) := by
  rw [image_eq_range]
  exact Finite.isGreatest_ciSup (fun k : window L rev x => offer n L rev w u x k)

lemma passage_read (i l : ℤ) (L : ℕ) (j : ℤ) :
    Measurable (fun w : Weights => passage w i l L j) := by
  induction L generalizing j with
  | zero => simp [passage]
  | succ L ih =>
    simp only [passage]
    split_ifs <;> fun_prop

lemma best_read (n L : ℕ) (rev : Bool) (x : ℤ) :
    Measurable (fun q : Row × Weights => best n L rev q.2 q.1 x) := by
  apply Measurable.iSup
  intro k
  have hr (i j : ℤ) : Measurable (fun q : Row × Weights => passage q.2 i 0 L j) :=
    (passage_read _ _ _ _).comp measurable_snd
  unfold offer bill scaled centred
  cases rev <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

lemma best_output (hmax : RowMaximum) {n : ℕ} (hn : 0 < n) (L : ℕ) (w : Weights)
    (s : Sample) (x : ℤ) :
    best n L false w (scaledH n s) x = output n L w s (x + ray L) :=
  (best_spec _ _ _ _ _ _).unique (maximum hmax hn w s L _)

end TetrominoDeposition.Goe.Geo.Tilt
