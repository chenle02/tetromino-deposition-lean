/-
Le Chen. S6 insertion. Reconstruct the merged list from rational observations. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Insertion.AtomList
public import TetrominoDeposition.Shells.Insertion.ReadDecode

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

variable {b : Band} {x d y : Code}

def fuse (b : Band) (x d : Code) :=
  decode b (fun p => bits b x p || bits b d p)

lemma fuse_meas (b : Band) : Measurable (uncurry (fuse b)) := by
  refine (decode_meas b).comp (Measurable.of_eval fun p => ?_)
  exact (measurable_of_countable (fun a : Bool × Bool => a.1 || a.2)).comp
    ((((bits_meas b).comp measurable_fst).eval (a := p)).prodMk
      (((bits_meas b).comp measurable_snd).eval (a := p)))

lemma fuse_eq (hy : Proper b y) (he : ∀ t z, Holds y t z ↔ Holds x t z ∨ Holds d t z) :
    fuse b x d = y := by
  have hk : (fun p => bits b x p || bits b d p) = bits b y := by
    funext p
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true,bits_true,bits_true,bits_true]
    simp_rw [he]
    grind
  rw [fuse,hk,decode_bits hy]

lemma fuse_merged (hx : Proper b x) (hf : Fresh b x d) : Merged b x d (fuse b x d) := by
  have hi : ∀ t z, Holds x t z ∨ Holds d t z → t ∈ Ioo 0 b.span ∧ z.1 ∈ b.sites :=
    fun _ _ h => h.elim (proper_holds hx) (proper_holds hf.1)
  have hu : ∀ t z w, Holds x t z ∨ Holds d t z → Holds x t w ∨ Holds d t w → z = w := by
    rintro t z w (hz|hz) (hw|hw)
    · exact proper_tag hx hz hw
    · exact (hf.2.2 t z w hz hw).elim
    · exact (hf.2.2 t w z hw hz).elim
    · exact proper_tag hf.1 hz hw
  have ht : {t | ∃ z, Holds x t z ∨ Holds d t z}.Finite := by
    refine ((times_finite x).union (times_finite d)).subset ?_
    rintro _ ⟨z,hz|hz⟩
    · exact .inl ⟨z,hz⟩
    · exact .inr ⟨z,hz⟩
  obtain ⟨y,hy,he⟩ := code_exists b _ ht hu hi
  rw [fuse_eq hy he]
  exact merged_of_points hx hf hy he

end TetrominoDeposition.Shells.Insertion
