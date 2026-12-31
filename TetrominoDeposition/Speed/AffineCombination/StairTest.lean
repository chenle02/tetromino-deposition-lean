/-
Le Chen. Unit A3 AffineCombination: the measurable staircase word test on a
slab. A tuple of block clock fields passes when block routes given by
`Confined.word` join into one route with the reward condition and confined
positions in each block. On regular counts this implies `inStrip` with radius
`W + Rad_gap` and the specified loss. Uses `word_meas`, `word_iff`,
`join_blocks_route`, `block_cut_decomp` and `route_prefix_unique`.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.MeshStair
public import TetrominoDeposition.Speed.AffineCombination.RouteJoin

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages
open TetrominoDeposition.Ages.Diagram

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

def lstZ (l : List ℤ) (k : ℕ) : ℤ := l.getD k 0
def lstLL (l : List (List ℤ)) (k : ℕ) : List ℤ := l.getD k []

def TupleGood (dP : Time) (c : ℕ → ℤ) (W : ℝ) (N : ℕ)
    (RewOK : (ℕ → ℤ) → (ℕ → ℤ) → (ℕ → List ℤ) → Prop)
    (Fs : Fin N → ClockField) : Prop :=
  ∃ (pos wts : List ℤ) (lists : List (List ℤ)),
    RewOK (lstZ pos) (lstZ wts) (lstLL lists) ∧
    (∀ k : Fin N, Diagram.confined W (lstLL lists (k : ℕ))
      (lstZ pos ((k : ℕ) + 1) - c (k : ℕ))) ∧
    (∀ k : Fin N, Confined.word (Fs k) dP (lstLL lists (k : ℕ))
      (lstZ pos ((k : ℕ) + 1) - c (k : ℕ)) (Ioc 0 dP)
      (lstZ pos (k : ℕ) - c (k : ℕ)) (lstZ wts (k : ℕ)))

lemma tupleWord_meas (dP : Time) (cs : List ℤ) (x y q : ℤ) :
    MeasurableSet {g : ClockField | Confined.word g dP cs y (Ioc 0 dP) x q} := by
  apply Confined.word_meas dP cs x y q (fun _ => Ioc 0 dP)
  intro i p
  exact (Confined.arrive_meas dP i p) measurableSet_Ioc

lemma tupleGood_meas (dP : Time) (c : ℕ → ℤ) (W : ℝ) (N : ℕ)
    (RewOK : (ℕ → ℤ) → (ℕ → ℤ) → (ℕ → List ℤ) → Prop) :
    MeasurableSet {Fs : Fin N → ClockField |
      TupleGood dP c W N RewOK Fs} := by
  unfold TupleGood
  apply test_exists
  intro pos
  apply test_exists
  intro wts
  apply test_exists
  intro lists
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · exact test_const _
  · rw [Set.ofPred_and]
    apply MeasurableSet.inter
    · apply test_forall
      intro k
      exact test_const _
    · apply test_forall
      intro k
      have hmp : Measurable (fun Fs : Fin N → ClockField => Fs k) :=
        measurable_pi_apply k
      exact hmp (tupleWord_meas dP (lstLL lists (k.val : ℕ))
        (lstZ pos (k.val : ℕ) - c (k.val : ℕ))
        (lstZ pos ((k.val : ℕ) + 1) - c (k.val : ℕ)) (lstZ wts (k.val : ℕ)))

lemma exists_block_of_mem {cuts : ℕ → Time}
    {N : ℕ} (hN : 1 ≤ N) {r : Time} (hr : r ∈ Icc (cuts 0) (cuts N)) :
    ∃ j : Fin N, r ∈ Icc (cuts (j : ℕ)) (cuts ((j : ℕ) + 1)) := by
  classical
  have hNm : (N - 1) + 1 = N := by omega
  have hex : ∃ k : ℕ, r ≤ cuts (k + 1) := by
    refine ⟨N - 1, ?_⟩
    rw [hNm]
    exact hr.2
  have hj_spec : r ≤ cuts (Nat.find hex + 1) := Nat.find_spec hex
  have hj_le : Nat.find hex ≤ N - 1 :=
    Nat.find_le (by rw [hNm]; exact hr.2)
  have hjN : Nat.find hex < N := by omega
  have hj_low : cuts (Nat.find hex) ≤ r := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]
      exact hr.1
    · have hm := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      have hidx : (Nat.find hex - 1) + 1 = Nat.find hex := by omega
      rw [hidx] at hm
      exact le_of_lt (lt_of_not_ge hm)
  exact ⟨⟨Nat.find hex, hjN⟩, hj_low, hj_spec⟩

lemma block_route_of_word {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
    {ω : Ω} {F : ClockField} {a dP : Time} {c : ℤ} {W : ℝ}
    {cs : List ℤ} {y_rel x_rel q : ℤ}
    (hn : regular (X.N ω))
    (hTr : Confined.Tracks F (X.N ω) (X.B ω) a dP c W)
    (hc : Diagram.confined W cs y_rel)
    (hw : Confined.word F dP cs y_rel (Ioc 0 dP) x_rel q)
    {endTime : Time} (hstep : a + dP = endTime) :
    Route (X.N ω) (marks (X.B ω)) a (y_rel + c) (Ioc a endTime) cs
      (x_rel + c) q := by
  have hm : moved a (Ioc 0 dP) (Ioc (a + 0) (a + dP)) := moved_closed a 0 dP
  have hiff := (Confined.word_iff hn hTr hc Subset.rfl hm).mp hw
  rw [add_zero] at hiff
  rw [hstep] at hiff
  exact hiff

def SlabStripProp {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    (n : Counts) (bm : Marks) (a_base : Time)
    (v ν T R loss : ℝ) (p : ℤ) : Prop :=
  ∃ (cs : List ℤ) (x y q : ℤ),
    Route n bm a_base y (Ioc a_base (a_base + X.physical T)) cs x q ∧
    -loss ≤ X.d * (q : ℝ) - X.drift * T + v * ((x : ℝ) - (y : ℝ)) - T * X.speed v ∧
    ∀ s ∈ Icc 0 T, ∀ (z : ℤ) (later earlier : List ℤ) (a b' : ℤ),
      Route n bm (a_base + X.physical s) y
        (Ioc (a_base + X.physical s) (a_base + X.physical T)) later z b' →
      Route n bm a_base z (Ioc a_base (a_base + X.physical s)) earlier x a →
      cs = later ++ earlier → q = a + b' →
      |(z : ℝ) - (p : ℝ) - ν * (T - s)| ≤ R

lemma slabStripProp_zero_imp_inStrip {Ω : Type*} [MeasurableSpace Ω]
    {X : Diagram Ω} {ω : Ω} {v ν T R loss : ℝ} {p : ℤ}
    (h : SlabStripProp X (X.N ω) (marks (X.B ω)) 0 v ν T R loss p) :
    inStrip X v ν T R loss p false ω := by
  obtain ⟨cs, x, y, q, hr, hrew, hpos⟩ := h
  unfold inStrip
  dsimp only
  refine ⟨cs, x, y, q, ?_, ?_, ?_, ?_⟩
  · simpa only [zero_add] using hr
  · intro hfalse
    simp at hfalse
  · exact hrew
  · intro s hs z later earlier a b' hlater hearlier hcat hq
    have h := hpos s hs z later earlier a b' (by simpa only [zero_add] using hlater)
      (by simpa only [zero_add] using hearlier) hcat hq
    exact h

set_option maxHeartbeats 800000 in
lemma tupleGood_imp_slab {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
    {ω : Ω} {N : ℕ} {cuts : ℕ → Time} {dP : Time} {c dt : ℕ → ℤ} {z_off : ℤ}
    {W : ℝ} {a_base : Time}
    {RewOK : (ℕ → ℤ) → (ℕ → ℤ) → (ℕ → List ℤ) → Prop} {Fs : Fin N → ClockField}
    {v ν T R loss Rad_gap : ℝ}
    (hn : regular (X.N ω)) (hcuts : Monotone cuts)
    (hstep : ∀ k, cuts (k + 1) = cuts k + dP)
    (hc0 : cuts 0 = a_base) (hcN : cuts N = a_base + X.physical T)
    (hN1 : 1 ≤ N)
    (hdt : ∀ j, dt j = c j + z_off)
    (hTr : ∀ k : Fin N, Confined.Tracks (Fs k) (X.N ω) (X.B ω)
      (cuts (k.val : ℕ)) dP (dt (k.val : ℕ)) W)
    (hW : W + Rad_gap ≤ R)
    (hline : ∀ j (_hj : j < N), ∀ s ∈ Icc 0 T,
      cuts j ≤ a_base + X.physical s → a_base + X.physical s ≤ cuts (j + 1) →
      |((c j : ℤ) : ℝ) - ν * (T - s)| ≤ Rad_gap)
    (hrew_fn : ∀ (pos wts : ℕ → ℤ) (lists : ℕ → List ℤ),
      RewOK pos wts lists →
      -loss ≤ X.d * ((blkWts wts N : ℤ) : ℝ) - X.drift * T +
        v * (((pos 0 : ℤ) : ℝ) - ((pos N : ℤ) : ℝ)) - T * X.speed v)
    (hg : TupleGood dP c W N RewOK Fs) :
    SlabStripProp X (X.N ω) (marks (X.B ω)) a_base v ν T R loss z_off := by
  obtain ⟨posL, wtsL, listsL, hrew, hconf, hwords⟩ := hg
  let pos : ℕ → ℤ := lstZ posL
  let wts : ℕ → ℤ := lstZ wtsL
  let lists : ℕ → List ℤ := lstLL listsL
  have hconf' : ∀ k : Fin N, Diagram.confined W (lists (k.val : ℕ))
      (pos ((k.val : ℕ) + 1) - c (k.val : ℕ)) := fun k => hconf k
  have hwords' : ∀ k : Fin N, Confined.word (Fs k) dP (lists (k.val : ℕ))
      (pos ((k.val : ℕ) + 1) - c (k.val : ℕ)) (Ioc 0 dP)
      (pos (k.val : ℕ) - c (k.val : ℕ)) (wts (k.val : ℕ)) := fun k => hwords k
  have hrew' : RewOK pos wts lists := hrew
  let pos_blk : ℕ → ℤ := fun k => pos k + z_off
  have hblk : ∀ j : ℕ, j < N → Route (X.N ω) (marks (X.B ω)) (cuts j)
      (pos_blk (j + 1)) (Ioc (cuts j) (cuts (j + 1))) (lists j) (pos_blk j) (wts j) := by
    intro j hj
    have hr := block_route_of_word hn (hTr ⟨j, hj⟩) (hconf' ⟨j, hj⟩)
      (hwords' ⟨j, hj⟩) (hstep j).symm
    have ey : pos (j + 1) - c j + dt j = pos_blk (j + 1) := by
      have h := hdt j
      simp only [pos_blk]
      omega
    have ex : pos j - c j + dt j = pos_blk j := by
      have h := hdt j
      simp only [pos_blk]
      omega
    rw [ey, ex] at hr
    exact hr
  have hr_full := join_blocks_route hcuts pos_blk wts lists N hblk
  have hr_full' : Route (X.N ω) (marks (X.B ω)) a_base (pos_blk N)
      (Ioc a_base (a_base + X.physical T)) (blkList lists N) (pos_blk 0)
      (blkWts wts N) := by
    rw [hc0, hcN] at hr_full
    exact hr_full
  unfold SlabStripProp
  refine ⟨blkList lists N, pos_blk 0, pos_blk N, blkWts wts N, hr_full', ?_, ?_⟩
  · have hrw := hrew_fn pos wts lists hrew'
    have e0 : (pos_blk 0 : ℝ) = (pos 0 : ℝ) + (z_off : ℝ) := by simp [pos_blk]
    have eN : (pos_blk N : ℝ) = (pos N : ℝ) + (z_off : ℝ) := by simp [pos_blk]
    have hre : v * ((pos_blk 0 : ℝ) - (pos_blk N : ℝ)) =
        v * ((pos 0 : ℝ) - (pos N : ℝ)) := by rw [e0, eN]; ring
    rw [hre]
    exact hrw
  · intro s hs z later earlier a b' hlater hearlier hcat hq
    have hr0 : cuts 0 ≤ a_base + X.physical s := by rw [hc0]; exact le_self_add
    have hrN : a_base + X.physical s ≤ cuts N := by
      rw [hcN]
      exact add_le_add (le_refl a_base) (physical_mono_r X hs.2)
    obtain ⟨j, hjmem⟩ := exists_block_of_mem hN1 ⟨hr0, hrN⟩
    obtain ⟨z_b, l_b, e_b, a_b, d_b, hlb, heb, hcatb, hwb⟩ :=
      cut_route hjmem.1 hjmem.2 (hblk j.val j.isLt)
    obtain ⟨L, E, wE, wL, hL, hE, hLE, hWL⟩ :=
      block_cut_decomp hcuts pos_blk wts lists j.val N j.isLt hblk a_b d_b hlb heb
        hcatb hwb hjmem.1 hjmem.2
    have hL' : Route (X.N ω) (marks (X.B ω)) (a_base + X.physical s) (pos_blk N)
        (Ioc (a_base + X.physical s) (a_base + X.physical T)) L z_b wL := by
      rw [hcN] at hL
      exact hL
    have hE' : Route (X.N ω) (marks (X.B ω)) a_base z_b
        (Ioc a_base (a_base + X.physical s)) E (pos_blk 0) wE := by
      rw [hc0] at hE
      exact hE
    have hcat' : L ++ E = later ++ earlier := hLE.symm.trans hcat
    have hz_eq : z_b = z := (route_prefix_unique hL' hlater hcat').1
    have hzr : z_b = tracedSites l_b (pos_blk (j.val + 1)) l_b.length :=
      route_input_traced hlb
    have h2 := tracedSites_of_append l_b e_b (pos_blk (j.val + 1))
    rw [← hcatb] at h2
    have hzb_tr : z_b = tracedSites (lists j.val) (pos_blk (j.val + 1)) l_b.length :=
      hzr.trans h2
    have hc_bd : |(tracedSites (lists j.val) (pos (j.val + 1) - c j.val)
        l_b.length : ℝ)| ≤ W := (hconf' j) l_b.length
    have ht_eq := tracedSites_add_const (lists j.val)
      (pos (j.val + 1) - c j.val) (dt j.val) l_b.length
    have hpos_rel : pos_blk (j.val + 1) = (pos (j.val + 1) - c j.val) + dt j.val := by
      have h := hdt j.val
      simp only [pos_blk]
      omega
    rw [← hpos_rel] at ht_eq
    have hcast : (z_b : ℝ) = ((dt j.val : ℤ) : ℝ) +
        ((tracedSites (lists j.val) (pos (j.val + 1) - c j.val)
          l_b.length : ℤ) : ℝ) := by
      have hz_int : z_b = dt j.val +
          tracedSites (lists j.val) (pos (j.val + 1) - c j.val) l_b.length := by
        rw [hzb_tr, ht_eq]
        ring
      exact_mod_cast hz_int
    have hln := hline j.val j.isLt s hs hjmem.1 hjmem.2
    have hdt_cast : ((dt j.val : ℤ) : ℝ) = ((c j.val : ℤ) : ℝ) + (z_off : ℝ) := by
      exact_mod_cast hdt j.val
    rw [abs_le] at hc_bd hln ⊢
    rw [← hz_eq]
    have hc_b : -W ≤ (z_b : ℝ) - ((dt j.val : ℤ) : ℝ) ∧
        (z_b : ℝ) - ((dt j.val : ℤ) : ℝ) ≤ W := by
      constructor <;> linarith only [hc_bd.1, hc_bd.2, hcast]
    constructor <;> linarith only [hc_b.1, hc_b.2, hln.1, hln.2, hdt_cast, hW]

end A3
end Rays
end TetrominoDeposition.Speed
