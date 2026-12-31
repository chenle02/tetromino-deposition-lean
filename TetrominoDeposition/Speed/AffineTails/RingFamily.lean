/-
Le Chen. Unit (iii) AffineTails: for one path witness on `(a, s]`, constructs a
finite set of box labels `labelSet` and a single finite anchor superset
`anchorSuperset` covering `wideAnchors` for all `t ≤ s` and labels in `labelSet`.
Separation of ring times on that one finite set gives `ShortRingOK` for all
those boxes simultaneously for every mesh below one positive threshold `δsep`
(independent of the mesh index). Positions of all path splits lie in `posSet`.
-/

module

public import TetrominoDeposition.Speed.AffineTails.PathCounts
public import TetrominoDeposition.Speed.AffineTails.GridSep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

lemma abs_le_of_close_mul {L : ℕ} (hL : 1 ≤ L) {i u : ℤ}
    (h : |i * (L : ℤ) - u| ≤ (L : ℤ)) : |i| ≤ |u| + 2 := by
  have hLpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
  have hL1 : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hu1 := le_abs_self u
  have hu2 := neg_abs_le u
  have huL0 : (0 : ℤ) ≤ |u| * (L : ℤ) := mul_nonneg (abs_nonneg u) hLpos.le
  have huL : |u| ≤ |u| * (L : ℤ) := by
    have hmul := mul_nonneg (abs_nonneg u) (sub_nonneg.mpr hL1)
    nlinarith
  rw [abs_le]
  constructor
  · by_contra hc
    have hi3 : i ≤ -(|u| + 3) := by omega
    have hm := mul_le_mul_of_nonneg_right hi3 hLpos.le
    nlinarith
  · by_contra hc
    have hi3 : |u| + 3 ≤ i := by omega
    have hm := mul_le_mul_of_nonneg_right hi3 hLpos.le
    nlinarith

def shSet (ν : ℝ) (s : Time) : Finset ℤ :=
  Finset.Icc (-(Int.ceil (|ν| * (s : ℝ))) - 2) (Int.ceil (|ν| * (s : ℝ)) + 2)

lemma shAtFloor_abs_le_B (ν : ℝ) {t s : Time} (hts : t ≤ s) :
    |shAtFloor ν t| ≤ Int.ceil (|ν| * (s : ℝ)) + 2 := by
  have h := Finset.mem_Icc.mp (shAtFloor_mem_Icc ν hts)
  rw [abs_le]
  omega

lemma mem_shSet_abs_le {ν : ℝ} {s : Time} {sh : ℤ} (h : sh ∈ shSet ν s) :
    |sh| ≤ Int.ceil (|ν| * (s : ℝ)) + 2 := by
  have h' := Finset.mem_Icc.mp h
  rw [abs_le]
  omega

def posSet (n : Counts) (a s : Time) (x : ℤ) (has : a ≤ s) : Finset ℤ :=
  Finset.Icc (x - 4 * (scoreDepth n x (⟨(a, s), has⟩ : Window) .input : ℤ))
    (x + 4 * (scoreDepth n x (⟨(a, s), has⟩ : Window) .input : ℤ))

lemma mem_posSet_of_passage {n : Counts} {b : Marks} {x z q : ℤ} {a t s : Time}
    (hn : good n) (he : exactDepth n) (hat : a ≤ t) (hts : t ≤ s)
    (hp : passage n b a t x z = (↑q : WithBot ℤ)) :
    z ∈ posSet n a s x (le_trans hat hts) := by
  have hd := passage_input_disp_le (b := b) hn he hat hts hp
  rw [abs_le] at hd
  rw [posSet, Finset.mem_Icc]
  omega

def labelSet (L : ℕ) (ν : ℝ) (s : Time) (Yp : Finset ℤ) : Finset ℤ :=
  (Yp ×ˢ shSet ν s).biUnion (fun p =>
    (Finset.Icc (-(|p.1 + p.2| + 2)) (|p.1 + p.2| + 2)).filter
      (fun i => |i * (L : ℤ) - (p.1 + p.2)| ≤ (L : ℤ)))

lemma mem_labelSet_spec {L : ℕ} {ν : ℝ} {s : Time} {Yp : Finset ℤ} {i : ℤ}
    (hi : i ∈ labelSet L ν s Yp) :
    ∃ p ∈ Yp ×ˢ shSet ν s, |i * (L : ℤ) - (p.1 + p.2)| ≤ (L : ℤ) := by
  rw [labelSet, Finset.mem_biUnion] at hi
  obtain ⟨p, hpP, hiP⟩ := hi
  rw [Finset.mem_filter] at hiP
  exact ⟨p, hpP, hiP.2⟩

lemma boxIdxAt_mem_labelSet {L : ℕ} (hL : 1 ≤ L) {ν : ℝ} {s t : Time} (hts : t ≤ s)
    {Yp : Finset ℤ} {y : ℤ} (hyP : y ∈ Yp) :
    boxIdxAt L (shAtFloor ν t) y ∈ labelSet L ν s Yp := by
  rw [labelSet, Finset.mem_biUnion]
  refine ⟨(y, shAtFloor ν t), Finset.mem_product.mpr ⟨hyP, shAtFloor_mem_Icc ν hts⟩, ?_⟩
  rw [Finset.mem_filter]
  have hc := boxAt_label_diff_le L (shAtFloor ν t) (boxIdxAt L (shAtFloor ν t) y) y
    (mem_boxAt_boxIdxAt hL _ y)
  refine ⟨?_, hc⟩
  rw [Finset.mem_Icc]
  exact abs_le.mp (abs_le_of_close_mul hL hc)

def yboxSet (L : ℕ) (Bsh : ℤ) (Yp : Finset ℤ) : Finset ℤ :=
  Yp.biUnion (fun yp =>
    Finset.Icc (yp - (2 * (L : ℤ) + 2 * Bsh)) (yp + (2 * (L : ℤ) + 2 * Bsh)))

def anchorSuperset (n : Counts) (s : Time) (Ybox : Finset ℤ) : Finset ℤ :=
  Ybox.biUnion (fun yp =>
    Finset.Icc (yp - (8 * (scoreDepth n yp (initialWindow s) .output : ℤ) + 32))
      (yp + (8 * (scoreDepth n yp (initialWindow s) .output : ℤ) + 32)))

lemma mem_yboxSet_of_box {L : ℕ} (_hL : 1 ≤ L) {ν : ℝ} {s t : Time} (hts : t ≤ s)
    {Yp : Finset ℤ} {i y : ℤ} (hi : i ∈ labelSet L ν s Yp)
    (hy : y ∈ boxAt L (shAtFloor ν t) i) :
    y ∈ yboxSet L (Int.ceil (|ν| * (s : ℝ)) + 2) Yp := by
  obtain ⟨p, hpP, hclose_i⟩ := mem_labelSet_spec hi
  obtain ⟨hp1P, hp2sh⟩ := Finset.mem_product.mp hpP
  have hclose_y := boxAt_label_diff_le L (shAtFloor ν t) i y hy
  have hsh1 := shAtFloor_abs_le_B ν hts
  have hsh2 := mem_shSet_abs_le hp2sh
  obtain ⟨ha1, ha2⟩ := abs_le.mp hclose_i
  obtain ⟨hb1, hb2⟩ := abs_le.mp hclose_y
  have hdiff_sh : |shAtFloor ν t - p.2| ≤ 2 * (Int.ceil (|ν| * (s : ℝ)) + 2) := by
    obtain ⟨s1a, s1b⟩ := abs_le.mp hsh1
    obtain ⟨s2a, s2b⟩ := abs_le.mp hsh2
    rw [abs_le]
    omega
  obtain ⟨d1, d2⟩ := abs_le.mp hdiff_sh
  rw [yboxSet, Finset.mem_biUnion]
  refine ⟨p.1, hp1P, ?_⟩
  rw [Finset.mem_Icc]
  omega

lemma wideAnchors_subset_anchorSuperset {n : Counts} (he : exactDepth n)
    {L : ℕ} (hL : 1 ≤ L) {ν : ℝ} {s t : Time} (hts : t ≤ s) {Yp : Finset ℤ} {i : ℤ}
    (hi : i ∈ labelSet L ν s Yp) :
    wideAnchors n t (boxAt L (shAtFloor ν t) i) ⊆
      anchorSuperset n s (yboxSet L (Int.ceil (|ν| * (s : ℝ)) + 2) Yp) := by
  intro a₀ ha
  rw [wideAnchors, Finset.mem_biUnion] at ha
  obtain ⟨y, hyJ, hay⟩ := ha
  rw [Finset.mem_Icc] at hay
  have hybox : y ∈ yboxSet L (Int.ceil (|ν| * (s : ℝ)) + 2) Yp :=
    mem_yboxSet_of_box hL hts hi hyJ
  have hsd := scoreDepth_le_of_time_le he (y := y) hts
  have hsdZ : (scoreDepth n y (initialWindow t) .output : ℤ) ≤
      scoreDepth n y (initialWindow s) .output := by exact_mod_cast hsd
  rw [anchorSuperset, Finset.mem_biUnion]
  refine ⟨y, hybox, ?_⟩
  rw [Finset.mem_Icc]
  constructor <;> linarith [hay.1, hay.2, hsdZ]

lemma exists_label_fin_and_ring_sep {S : Type v} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {N : S → Counts} {B : S → Bits}
    {ν : ℝ} {L : ℕ} (hL : 1 ≤ L) {s a : Time} (has : a ≤ s)
    (ω : S) {x y q : ℤ} (hp : passage (N ω) (marks (B ω)) a s x y = (↑q : WithBot ℤ))
    (hgood : good (N ω)) (he : exactDepth (N ω)) (hfrac : ℝ) :
    ∃ (I_fin : Finset ℤ) (Yp_fin : Finset ℤ) (δsep : ℝ),
      0 < δsep ∧
      (∀ (t' : Time), t' ≤ s → a ≤ t' → ∀ (z qz : ℤ),
        passage (N ω) (marks (B ω)) a t' x z = (↑qz : WithBot ℤ) → z ∈ Yp_fin) ∧
      (∀ t', t' ≤ s → ∀ y', y' ∈ Yp_fin → ∃ i, i ∈ I_fin ∧ y' ∈ boxAt L (shAtFloor ν t') i) ∧
      (∀ δn : ℝ, δn < δsep → ∀ t' i, t' ≤ s → i ∈ I_fin →
        ShortRingOK N hfrac (boxAt L (shAtFloor ν t') i) t' s δn ω) := by
  classical
  have hyYp : y ∈ posSet (N ω) a s x has :=
    mem_posSet_of_passage hgood he has (le_refl s) hp
  set Yp : Finset ℤ := posSet (N ω) a s x has with hYp_def
  set Bsh : ℤ := Int.ceil (|ν| * (s : ℝ)) + 2 with hBsh_def
  set Ybox : Finset ℤ := yboxSet L Bsh Yp with hYbox_def
  set A_big : Finset ℤ := anchorSuperset (N ω) s Ybox with hA_big_def
  set F : Finset ℝ := (ringTimesOn_finite hgood.1 s A_big).toFinset with hF_def
  obtain ⟨δsep, hδpos, hsep⟩ := exists_finset_pos_separation F
  refine ⟨labelSet L ν s Yp, Yp, δsep, hδpos, ?_, ?_, ?_⟩
  · intro t' hts' hat' z qz hp'
    rw [hYp_def]
    exact mem_posSet_of_passage hgood he hat' hts' hp'
  · intro t' hts' y' hy'Yp
    rw [hYp_def] at hy'Yp
    exact ⟨boxIdxAt L (shAtFloor ν t') y',
      boxIdxAt_mem_labelSet hL hts' hy'Yp, mem_boxAt_boxIdxAt hL _ y'⟩
  · intro δn hδn t' i hts' hiI x1 x2 hx10 hx12 hlen
    have hA_small : ringTimesOn (N ω) s (wideAnchors (N ω) t' (boxAt L (shAtFloor ν t') i)) ⊆
        ringTimesOn (N ω) s A_big := by
      apply ringTimesOn_mono (le_refl s)
      rw [hA_big_def, hYbox_def, hBsh_def]
      exact wideAnchors_subset_anchorSuperset he hL hts' hiI
    have hsub : ∀ r ∈ ringTimesOn (N ω) s (wideAnchors (N ω) t' (boxAt L (shAtFloor ν t') i)),
        r ∈ F := by
      intro r hr
      have hrA := hA_small hr
      rw [hF_def]
      exact (Set.Finite.mem_toFinset (ringTimesOn_finite hgood.1 s A_big)).mpr hrA
    exact ring_honly_of_subset_sep hsub hsep (by linarith)

end AffineTails
end TetrominoDeposition.Speed
