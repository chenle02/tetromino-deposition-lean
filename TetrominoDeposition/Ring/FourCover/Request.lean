/-
Le Chen. Launch requests read from local counts, monotone in the counts. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FourCover.Target
public import TetrominoDeposition.Ring.ConditionalLow.Closure

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring.FourCover

open Graphical Confined Box Lift Shortfall

/-- The request of ConditionalLow, read through the counts of a local
observation. A request only asks for some launch in each bin. -/
def reqD (D : Data) (s : Time) : List ℤ → Time → ℤ → ℤ → Prop
  | [], _, _, q => q = 0
  | c :: cs, t, x, q =>
      ∃ (e : Bool) (r : ℚ),
        c ∈ readers (Cell.cell e) ∧ s ≤ stamp r ∧ stamp r < t ∧
        0 < D ((x,e), stamp r, t) ∧
        reqD D s cs (stamp r) (x+c) (q - weight (Cell.cell e) 0 c)

lemma reqD_meas (s : Time) (cs : List ℤ) (t : Time) (x q : ℤ) :
    MeasurableSet {D : Data | reqD D s cs t x q} := by
  induction cs generalizing t x q with
  | nil => simp only [reqD]; exact test_const _
  | cons c cs ih =>
    simp only [reqD]
    refine test_exists fun e => test_exists fun r => ?_
    simp only [ofPred_and]
    refine (test_const _).inter
      ((test_const _).inter ((test_const _).inter (MeasurableSet.inter ?_ (ih _ _ _))))
    exact measurableSet_lt measurable_const (measurable_pi_apply _)

lemma reqD_mono {D D' : Data} (hD : D ≤ D') {s t : Time} {cs : List ℤ} {x q : ℤ}
    (h : reqD D s cs t x q) : reqD D' s cs t x q := by
  induction cs generalizing t x q with
  | nil => simpa only [reqD] using h
  | cons c cs ih =>
    obtain ⟨e,r,hc,hs,ht,hp,tail⟩ := h
    exact ⟨e,r,hc,hs,ht,hp.trans_le (hD _),ih tail⟩

lemma localData_pos {J : Set ℤ} {s₀ t₀ u w : Time} {x : ℤ} (e : Bool) (n : Counts)
    (m : Cell.Bits) (hx : x ∈ J) (hs : s₀ ≤ u) (hu : u < w) (hw : w ≤ t₀) :
    0 < localData J s₀ t₀ id n m ((x,e),u,w) ↔
      Cell.fieldOf n m (x,e) u < Cell.fieldOf n m (x,e) w := by
  classical
  have hc : u ≤ w ∧ Ioc u w ⊆ (if x ∈ J then Ioc s₀ t₀ else ∅) :=
    ⟨hu.le,by rw [ite_eq_left hx]; exact Ioc_subset_Ioc hs hw⟩
  dsimp only [localData,Cell.region]
  rw [ite_eq_left hc]
  exact Nat.sub_pos_iff_lt

lemma seen_head (x : ℤ) (zs : List ℤ) : x ∈ seen x zs := by simp [seen]

lemma seen_tail (x c : ℤ) (cs : List ℤ) :
    seen (x+c) (visits (x+c) cs) ⊆ seen x (visits x (c :: cs)) := by
  rw [visits,seen_cons]
  exact subset_insert _ _

lemma reqD_local {J : Set ℤ} {s₀ t₀ s t : Time} {n : Counts} {m : Cell.Bits}
    {cs : List ℤ} {x q : ℤ} (hJ : seen x (visits x cs) ⊆ J) (hs : s₀ ≤ s) (ht : t ≤ t₀) :
    reqD (localData J s₀ t₀ id n m) s cs t x q ↔ request (Cell.fieldOf n m) s cs t x q := by
  induction cs generalizing t x q with
  | nil => simp only [reqD,request]
  | cons c cs ih =>
    simp only [reqD,request]
    apply exists_congr
    intro e
    apply exists_congr
    intro r
    constructor
    · rintro ⟨hc,hsr,hrt,hp,tail⟩
      refine ⟨hc,hsr,hrt,(localData_pos e n m (hJ (seen_head _ _)) (hs.trans hsr) hrt ht).mp hp,
        (ih ((seen_tail x c cs).trans hJ) (hrt.le.trans ht)).mp tail⟩
    · rintro ⟨hc,hsr,hrt,hp,tail⟩
      refine ⟨hc,hsr,hrt,(localData_pos e n m (hJ (seen_head _ _)) (hs.trans hsr) hrt ht).mpr hp,
        (ih ((seen_tail x c cs).trans hJ) (hrt.le.trans ht)).mpr tail⟩

/-- A one-cell route ends at the start plus the sum of its offsets. -/
lemma route_end {n : Counts} {m : Cell.Bits} {s : Time} {x y q : ℤ} {w : Set Time}
    {cs : List ℤ} (h : Route n (Cell.marks m) s x w cs y q) : y = x + cs.sum := by
  induction h with
  | stop => simp
  | @step x w u a g c rest y z hu hf hit _ read tail ih =>
    rcases hf with ⟨hr,rfl⟩
    rw [Cell.marks,(Cell.cell_data _).1,Finset.mem_singleton,sub_eq_zero] at hit
    subst hit
    rw [ih,List.sum_cons,add_assoc]

/-- Realize a request by a route with the requested offsets. -/
lemma realize_end {n : Counts} {m : Cell.Bits} (hn : regular n) {s t : Time} (hst : s ≤ t)
    {cs : List ℤ} {x q : ℤ} (h : request (Cell.fieldOf n m) s cs t x q) :
    ∃ r, q ≤ r ∧ traceLine n m s (Ioc s t) x (x + cs.sum) r (seen x (visits x cs)) := by
  induction cs generalizing x q t with
  | nil =>
    rw [request] at h
    subst q
    obtain ⟨p,hp,hstay⟩ := stays hn m x (Subset.refl (Ioc s t))
    have hx : seen x [] = {x} := by simp [seen]
    exact ⟨p,hp,by simpa only [List.sum_nil,add_zero,visits,hx] using hstay⟩
  | cons c cs ih =>
    rw [request] at h
    obtain ⟨e,b,hc,hs,_,hi,hrest⟩ := h
    obtain ⟨u,hu,hfire⟩ := stream_launch hn hi
    have hsu := hs.trans_lt hu.1
    obtain ⟨l,hl,early⟩ := ih hs hrest
    obtain ⟨p,hp,mid⟩ := fill_before hn hs hu.1 early
    have last : Last n (Cell.marks m) x (Ioc s u) u x (Cell.cell e) :=
      ⟨⟨hsu,le_rfl⟩,hfire,by simp [(Cell.cell_data _).1],fun _ hz _ => hz.2⟩
    let r := p + weight (Cell.cell e) 0 c
    have hpath : traceLine n m s (Ioc s u) x (x + c + cs.sum) r
        (seen x (visits x (c::cs))) := by
      refine (route_hit hn last).mpr ⟨c,hc,seen (x+c) (visits (x+c) cs),?_,?_⟩
      · simpa only [r,add_sub_cancel_right] using mid
      · rw [visits,seen_cons]
    obtain ⟨z,hz,path⟩ := extend_segment hn le_rfl hsu.le hu.2 Ioo_subset_Ioc_self
      Ioc_subset_Icc_self (fun he => (he.1.ne rfl).elim)
      ((segment_ordinary _ _ _ _ _ _ _ _).mpr hpath)
    refine ⟨z,((sub_le_iff_le_add.mp (hl.trans hp))).trans hz,?_⟩
    rwa [List.sum_cons,← add_assoc]

end TetrominoDeposition.Ring.FourCover
