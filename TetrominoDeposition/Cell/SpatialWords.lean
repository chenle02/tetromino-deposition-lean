/-
Le Chen. Local tests as conditions on the finite words of launches in a box, and the depth of
a search read from such a word. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LocalCoverTarget
public import TetrominoDeposition.Cell.IncrementPricesDelete
public import TetrominoDeposition.Cell.Field
public import TetrominoDeposition.Cell.MovedRoute

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open SpatialTest
open scoped Classical

variable {n : Counts} {b : Bits} {s t T : Time} {Λ : Finset ℤ} {A : Tag → Set Time}
  {x y : ClockField} {J : List SKey} {L : List Key} {i : ℤ} {k : ℕ}

/-! ### The word of a box -/

/-- The launches at Λ in (s,t], read from the region, with time started at s. -/
def locField (s t : Time) (Λ : Finset ℤ) (z : Observation → ℕ) : ClockField :=
  fun p τ => if p.1 ∈ Λ then z (p,s,s + min τ (t-s)) else 0

lemma locField_meas (s t : Time) (Λ : Finset ℤ) : Measurable (locField s t Λ) := by
  refine Measurable.of_eval fun p => Measurable.of_eval fun τ => ?_
  by_cases h : p.1 ∈ Λ
  · simp only [locField, h, ite_true]; exact measurable_pi_apply _
  · simp only [locField, h, ite_false]; exact measurable_const

def boxLetters (s t : Time) (Λ : Finset ℤ) (z : Observation → ℕ) : List Letter :=
  if h : ∃ J, listed (locField s t Λ z) Λ (t-s) J then sletters h.choose else []

lemma boxLetters_eq {z : Observation → ℕ} (h : listed (locField s t Λ z) Λ (t-s) J) :
    boxLetters s t Λ z = sletters J := by
  have hx : ∃ J, listed (locField s t Λ z) Λ (t-s) J := ⟨J,h⟩
  rw [boxLetters, dite_eq_left hx, hx.choose_spec.unique h]

lemma boxLetters_set (s t : Time) (Λ : Finset ℤ) (W : List Letter) :
    MeasurableSet {z | boxLetters s t Λ z = W} := by
  have m : ∀ J, MeasurableSet {z | listed (locField s t Λ z) Λ (t-s) J} := fun J =>
    locField_meas s t Λ (listed_set Λ (t-s) J)
  have e : {z | boxLetters s t Λ z = W} =
      (⋃ J : {J : List SKey // sletters J = W}, {z | listed (locField s t Λ z) Λ (t-s) J.1}) ∪
        ((⋃ J, {z | listed (locField s t Λ z) Λ (t-s) J})ᶜ ∩ {_z | ([] : List Letter) = W}) := by
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff,
      Subtype.exists, exists_prop]
    by_cases h : ∃ J, listed (locField s t Λ z) Λ (t-s) J
    · obtain ⟨J,hJ⟩ := h
      rw [boxLetters_eq hJ]
      constructor
      · exact fun e => Or.inl ⟨J,e,hJ⟩
      · rintro (⟨J',e,hJ'⟩|h)
        · rwa [hJ.unique hJ']
        · exact absurd ⟨J,hJ⟩ h.1
    · have e : boxLetters s t Λ z = [] := dite_eq_right h
      rw [e]
      constructor
      · exact fun e => Or.inr ⟨h,e⟩
      · rintro (⟨J',_,hJ'⟩|h')
        · exact absurd ⟨J',hJ'⟩ h
        · exact h'.2
  rw [e]
  exact (MeasurableSet.iUnion fun J : {J : List SKey // sletters J = W} => m J.1).union
    ((MeasurableSet.iUnion m).compl.inter (MeasurableSet.const _))

/-- Every condition on two box words is a local test. -/
theorem words_local (A : Tag → Set Time) (s₁ t₁ : Time) (Λ₁ : Finset ℤ) (s₂ t₂ : Time)
    (Λ₂ : Finset ℤ) (Bad : List Letter → List Letter → Prop) :
    IsLocal A {x | Bad (boxLetters s₁ t₁ Λ₁ (region A x)) (boxLetters s₂ t₂ Λ₂ (region A x))} := by
  refine ⟨{z | Bad (boxLetters s₁ t₁ Λ₁ z) (boxLetters s₂ t₂ Λ₂ z)},?_,rfl⟩
  have e : {z | Bad (boxLetters s₁ t₁ Λ₁ z) (boxLetters s₂ t₂ Λ₂ z)} =
      ⋃ W : {W : List Letter × List Letter // Bad W.1 W.2},
        {z | boxLetters s₁ t₁ Λ₁ z = W.1.1} ∩ {z | boxLetters s₂ t₂ Λ₂ z = W.1.2} := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨⟨(_,_),h⟩,rfl,rfl⟩,fun ⟨⟨_,h⟩,h₁,h₂⟩ => by rw [h₁, h₂]; exact h⟩
  rw [e]
  exact MeasurableSet.iUnion fun W => (boxLetters_set _ _ _ _).inter (boxLetters_set _ _ _ _)

/-! ### Reading the word of an actual field -/

/-- Marks renumbered after the cut s. -/
def bitsFrom (s : Time) (n : Counts) (b : Bits) : Bits := fun k => b (k.1,n k.1 s + k.2)

lemma tally_add (e : Bool) (β : ℕ → Bool) (a m : ℕ) :
    tally e β (a+m) = tally e β a + tally e (fun k => β (a+k)) m := by
  induction m with
  | zero => simp [tally_count]
  | succ m ih => rw [← add_assoc, tally_step, ih, tally_step, add_assoc]

lemma field_elapsed (hn : regular n) (b : Bits) (s : Time) (p : Tag) (τ : Time) :
    fieldOf (elapsed s n) (bitsFrom s n b) p τ = fieldOf n b p (s+τ) - fieldOf n b p s := by
  have h : n p.1 (s+τ) = n p.1 s + elapsed s n p.1 τ := (elapsed_value hn τ s p.1).symm
  change tally p.2 (fun k => b (p.1,n p.1 s + k)) (elapsed s n p.1 τ) =
    tally p.2 (fun k => b (p.1,k)) (n p.1 (s+τ)) - tally p.2 (fun k => b (p.1,k)) (n p.1 s)
  rw [h, tally_add, Nat.add_sub_cancel_left]

lemma listed_congr (h : ∀ p : Tag, p.1 ∈ Λ → ∀ τ ≤ T, x p τ = y p τ) (hJ : listed x Λ T J) :
    listed y Λ T J := by
  have e : ∀ w : SKey, w.1.1 ∈ Λ → tstamp x T w = tstamp y T w := by
    intro w hw
    unfold tstamp point arrival
    refine iInf_congr fun m => ?_
    have g : x (w.1.1,w.1.2) (min (CountingPath.d m) T) = y (w.1.1,w.1.2) (min (CountingPath.d m) T) :=
      h w.1 hw _ (min_le_right _ _)
    simp only [g]
  refine ⟨fun w => ?_,hJ.2.imp_of_mem fun hz hw g => ?_⟩
  · rw [hJ.1]
    exact and_congr_right fun hw => by rw [h w.1 hw T le_rfl]
  · rwa [← e _ ((hJ.1 _).1 hz).1, ← e _ ((hJ.1 _).1 hw).1]

/-- The schedule after the cut, with ranks started again. -/
lemma schedule_elapsed (hn : regular n) (hst : s ≤ t) (b : Bits) (hL : schedule n Λ s t L) :
    ∃ L', schedule (elapsed s n) Λ 0 (t-s) L' ∧ letters (bitsFrom s n b) L' = letters b L := by
  have hs : s + (t-s) = t := add_tsub_cancel_of_le hst
  let f : Key → Key := fun z => (z.1,z.2 - n z.1 s)
  have low : ∀ z ∈ L, n z.1 s ≤ z.2 := fun z hz => ((hL.1 z).1 hz).2.1
  have time : ∀ z ∈ L, s + stamp (elapsed s n) (t-s) (f z) = stamp n t z := by
    intro z hz
    obtain ⟨hv,hr,_⟩ := hL.valid hn hz
    have hi : leftLim (n z.1) (stamp n t z) = z.2 := (arrival_spec hn ((hL.1 z).1 hz).2.2).2
    have hpos : 0 < stamp n t z - s := tsub_pos_of_lt hv.1
    have ev : s + (stamp n t z - s) = stamp n t z := add_tsub_cancel_of_le hv.1.le
    have hr' : ring (elapsed s n) z.1 (stamp n t z - s) :=
      (elapsed_ring hn hpos).2 (by rw [ev]; exact hr)
    have h := (arrival_of_ring (elapsed_regular hn s) hr' (tsub_le_tsub_right hv.2 s)).2
    have hl := elapsed_left hn hpos s z.1
    rw [ev, hi] at hl
    have hk : leftLim (elapsed s n z.1) (stamp n t z - s) = z.2 - n z.1 s := by omega
    rw [hk] at h
    change s + arrival (elapsed s n) z.1 (t-s) (z.2 - n z.1 s) = _
    rw [h, ev]
  refine ⟨L.map f,⟨fun w => ?_,?_⟩,?_⟩
  · rw [List.mem_map]
    have hv := elapsed_value hn (t-s) s w.1
    rw [hs] at hv
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨h₁,h₂,h₃⟩ := (hL.1 z).1 hz
      refine ⟨h₁,?_,?_⟩
      · change elapsed s n z.1 0 ≤ _; rw [(elapsed_regular hn s z.1).1]; exact Nat.zero_le _
      · change z.2 - n z.1 s < elapsed s n z.1 (t-s)
        change n z.1 s + elapsed s n z.1 (t-s) = n z.1 t at hv
        omega
    · rintro ⟨h₁,_,h₃⟩
      refine ⟨(w.1,n w.1 s + w.2),(hL.1 _).2 ⟨h₁,Nat.le_add_right _ _,?_⟩,?_⟩
      · change n w.1 s + w.2 < n w.1 t; omega
      · exact Prod.ext rfl (Nat.add_sub_cancel_left _ _)
  · rw [List.pairwise_map]
    refine hL.2.imp_of_mem fun hz hw h => ?_
    rw [← time _ hz, ← time _ hw] at h
    exact lt_of_add_lt_add_left h
  · simp only [letters, List.map_map]
    refine List.map_congr_left fun z hz => ?_
    simp only [comp_apply, bitsFrom, f]
    rw [Nat.add_sub_cancel' (low z hz)]

/-- The word of a box in the region is the marked schedule of the box. -/
theorem word_read (hn : regular n) (b : Bits) (hst : s ≤ t)
    (hA : ∀ p : Tag, p.1 ∈ Λ → Ioc s t ⊆ A p) (hL : schedule n Λ s t L) :
    boxLetters s t Λ (region A (fieldOf n b)) = letters b L := by
  obtain ⟨L',hL',e⟩ := schedule_elapsed hn hst b hL
  have h := listed_of_schedule (elapsed_regular hn s) (bitsFrom s n b) hL'
  have hs : s + (t-s) = t := add_tsub_cancel_of_le hst
  have h' : listed (locField s t Λ (region A (fieldOf n b))) Λ (t-s)
      (L'.map (streamKey (elapsed s n) (bitsFrom s n b) (t-s))) := by
    refine listed_congr (fun p hp τ hτ => ?_) h
    have hle : s + τ ≤ t := by rw [← hs]; gcongr
    have hr : s ≤ s + τ ∧ Ioc s (s+τ) ⊆ A p :=
      ⟨le_self_add,(Ioc_subset_Ioc_right hle).trans (hA p hp)⟩
    simp only [locField, hp, ite_true, min_eq_left hτ, region, hr, and_self]
    exact field_elapsed hn b s p τ
  rw [boxLetters_eq h', sletters_key, e]

/-! ### Depth -/

/-- A chain of k launches in a word, latest first, started at x. -/
def deep : ℕ → ℤ → List Letter → Prop
  | 0, _, _ => True
  | k+1, x, W => ∃ U z V, W = U ++ z::V ∧ ∃ j ∈ Finset.Icc (0:ℤ) 3, z.1 = x-j ∧
      ∃ c ∈ Finset.Icc (-1:ℤ) 4, deep k (x-j+c) V

/-- L lists the launches at Λ with times in w. -/
def lists (n : Counts) (t : Time) (Λ : Finset ℤ) (w : Set Time) (L : List Key) : Prop :=
  (∀ z, z ∈ L ↔ z.1 ∈ Λ ∧ z.2 < n z.1 t ∧ stamp n t z ∈ w) ∧
    L.Pairwise fun z w => stamp n t w < stamp n t z

lemma lists_schedule (hn : regular n) (hL : schedule n Λ s t L) : lists n t Λ (Ioc s t) L := by
  refine ⟨fun z => ?_,hL.2⟩
  rw [hL.1]
  refine and_congr_right fun _ => ⟨fun h => ?_,fun h => ?_⟩
  · exact ⟨h.2,before_arrival hn h.2 h.1,arrival_horizon _ _ _ _⟩
  · refine ⟨le_of_not_gt fun g => ?_,h.1⟩
    exact absurd (arrival_le (t:=t) (hn z.1).2.1 g) (not_le.2 h.2.1)

lemma lists_tail {w : Set Time} {U V : List Key} {z : Key} (hw : ∀ v ∈ w, s < v)
    (hd : ∀ v ∈ w, Ioo s v ⊆ w) (h : lists n t Λ w (U ++ z::V)) :
    lists n t Λ (Ioo s (stamp n t z)) V := by
  have hp := List.pairwise_append.1 h.2
  have hV := List.pairwise_cons.1 hp.2.1
  have hz := (h.1 z).1 (List.mem_append_right _ List.mem_cons_self)
  refine ⟨fun v => ⟨fun hv => ?_,fun hv => ?_⟩,hV.2⟩
  · have g := (h.1 v).1 (List.mem_append_right _ (List.mem_cons_of_mem _ hv))
    exact ⟨g.1,g.2.1,hw _ g.2.2,hV.1 v hv⟩
  · have g : v ∈ U ++ z::V := (h.1 v).2 ⟨hv.1,hv.2.1,hd _ hz.2.2 hv.2.2⟩
    rcases List.mem_append.1 g with g|g
    · exact absurd (hp.2.2 v g z List.mem_cons_self) hv.2.2.2.not_gt
    · refine (List.mem_cons.1 g).resolve_left fun e => ?_
      rw [e] at hv; exact lt_irrefl _ hv.2.2.2

/-- In a large enough box, a chain is a chain of the word, and conversely. -/
lemma chain_deep (hn : regular n) (b : Bits) {w : Set Time} (hwt : w ⊆ Iic t)
    (hw : ∀ v ∈ w, s < v) (hd : ∀ v ∈ w, Ioo s v ⊆ w) (hL : lists n t Λ w L)
    (hΛ : Finset.Icc (i - 4*k) (i + 4*k) ⊆ Λ) :
    chain n s k i w ↔ deep k i (letters b L) := by
  induction k generalizing i w L with
  | zero => exact Iff.rfl
  | succ k ih =>
    have sub : ∀ v ∈ w, Ioo s v ⊆ Iic t := fun v hv u hu => hu.2.le.trans (hwt hv)
    have next : ∀ j ∈ Finset.Icc (0:ℤ) 3, ∀ c ∈ Finset.Icc (-1:ℤ) 4,
        Finset.Icc (i-j+c - 4*k) (i-j+c + 4*k) ⊆ Λ := by
      intro j hj c hc y hy
      rw [Finset.mem_Icc] at hj hc hy
      exact hΛ (Finset.mem_Icc.2 (by push_cast; omega))
    constructor
    · rintro ⟨v,hv,j,hj,hr,c,hc,g⟩
      obtain ⟨h₁,h₂⟩ := arrival_of_ring hn hr (hwt hv)
      let z : Key := (i-j,leftLim (n (i-j)) v)
      have hzv : stamp n t z = v := h₂
      have hjΛ : i-j ∈ Λ := by
        rw [Finset.mem_Icc] at hj
        exact hΛ (Finset.mem_Icc.2 (by push_cast; omega))
      have hz : z ∈ L := (hL.1 z).2 ⟨hjΛ,h₁,by rw [hzv]; exact hv⟩
      obtain ⟨U,V,rfl⟩ := List.append_of_mem hz
      have ht := lists_tail hw hd hL
      rw [hzv] at ht
      refine ⟨letters b U,(z.1,b z),letters b V,by simp [letters],j,hj,rfl,c,hc,?_⟩
      exact (ih (sub v hv) (fun u hu => hu.1)
        (fun u hu y hy => ⟨hy.1,hy.2.trans hu.2⟩) ht (next j hj c hc)).1 g
    · rintro ⟨U',z',V',e,j,hj,hz',c,hc,g⟩
      obtain ⟨U,W,rfl,rfl,eW⟩ := List.map_eq_append_iff.1 e
      obtain ⟨z,V,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.1 eW
      have hz := (hL.1 z).1 (List.mem_append_right _ List.mem_cons_self)
      have hr := (arrival_spec hn hz.2.1).1
      refine ⟨stamp n t z,hz.2.2,j,hj,?_,c,hc,?_⟩
      · rw [← show z.1 = i-j from hz']; exact hr
      · exact (ih (sub _ hz.2.2) (fun u hu => hu.1)
          (fun u hu y hy => ⟨hy.1,hy.2.trans hu.2⟩) (lists_tail hw hd hL) (next j hj c hc)).2 g

lemma depth_word (hn : regular n) (b : Bits) (hL : schedule n Λ s t L)
    (hΛ : Finset.Icc (i - 4*k) (i + 4*k) ⊆ Λ) :
    chain n s k i (Ioc s t) ↔ deep k i (letters b L) :=
  chain_deep hn b (fun _ h => h.2) (fun _ h => h.1)
    (fun _ h _ g => ⟨g.1,g.2.le.trans h.2⟩) (lists_schedule hn hL) hΛ

/-- A search that is not deep is read from the word of its box. -/
lemma flow_word (hn : good n) (hst : s ≤ t) (b : Bits) (hL : schedule n Λ s t L)
    (hΛ : Finset.Icc (i - 4*k) (i + 4*k) ⊆ Λ) (hk : ¬ chain n s k i (Ioc s t))
    (h : Profile ℝ) :
    flow realStep n (marks b) s h t i = (letters b L).foldr readRow h i := by
  rw [hL.flow_eq hn b h]
  refine local_flow reads_real hn (marks b) s t hst i k hk _ _ _ _
    (columns_good hn Λ) (fun _ _ => rfl) ?_ t ⟨hst,le_rfl⟩
  intro a ha u _ g
  rw [abs_le] at ha
  exact fires_columns n (hΛ (Finset.mem_Icc.2 (by omega))) _ _ _

/-- It also depends on the initial profile only within its depth. -/
lemma flow_near (hn : good n) (hst : s ≤ t) (m : Marks) (hk : ¬ chain n s k i (Ioc s t))
    {f g : Profile ℝ} (h : ∀ y : ℤ, |y-i| ≤ 4*(k:ℤ) → f y = g y) :
    flow realStep n m s f t i = flow realStep n m s g t i :=
  local_flow reads_real hn m s t hst i k hk _ _ _ _ hn h (fun _ _ _ _ _ => Iff.rfl) t
    ⟨hst,le_rfl⟩

end Competition

end TetrominoDeposition.Cell
