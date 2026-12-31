/-
Le Chen. Two chances (row 4, unit 4F): the paired words through time T form a chronological
family whose exterior letters are those of D. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.TwoChances.Relabel
public import TetrominoDeposition.Ring.Exterior.Marked
public import TetrominoDeposition.Ring.Last

@[expose] public section
noncomputable section

open Set Filter Topology

namespace TetrominoDeposition.Ring

open Graphical Confined Lift Crossing Exterior

namespace TwoChances

variable {L : ℕ} [NeZero L]

/-! ### Lists -/

lemma prefix_drop {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂) (k : ℕ) :
    l₁.drop k <+: l₂.drop k := by
  obtain ⟨t, rfl⟩ := h
  by_cases hk : k ≤ l₁.length
  · rw [List.drop_append_of_le_length hk]; exact List.prefix_append _ _
  · rw [List.drop_eq_nil_of_le (by omega)]; exact List.nil_prefix

lemma prefix_flatMap {α β : Type*} (f : α → List β) {l₁ l₂ : List α} (h : l₁ <+: l₂) :
    l₁.flatMap f <+: l₂.flatMap f := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t.flatMap f, by rw [List.flatMap_append]⟩

/-! ### The launches through a time -/

/-- The launches of D through time T. -/
def upto {M : ℕ} (D : List (Background M)) (T : Time) : List (Background M) :=
  D.filter fun d => decide (d.1 ≤ T)

lemma upto_nil_of_lt {M : ℕ} {D : List (Background M)} {T : Time} (d : Background M) (hd : T < d.1) (hD : ∀ e ∈ D, d.1 < e.1) :
    upto (d :: D) T = [] := by
  simp only [upto, List.filter_cons, decide_eq_true_eq, not_le.mpr hd, ite_false]
  rw [List.filter_eq_nil_iff]
  intro e he
  simpa using (hd.trans (hD e he))

lemma upto_prefix {M : ℕ} {D : List (Background M)} (ho : D.Pairwise (fun d e => d.1 < e.1))
    {a b : Time} (hab : a ≤ b) : upto D a <+: upto D b := by
  induction D with
  | nil => exact List.nil_prefix
  | cons d D ih =>
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp ho
    by_cases hd : d.1 ≤ a
    · simp only [upto, List.filter_cons, decide_eq_true_eq, hd, hd.trans hab, ite_true]
      exact (List.prefix_cons_inj d).mpr (ih h₂)
    · rw [upto_nil_of_lt d (not_le.mp hd) h₁]
      exact List.nil_prefix

/-! ### Programs through two times -/

lemma program_top {M : ℕ} (K : Time → ℕ) {T T' : Time} (h : K T = K T') (j : ℕ)
    (D : List (Background M)) : program K T j D = program K T' j D := by
  induction D generalizing j with
  | nil => simp [program, h]
  | cons d D ih => simp [program, ih]

/-! ### The paired family -/

/-- The slots of a record read on one channel. -/
def slots (L : ℕ) [NeZero L] (e : Bool) (n : Counts) (b : Cell.Bits) : ℕ → Slot (2*L) :=
  fun k => (((letter (2*L) n b k).1, e), (letter (2*L) n b k).2)

lemma paired_eq (D : List (Background (2*L))) (T : Time) (e : Bool) (n : Counts)
    (b : Cell.Bits) :
    paired D T n (bitsOf e) (rowsFor (2*L) e b) =
      fillE (emit (arcs L)) id (program (total (sites (2*L) n)) T 0 (upto D T)) (slots L e n b) := by
  rw [paired, pairedWord, fill_eq]
  congr 1
  funext k
  exact fixed_choices e n b k

/-- The proposals through time t, emitted on channel e. -/
def props (L : ℕ) [NeZero L] (E : Slot (2*L) → List (Letter (2*L))) (n : Counts)
    (z : ℕ → Slot (2*L)) (t : Time) : List (Letter (2*L)) :=
  (List.range (total (sites (2*L) n) t)).flatMap fun k => E (z k)

/-- A record and launches with the standing hypotheses of 4F. -/
structure Standing (L : ℕ) [NeZero L] (r : Time) (D : List (Background (2*L))) : Prop where
  out : fixedOutside (arcs L) r D
  cells : ∀ d ∈ D, isCell d.2.1.2
  flags : ∀ d ∈ D, d.2.2 = true
  pos : ∀ d ∈ D, 0 < d.1

lemma fillE_asm (E : Slot (2*L) → List (Letter (2*L))) (F : List (Letter (2*L)) → List (Letter (2*L)))
    {n : Counts} (hn : regular n) (z : ℕ → Slot (2*L)) {D : List (Background (2*L))}
    (ho : D.Pairwise (fun d e => d.1 < e.1)) (T : Time) :
    fillE E F (program (total (sites (2*L) n)) T 0 (upto D T)) z =
      asm (props L E n z) (fun d => F (fixedGroup d)) T (upto D T) 0 := by
  have h := fillE_program E F (total (sites (2*L) n)) (total_mono _ hn) T z (upto D T) 0
    (ho.sublist List.filter_sublist)
    (fun d hd => by simpa [upto] using (List.mem_filter.mp hd).2) (fun _ _ => Nat.zero_le _)
    (Nat.zero_le _)
  have e : (fun k => z (0 + k)) = z := by funext k; simp
  rw [e] at h
  simp only [List.range_zero, List.flatMap_nil, List.length_nil] at h
  exact h

lemma props_prefix (E : Slot (2*L) → List (Letter (2*L))) {n : Counts} (hn : regular n)
    (z : ℕ → Slot (2*L)) {s t : Time} (hst : s ≤ t) : props L E n z s <+: props L E n z t := by
  unfold props
  apply prefix_flatMap
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (total_mono (2*L) hn hst)
  rw [hm, List.range_add]
  exact List.prefix_append _ _

omit [NeZero L] in
lemma asm_prefix {α : Type*} (P : Time → List α) (hP : ∀ s t, s ≤ t → P s <+: P t)
    (G : Background (2*L) → List α) {a b : Time} (hab : a ≤ b) :
    ∀ (D₁ t : List (Background (2*L))) (k : ℕ), (∀ d ∈ D₁, d.1 ≤ a) →
      (∀ d ∈ t, a < d.1) → (∀ d ∈ D₁ ++ t, d.1 ≤ b) →
      asm P G a D₁ k <+: asm P G b (D₁ ++ t) k := by
  intro D₁
  induction D₁ with
  | nil =>
    intro t k _ hlt hb
    cases t with
    | nil => exact prefix_drop (hP a b hab) k
    | cons d t =>
      have hd := hlt d List.mem_cons_self
      simp only [List.nil_append, asm]
      exact (prefix_drop (hP a d.1 hd.le) k).trans ⟨G d ++ asm P G b t (P d.1).length, by simp⟩
  | cons d D₁ ih =>
    intro t k ha hlt hb
    simp only [List.cons_append, asm, List.append_assoc, List.prefix_append_right_inj]
    exact ih t _ (fun e he => ha e (List.mem_cons_of_mem _ he)) hlt
      (fun e he => hb e (List.mem_cons_of_mem _ he))

/-- The paired family through T on channel e. -/
def fam (L : ℕ) [NeZero L] (D : List (Background (2*L))) (e : Bool) (n : Counts)
    (b : Cell.Bits) (T : Time) : List (Letter (2*L)) :=
  paired D T n (bitsOf e) (rowsFor (2*L) e b)

lemma fam_asm {D : List (Background (2*L))} (ho : D.Pairwise (fun d e => d.1 < e.1)) (e : Bool)
    {n : Counts} (hn : regular n) (b : Cell.Bits) (T : Time) :
    fam L D e n b T = asm (props L (emit (arcs L)) n (slots L e n b)) fixedGroup T (upto D T) 0 := by
  rw [fam, paired_eq, fillE_asm _ _ hn _ ho]
  rfl

lemma fam_prefix {D : List (Background (2*L))} (ho : D.Pairwise (fun d e => d.1 < e.1)) (e : Bool)
    {n : Counts} (hn : regular n) (b : Cell.Bits) {a c : Time} (hac : a ≤ c) :
    fam L D e n b a <+: fam L D e n b c := by
  rw [fam_asm ho e hn, fam_asm ho e hn]
  obtain ⟨t, ht⟩ := upto_prefix ho hac
  have hnd : (upto D c).Nodup :=
    (ho.sublist List.filter_sublist).imp fun h he => (he ▸ h).false
  rw [← ht] at hnd ⊢
  refine asm_prefix _ (fun s t hst => props_prefix _ hn _ hst) _ hac _ _ 0
    (fun d hd => by simpa [upto] using (List.mem_filter.mp hd).2) (fun d hd => ?_)
    (fun d hd => by
      rw [ht] at hd
      simpa [upto] using (List.mem_filter.mp hd).2)
  by_contra hle
  have hdc : d ∈ upto D c := ht ▸ List.mem_append_right _ hd
  have hda : d ∈ upto D a :=
    List.mem_filter.mpr ⟨(List.mem_filter.mp hdc).1, by simpa using not_lt.mp hle⟩
  exact List.disjoint_of_nodup_append hnd hda hd

lemma fam_zero {r : Time} {D : List (Background (2*L))} (hs : Standing L r D) (e : Bool)
    {n : Counts} (hn : regular n) (b : Cell.Bits) : fam L D e n b 0 = [] := by
  have hu : upto D 0 = [] := by
    rw [upto, List.filter_eq_nil_iff]
    intro d hd
    simpa using (hs.pos d hd).ne'
  have hk : total (sites (2*L) n) 0 = 0 := by
    simp [total, sites, (hn _).1]
  rw [fam_asm hs.out.2.1 e hn, hu]
  simp [asm, props, hk]

lemma fam_eventually {D : List (Background (2*L))} (e : Bool) {n : Counts} (hn : regular n)
    (b : Cell.Bits) (t : Time) : ∀ᶠ t' in 𝓝[>] t, fam L D e n b t' = fam L D e n b t := by
  have hK : ∀ᶠ t' in 𝓝[>] t, total (sites (2*L) n) t' = total (sites (2*L) n) t := by
    have he : ∀ᶠ t' in 𝓝[>] t, ∀ i : ZMod (2*L), sites (2*L) n i t' = sites (2*L) n i t := by
      refine eventually_all.mpr fun i => ?_
      have hc : Tendsto (n i.val) (𝓝[>] t) (𝓝 (n i.val t)) :=
        (hn i.val).2.2.1.isRightContinuous t
      rwa [nhds_discrete, tendsto_pure] at hc
    exact he.mono fun t' h => Finset.sum_congr rfl fun i _ => h i
  have hD : ∀ᶠ t' in 𝓝[>] t, ∀ d ∈ D.toFinset, (d.1 ≤ t' ↔ d.1 ≤ t) := by
    refine (Filter.eventually_all_finset _).mpr fun d _ => ?_
    · 
      by_cases hd : d.1 ≤ t
      · filter_upwards [self_mem_nhdsWithin] with t' ht'
        exact ⟨fun _ => hd, fun _ => hd.trans (le_of_lt ht')⟩
      · filter_upwards [Ioo_mem_nhdsGT (not_le.mp hd)] with t' ht'
        exact ⟨fun h => absurd h (not_le.mpr ht'.2), fun h => absurd h hd⟩
  filter_upwards [hK, hD] with t' h1 h2
  have hu : upto D t' = upto D t := by
    unfold upto
    exact List.filter_congr fun d hd => by simp [h2 d (List.mem_toFinset.mpr hd)]
  rw [fam, fam, paired_eq, paired_eq, hu, program_top _ h1]

/-- Every index up to the length at r is a cut. -/
lemma fam_cuts {r : Time} {D : List (Background (2*L))} (hs : Standing L r D) (e : Bool)
    {n : Counts} (hn : regular n) (b : Cell.Bits) :
    ∀ i ≤ (fam L D e n b r).length, ∃ a : Time, a ≤ r ∧ Returns.cut (fam L D e n b) a i := by
  intro i hi
  let f := fun t => (fam L D e n b t).length
  have hmono : Monotone f := fun s t hst => (fam_prefix hs.out.2.1 e hn b hst).length_le
  let S := {a : Time | a ≤ r ∧ i ≤ f a}
  have hS : r ∈ S := ⟨le_rfl, hi⟩
  set a₀ := sInf S with ha₀
  have hbdd : BddBelow S := ⟨0, fun x _ => bot_le⟩
  have ha₀r : a₀ ≤ r := csInf_le hbdd hS
  have hbefore : ∀ r' < a₀, f r' ≤ i := by
    intro r' hr'
    have hn' : r' ∉ S := notMem_of_lt_csInf hr' hbdd
    by_contra h
    exact hn' ⟨hr'.le.trans ha₀r, (not_le.mp h).le⟩
  refine ⟨a₀, ha₀r, ?_, hbefore⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc, hcs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp (fam_eventually (D := D) e hn b a₀))
  obtain ⟨s, hsS, hsc⟩ := exists_lt_of_csInf_lt ⟨r, hS⟩ hc
  have hs0 : a₀ ≤ s := csInf_le hbdd hsS
  rcases hs0.lt_or_eq with h | h
  · have := hcs ⟨h, hsc⟩
    have hfs : f s = f a₀ := by simp only [f]; rw [show fam L D e n b s = fam L D e n b a₀ from this]
    exact absurd hsS.2 (by rw [hfs]; exact not_le.mpr hlt)
  · exact absurd hsS.2 (by rw [← h]; exact not_le.mpr hlt)

omit [NeZero L] in
lemma mem_fillE {E : Slot (2*L) → List (Letter (2*L))} {F : List (Letter (2*L)) → List (Letter (2*L))}
    {p : Program (2*L)} {z : ℕ → Slot (2*L)} {a : Letter (2*L)} (h : a ∈ fillE E F p z) :
    (∃ k, a ∈ E (z k)) ∨ ∃ w, some w ∈ p ∧ a ∈ F w := by
  induction p generalizing z with
  | nil => simp [fillE] at h
  | cons o p ih =>
    cases o with
    | none =>
      rw [fillE, List.mem_append] at h
      rcases h with h | h
      · exact Or.inl ⟨0, h⟩
      · rcases ih h with ⟨k, hk⟩ | ⟨w, hw, hw'⟩
        · exact Or.inl ⟨k+1, hk⟩
        · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, hw'⟩
    | some w =>
      rw [fillE, List.mem_append] at h
      rcases h with h | h
      · exact Or.inr ⟨w, List.mem_cons_self, h⟩
      · rcases ih h with ⟨k, hk⟩ | ⟨w', hw, hw'⟩
        · exact Or.inl ⟨k, hk⟩
        · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw, hw'⟩

lemma mem_program {M : ℕ} {K : Time → ℕ} {T : Time} {j : ℕ} {D : List (Background M)}
    {w : List (Letter M)} (h : some w ∈ program K T j D) : ∃ d ∈ D, w = fixedGroup d := by
  induction D generalizing j with
  | nil => simp [program] at h
  | cons d D ih =>
    simp only [program, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · simp at h
    · exact ⟨d, List.mem_cons_self, (Option.some.inj h)⟩
    · obtain ⟨d', hd', rfl⟩ := ih h
      exact ⟨d', List.mem_cons_of_mem _ hd', rfl⟩

lemma mem_emit {M : ℕ} [NeZero M] {A : Set (ZMod M)} {z : Slot M} {a : Letter M}
    (h : a ∈ emit A z) : z.1.1 ∈ A ∧ (a.1 = z.1.1 ∨ a.1 = twin z.1.1) ∧ a.2 = z.2 := by
  unfold emit at h
  split_ifs at h with h1 h2 h3
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; exact ⟨h1, Or.inl rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨h1, Or.inl rfl, rfl⟩
    · exact ⟨h1, Or.inr rfl, rfl⟩
  · simp at h
  · simp at h

lemma mem_fixedGroup {M : ℕ} {d : Background M} {a : Letter M} (h : a ∈ fixedGroup d) :
    (a.1 = d.2.1.1 ∨ a.1 = twin d.2.1.1) ∧ a.2 = d.2.1.2 := by
  unfold fixedGroup at h
  split_ifs at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨Or.inl rfl, rfl⟩
    · exact ⟨Or.inr rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; exact ⟨Or.inl rfl, rfl⟩

lemma partP_in {a : Letter (2*L)} (h : a.1 ∈ arcs L) : partP L a = false := by
  simpa [partP, arcs] using h

lemma partP_out {a : Letter (2*L)} (h : a.1 ∉ arcs L) : partP L a = true := by
  simpa [partP, arcs] using h

lemma fam_cells {r : Time} {D : List (Background (2*L))} (hs : Standing L r D) (e : Bool)
    (n : Counts) (b : Cell.Bits) (T : Time) : ∀ a ∈ fam L D e n b T, isCell a.2 := by
  intro a ha
  rw [fam, paired_eq] at ha
  rcases mem_fillE ha with ⟨k, hk⟩ | ⟨w, hw, hw'⟩
  · rw [(mem_emit hk).2.2]
    exact ⟨_, rfl⟩
  · obtain ⟨d, hd, rfl⟩ := mem_program hw
    rw [(mem_fixedGroup hw').2]
    exact hs.cells d (List.mem_filter.mp hd).1

/-- The exterior letters of the paired word through T are those of D. -/
lemma fam_part {r : Time} {D : List (Background (2*L))} (hs : Standing L r D) (e : Bool)
    (n : Counts) (b : Cell.Bits) (T : Time) : part L (fam L D e n b T) = outer D T := by
  classical
  rw [fam, paired_eq, part_eq, filter_fillE]
  have h1 : ∀ k, ((emit (arcs L) (slots L e n b k)).filter (partP L)) =
      ((fun _ => ([] : List (Letter (2*L)))) (slots L e n b k)) := by
    intro k
    rw [List.filter_eq_nil_iff]
    intro a ha
    obtain ⟨hA, hs', -⟩ := mem_emit ha
    rcases hs' with h | h
    · simp [partP_in (h ▸ hA)]
    · simp [partP_in (a := a) (h ▸ (arcs_twin _).mpr hA)]
  rw [fillE_congr _ (fun _ => []) _ _ _ (slots L e n b) h1, fillE_nil_emit]
  unfold outer
  apply List.flatMap_congr
  intro d hd
  have hd' := (List.mem_filter.mp hd).1
  have hout : d.2.1.1 ∉ arcs L := (hs.out.2.2 d hd').2
  have hout' : twin d.2.1.1 ∉ arcs L := fun h => hout ((arcs_twin _).mp h)
  rw [id, List.filter_eq_self]
  intro a ha
  rcases (mem_fixedGroup (by simpa using ha)).1 with h | h
  · simp [partP_out (h ▸ hout)]
  · simp [partP_out (a := a) (h ▸ hout')]

/-- The paired family is chronological on a regular record. -/
lemma fam_chronological {r : Time} {D : List (Background (2*L))} (hs : Standing L r D) (e : Bool)
    {n : Counts} (hn : regular n) (b : Cell.Bits) : Chronological r (fam L D e n b) :=
  ⟨fam_zero hs e hn b, fun _ _ hab _ => fam_prefix hs.out.2.1 e hn b hab,
    fam_cells hs e n b r, fam_cuts hs e hn b⟩

end TwoChances

end TetrominoDeposition.Ring
