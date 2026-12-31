/-
Le Chen. The exterior model (row 4, unit 4D2): the duplicated word of the merged record is the
paired word of the exterior launches of the first copy with the interior proposals of the
second copy at θ = 0, and its exterior letters are those of the launches.
Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ExteriorModel.Launches

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring

open Graphical Confined Lift Crossing Exterior TwoChances

namespace ExteriorModel

/-! ### Assembling words -/

section Asm

variable {M : ℕ} {α : Type*} (P : Time → List α) (G : Background M → List α)

lemma asm_top {T T' : Time} (h : P T = P T') :
    ∀ (D : List (Background M)) (k : ℕ), asm P G T D k = asm P G T' D k
  | [], k => by simp [asm, h]
  | d :: D, k => by simp [asm, asm_top h D]

lemma asm_snoc (T : Time) (d : Background M) :
    ∀ (D : List (Background M)) (k : ℕ),
      asm P G T (D ++ [d]) k = asm P G d.1 D k ++ G d ++ (P T).drop (P d.1).length
  | [], k => by simp [asm]
  | e :: D, k => by simp [asm, asm_snoc T d D, List.append_assoc]

lemma asm_extend {s T : Time} {x : List α} (hT : P T = P s ++ x) :
    ∀ (D : List (Background M)) (k : ℕ), (∀ d ∈ D, (P d.1).length ≤ (P s).length) →
      k ≤ (P s).length → asm P G T D k = asm P G s D k ++ x
  | [], k, _, hk => by simp [asm, hT, List.drop_append_of_le_length hk]
  | d :: D, k, hD, _ => by
    simp only [asm]
    rw [asm_extend hT D _ (fun e he => hD e (List.mem_cons_of_mem _ he)) (hD d List.mem_cons_self)]
    simp [List.append_assoc]

end Asm

variable {L : ℕ} [NeZero L]

lemma intP_eq (a : Letter L) : intP L a = !extP L a := by
  simp [intP, extP]

/-- The doubled interior letters of the C_L word through t. -/
def inner (L : ℕ) [NeZero L] (n : Counts) (k : Cell.Bits) (t : Time) : List (Letter (2*L)) :=
  doubled ((word L n k t).filter (intP L))

lemma word_total {n : Counts} {T T' : Time} (h : total (sites L n) T = total (sites L n) T')
    (k : Cell.Bits) : word L n k T = word L n k T' := by
  simp [word, h]

lemma word_prefix {n : Counts} (hn : regular n) (k : Cell.Bits) {s t : Time} (h : s ≤ t) :
    word L n k s <+: word L n k t := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (total_mono L hn h)
  simp only [word, hm, List.range_add, List.map_append]
  exact List.prefix_append _ _

lemma inner_prefix {n : Counts} (hn : regular n) (k : Cell.Bits) {s t : Time} (h : s ≤ t) :
    inner L n k s <+: inner L n k t :=
  prefix_flatMap _ ((word_prefix hn k h).filter _)

omit [NeZero L] in
lemma doubled_one (a : Letter L) : doubled [a] = [(lower a.1, a.2), (twin (lower a.1), a.2)] := rfl

omit [NeZero L] in
lemma doubled_append (u w : List (Letter L)) : doubled (u ++ w) = doubled u ++ doubled w := by
  simp [doubled]

/-- The doubled C_L word is assembled from its interior letters and the
duplicated groups of its exterior launches. -/
theorem word_asm {n : Counts} (hn : regular n) (k : Cell.Bits) (T : Time) :
    doubled (word L n k T) = asm (inner L n k) fixedGroup T (launches L T n k) 0 := by
  induction hk : total (sites L n) T using Nat.strong_induction_on generalizing T with
  | _ m ih =>
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · have hw : word L n k T = [] := by simp [word, hk]
    have hl : launches L T n k = [] := by simp [launches_eq, hk]
    simp [hl, asm, inner, hw, doubled]
  · obtain ⟨u, s, hcut, i, hi⟩ := last_cut hn (hk ▸ hpos)
    have hlt : total (sites L n) s < m := by rw [← hk, hcut.total_eq hn hi]; omega
    have IH := ih _ hlt s rfl
    have hw := hcut.word_eq hn hi k
    have huT : word L n k u = word L n k T :=
      word_total (Finset.sum_congr rfl fun j _ => hcut.after j) k
    rw [cut_launches hcut hn hi k, hw, doubled_append]
    by_cases hx : extP L (i, Cell.cell (k (i.val, Function.leftLim (n i.val) u))) = true
    · have hint : intP L (i, Cell.cell (k (i.val, Function.leftLim (n i.val) u))) = false := by
        rw [intP_eq, hx]; rfl
      have hin : inner L n k T = inner L n k s := by
        simp [inner, hw, List.filter_append, hint, -ZMod.natCast_val]
      have hiu : inner L n k u = inner L n k T := by simp only [inner, huT]
      simp only [hx, ↓reduceIte]
      rw [asm_snoc, hiu, List.drop_length, List.append_nil,
        asm_top _ _ (hiu.trans hin) _ 0, ← IH]
      simp [fixedGroup, doubled, duplicate]
    · have hx' : extP L (i, Cell.cell (k (i.val, Function.leftLim (n i.val) u))) = false := by
        simpa using hx
      have hint : intP L (i, Cell.cell (k (i.val, Function.leftLim (n i.val) u))) = true := by
        rw [intP_eq, hx']; rfl
      have hin : inner L n k T =
          inner L n k s ++ doubled [(i, Cell.cell (k (i.val, Function.leftLim (n i.val) u)))] := by
        simp [inner, hw, List.filter_append, hint, doubled_append, -ZMod.natCast_val]
      simp only [hx', Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [asm_extend _ _ hin _ 0 (fun d hd => (inner_prefix hn k
        ((launches_standing hn s k).1.2.2 d hd).1).length_le) (Nat.zero_le _), ← IH]

/-! ### The interior proposals -/

/-- The emission of a letter of the C_{2L} word on the duplicated channel. -/
def Ea (L : ℕ) [NeZero L] (a : Letter (2*L)) : List (Letter (2*L)) :=
  emit (arcs L) ((a.1, false), a.2)

/-- The doubled interior letter of a letter of the C_L word. -/
def Fo (L : ℕ) [NeZero L] (a : Letter L) : List (Letter (2*L)) := doubled ([a].filter (intP L))

lemma inner_flatMap (n : Counts) (k : Cell.Bits) (t : Time) :
    inner L n k t = (word L n k t).flatMap (Fo L) := by
  unfold inner
  generalize word L n k t = w
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.flatMap_cons, ← ih]
    cases h : intP L a <;> simp [Fo, doubled, h]

/-- The duplicated proposals of a regular record at the lower sites of the
arcs are the doubled interior letters of its C_L word. -/
lemma emit_word {n : Counts} (hn : regular n) (b : Cell.Bits) (T : Time) :
    (word (2*L) n b T).flatMap (Ea L) = (word L n b T).flatMap (Fo L) := by
  induction hk : total (sites (2*L) n) T using Nat.strong_induction_on generalizing T with
  | _ m ih =>
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp [word, hk, lower_zero hk]
  · obtain ⟨u, s, h, i, hi⟩ := last_cut hn (hk ▸ hpos)
    have hlt : total (sites (2*L) n) s < m := by rw [← hk, h.total_eq hn hi]; omega
    rw [h.word_eq hn hi, List.flatMap_append, ih _ hlt s rfl, List.flatMap_singleton]
    by_cases hl : i.val < L
    · let j : ZMod L := i.val
      have hj : j.val = i.val := ZMod.val_natCast_of_lt hl
      have he : lower j = i := ZMod.val_injective _ ((lower_val j).trans hj)
      have hr : ring n j.val u := by rwa [hj]
      rw [h.restrict.word_eq hn hr, List.flatMap_append, List.flatMap_singleton]
      congr 1
      rw [hj]
      have hf := (first_iff i).mpr hl
      by_cases hA : ((i.val : ℕ) : ℤ) ∈ exterior L
      · have h1 : i ∉ arcs L := by simp [arcs, hA, -ZMod.natCast_val]
        have h2 : intP L (j, Cell.cell (b (↑i.val, Function.leftLim (n ↑i.val) u))) = false := by
          simp [intP, hj, hA, -ZMod.natCast_val]
        simp [Ea, Fo, emit, h1, h2, doubled, -ZMod.natCast_val]
      · have h1 : i ∈ arcs L := by simp [arcs, hA, -ZMod.natCast_val]
        have h2 : intP L (j, Cell.cell (b (↑i.val, Function.leftLim (n ↑i.val) u))) = true := by
          simp [intP, hj, hA, -ZMod.natCast_val]
        simp [Ea, Fo, emit, h1, h2, hf, doubled, he, -ZMod.natCast_val]
    · have he := h.skip_upper hn hi (le_of_not_gt hl)
      have hm := mt (first_iff i).mp hl
      rw [word_total he]
      simp [Ea, emit, hm]

lemma props_eq (n : Counts) (b : Cell.Bits) (t : Time) :
    props L (emit (arcs L)) n (slots L false n b) t = (word (2*L) n b t).flatMap (Ea L) := by
  simp [props, word, List.flatMap_map, slots, Ea]

/-! ### The merged record -/

variable {n₁ n₂ : Counts} {k₁ k₂ : Cell.Bits}

omit [NeZero L] in
lemma rst_merge_int :
    rst (exterior L)ᶜ (mergeCounts L n₁ n₂) = rst (exterior L)ᶜ n₂ := by
  funext z
  by_cases hz : z ∈ (exterior L)ᶜ
  · rw [rst_in hz, rst_in hz]
    simp [mergeCounts, show z ∉ exterior L from hz]
  · rw [rst_out hz, rst_out hz]

omit [NeZero L] in
lemma rstB_merge_int :
    rstB (exterior L)ᶜ (mergeBits L k₁ k₂) = rstB (exterior L)ᶜ k₂ := by
  funext p
  by_cases hp : p.1 ∈ (exterior L)ᶜ
  · simp [rstB, hp, mergeBits, show p.1 ∉ exterior L from hp]
  · simp [rstB, hp]

lemma inner_merge (h' : regular (mergeCounts L n₁ n₂)) (h₂ : regular n₂) (t : Time) :
    inner L (mergeCounts L n₁ n₂) (mergeBits L k₁ k₂) t = inner L n₂ k₂ t := by
  have hE : ∀ ℓ : Letter L, ((ℓ.1.val : ℕ) : ℤ) ∉ (exterior L)ᶜ → Fo L ℓ = [] := by
    intro ℓ hℓ
    have : intP L ℓ = false := by simpa [intP] using hℓ
    simp [Fo, this, doubled]
  rw [inner_flatMap, inner_flatMap, rst_word (M := L) _ h' (Fo L) hE,
    rst_word (M := L) _ h₂ (Fo L) hE,
    rst_merge_int, rstB_merge_int]

lemma launches_merge (h' : regular (mergeCounts L n₁ n₂)) (h₁ : regular n₁) (T : Time) :
    launches L T (mergeCounts L n₁ n₂) (mergeBits L k₁ k₂) = launches L T n₁ k₁ :=
  launches_ext h' h₁ (fun z hz => by simp [mergeCounts, hz])
    (fun p hp => by simp [mergeBits, hp]) T

/-- Note 3: the duplicated word of the merged record is the paired word at
θ = 0 of the exterior launches of the first copy and the second copy. -/
theorem merged_word (h₁ : regular n₁) (h₂ : regular n₂) (h' : regular (mergeCounts L n₁ n₂))
    (r : Time) :
    doubled (word L (mergeCounts L n₁ n₂) (mergeBits L k₁ k₂) r) =
      paired (launches L r n₁ k₁) r n₂ (bitsOf false) (rowsFor (2*L) false k₂) := by
  have hD := (launches_standing (L := L) h₁ r k₁).1.2.1
  rw [paired_eq, fillE_asm _ _ h₂ _ hD, word_asm h', upto_launches h₁ le_rfl,
    launches_merge h' h₁]
  have hP : inner L (mergeCounts L n₁ n₂) (mergeBits L k₁ k₂) =
      props L (emit (arcs L)) n₂ (slots L false n₂ k₂) := by
    funext t
    rw [inner_merge h' h₂, inner_flatMap, props_eq, emit_word h₂]
  rw [hP]
  rfl

/-- The exterior letters of the merged word through T ≤ r are those of the
launches of the first copy. -/
theorem merged_part (h₁ : regular n₁) (h' : regular (mergeCounts L n₁ n₂)) {r T : Time}
    (hT : T ≤ r) :
    part L (doubled (word L (mergeCounts L n₁ n₂) (mergeBits L k₁ k₂) T)) =
      outer (launches L r n₁ k₁) T := by
  rw [part_doubled, ← launches_flatMap, launches_merge h' h₁]
  show _ = (upto (launches L r n₁ k₁) T).flatMap fixedGroup
  rw [upto_launches h₁ hT]

end ExteriorModel

end TetrominoDeposition.Ring
