/-
Le Chen. Two chances (row 4, unit 4F): the second bound of E:rc-levels. Under splitting the
letters at I₀ are those of the ring word of the record, so a connection of L:rc-join inside I₀
is a path missing I₁. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.TwoChances.Law
public import TetrominoDeposition.Ring.Crossing.Arcs
public import TetrominoDeposition.Ring.ConfinedLaw.Target

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring

open Graphical Confined Lift Crossing Exterior

namespace TwoChances

variable {L : ℕ} [NeZero L]

/-- The filter keeping the letters at I₀. -/
def inI0 (L : ℕ) (a : Letter (2*L)) : Bool := @decide (a.1 ∈ I0 L) (Classical.propDecidable _)

omit [NeZero L] in
lemma fillE_F_congr {M : ℕ} (E : Slot M → List (Letter M)) (F F' : List (Letter M) → List (Letter M))
    (p : Program M) (z : ℕ → Slot M) (h : ∀ w, some w ∈ p → F w = F' w) :
    fillE E F p z = fillE E F' p z := by
  induction p generalizing z with
  | nil => rfl
  | cons o p ih =>
    cases o with
    | none => simp only [fillE]; rw [ih _ fun w hw => h w (List.mem_cons_of_mem _ hw)]
    | some w =>
      simp only [fillE]
      rw [h w List.mem_cons_self, ih _ fun w hw => h w (List.mem_cons_of_mem _ hw)]

omit [NeZero L] in
lemma filter_map_eq {α β : Type*} (f : α → β) (q : β → Bool) (l : List α) :
    (l.map f).filter q = l.flatMap (fun k => if q (f k) then [f k] else []) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.filter_cons, List.flatMap_cons, ih]
    split <;> simp

lemma upto_self {M : ℕ} {D : List (Background M)} {T : Time} (h : ∀ d ∈ D, d.1 ≤ T) :
    upto D T = D :=
  List.filter_eq_self.mpr fun d hd => by simpa using h d hd

omit [NeZero L] in
lemma I0_arcs {i : ZMod (2*L)} (h : i ∈ I0 L) : i ∈ arcs L := (mem_arcs i).mpr (Or.inl h)

/-- Under splitting the letters at I₀ are those of the ring word. -/
lemma word_I0 {r : Time} {D : List (Background (2*L))} (hs : Standing L r D) {n : Counts}
    (hn : regular n) (b : Cell.Bits) :
    (word (2*L) n b r).filter (inI0 L) = (fam L D true n b r).filter (inI0 L) := by
  have hup : upto D r = D := upto_self fun d hd => (hs.out.2.2 d hd).1
  rw [fam, paired_eq, filter_fillE, hup]
  rw [fillE_F_congr _ _ (fun _ => []) _ _ (fun w hw => by
    obtain ⟨d, hd, rfl⟩ := mem_program hw
    rw [List.filter_eq_nil_iff]
    intro a ha
    have hout : d.2.1.1 ∉ arcs L := (hs.out.2.2 d hd).2
    have hout' : twin d.2.1.1 ∉ arcs L := fun h => hout ((arcs_twin _).mp h)
    rcases (mem_fixedGroup (by simpa using ha)).1 with h | h
    · simp only [inI0, decide_eq_true_eq]; exact fun h0 => hout (h ▸ I0_arcs h0)
    · simp only [inI0, decide_eq_true_eq]; exact fun h0 => hout' (h ▸ I0_arcs h0))]
  rw [fillE_nil_fixed, program_slots hs.out hn, word, filter_map_eq]
  apply List.flatMap_congr
  intro k _
  simp only [slots]
  by_cases ha : (letter (2*L) n b k).1 ∈ arcs L
  · simp [emit, ha, List.filter_cons]
  · have h0 : ¬ (letter (2*L) n b k).1 ∈ I0 L := fun h0 => ha (I0_arcs h0)
    simp [emit, ha, inI0, h0]

lemma word_cells (n : Counts) (b : Cell.Bits) (T : Time) :
    ∀ a ∈ word (2*L) n b T, isCell a.2 := by
  intro a ha
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
  exact ⟨_, rfl⟩

lemma J_arc {c : ℝ} (hc : c ≤ ((L / 16 : ℕ) : ℝ)) {x : ℤ} (hx : x ∈ {x : ℤ | |(x : ℝ) - 0| ≤ c}) :
    x ∈ arc L 0 := by
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h1 : |(x : ℝ)| ≤ ((L / 16 : ℕ) : ℝ) := by
    have := hx; simp only [mem_ofPred_eq, sub_zero] at this; linarith
  have h2 : |x| ≤ rad L := by
    simp only [rad]
    exact Int.cast_le.mp (show ((|x| : ℤ) : ℝ) ≤ (((L / 16 : ℕ) : ℤ) : ℝ) by
      rw [Int.cast_abs, Int.cast_natCast]; exact h1)
  exact (arc_iff hL0 0).mpr ⟨0, by simpa using h2⟩

lemma J_inj {c : ℝ} (hc : c ≤ ((L / 16 : ℕ) : ℝ)) :
    InjOn (fun x : ℤ => (x : ZMod (2*L))) {x : ℤ | |(x : ℝ) - 0| ≤ c} := by
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hb : ∀ {x : ℤ}, x ∈ {x : ℤ | |(x : ℝ) - 0| ≤ c} → |x| ≤ rad L := by
    intro x hx
    have h1 : |(x : ℝ)| ≤ ((L / 16 : ℕ) : ℝ) := by
      have := hx; simp only [mem_ofPred_eq, sub_zero] at this; linarith
    simp only [rad]
    exact Int.cast_le.mp (show ((|x| : ℤ) : ℝ) ≤ (((L / 16 : ℕ) : ℤ) : ℝ) by
      rw [Int.cast_abs, Int.cast_natCast]; exact h1)
  intro x hx y hy hxy
  have hR := rad_mul_le (L := L)
  have hx' := hb hx
  have hy' := hb hy
  have e : ((x - y : ℤ) : ZMod (2*L)) = 0 := by push_cast; simpa [sub_eq_zero] using hxy
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e
  have h0 := Int.eq_zero_of_abs_lt_dvd e (by
    rw [abs_le] at hx' hy'; rw [abs_lt]; push_cast; constructor <;> omega)
  omega

/-- A connection of L:rc-join inside I₀ breaks every level below its score
for the paths of the split word missing I₁. -/
lemma level_event {r : Time} {D : List (Background (2*L))} (hs : Standing L r D) {n : Counts}
    (hn : regular n) (b : Cell.Bits) {I : Set ℤ} (hI : (0 : ℤ) ∈ I) {c h0 hh : ℝ}
    (hc : c ≤ ((L / 16 : ℕ) : ℝ)) (hlt : hh < h0)
    (hj : joins I {x : ℤ | |(x : ℝ) - 0| ≤ c} h0
      (traceRing ((word (2*L) n b r).drop (total (sites (2*L) n) 0)))) :
    ¬ missBelow (fam L D true n b r) hh := by
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  obtain ⟨qq, V, hVJ, hq, ht⟩ := hj 0 hI 0 hI
  have h0tot : total (sites (2*L) n) 0 = 0 := by simp [total, sites, (hn _).1]
  rw [h0tot, List.drop_zero] at ht
  have hVarc : ∀ z ∈ V, z ∈ arc L 0 := fun z hz => J_arc hc (hVJ hz)
  have hR : ∀ z ∈ V, (z : ZMod (2*L)) ∈ I0 L := fun z hz => (mem_I0 z).mpr (hVarc z hz)
  have ht1 := (trace_filter (fun i => i ∈ I0 L) _ (fun a ha _ => word_cells n b r a ha) hR).mp ht
  have ht2 : traceRing ((fam L D true n b r).filter (inI0 L)) 0 0 qq V := by
    rw [← word_I0 hs hn b]; exact ht1
  have ht3 := (trace_filter (fun i => i ∈ I0 L) _
    (fun a ha _ => fam_cells hs true n b r a ha) hR).mpr ht2
  intro hm
  have := hm 0 0 qq V ht3 (Set.disjoint_left.mpr fun z hz h1 => arcs_disjoint hL0 (hVarc z hz) h1)
  linarith

end TwoChances

end TetrominoDeposition.Ring
