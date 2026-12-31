/-
Le Chen. I5. Reading the greatest attainable reward, including absence. Book, Chapter 20.
Adapted from Q7.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.ReaderRoute

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.IntegerContacts.Reader

open Graphical

variable {Ω α β γ : Type*} [MeasurableSpace Ω]

/-- A countably valued observation may be inserted into any measurable family
of tests. This avoids choosing a measurable structure on the offered scores. -/
def Readable (f : Ω → α) : Prop :=
  ∀ P : Ω → α → Prop, (∀ a, MeasurableSet {ω | P ω a}) → MeasurableSet {ω | P ω (f ω)}

lemma Readable.const (c : α) : Readable (fun _ : Ω => c) := fun _ h => h c

lemma Readable.map {f : Ω → α} (hf : Readable f) (g : α → β) :
    Readable (fun ω => g (f ω)) := fun P h => hf (fun ω a => P ω (g a)) (fun a => h (g a))

lemma Readable.map₂ {f : Ω → α} {g : Ω → β} (hf : Readable f) (hg : Readable g)
    (k : α → β → γ) : Readable (fun ω => k (f ω) (g ω)) := by
  intro P h
  exact hf (fun ω a => P ω (k a (g ω))) fun a => hg (fun ω b => P ω (k a b)) fun b => h _

/-- Code 0 denotes absence. Code k + 1 denotes a reward of k quarters. -/
def code (R : ℕ → Prop) : ℕ :=
  pick (fun k => R k ∧ ∀ j, R j → j ≤ k) Nat.succ 0

def decode : ℕ → WithBot ℝ
  | 0 => ⊥
  | k+1 => ↑((k : ℝ) / 4)

lemma read_peak {R : Ω → ℕ → Prop} (hr : ∀ k, MeasurableSet {ω | R ω k}) :
    Readable fun ω => decode (code (R ω)) := by
  have hm : Measurable (fun ω => code (R ω)) := by
    unfold code
    exact measurable_pick (fun k => (hr k).inter
      (test_forall fun j => test_imp (hr j) (test_const (j ≤ k)))) (fun _ => measurable_const)
      measurable_const
  intro P h
  have eq : {ω | P ω (decode (code (R ω)))} =
      {ω | ∃ k, code (R ω) = k ∧ P ω (decode k)} := by
    ext ω
    simp
  rw [eq]
  have hk (k : ℕ) : MeasurableSet {ω | code (R ω) = k} := hm (measurableSet_singleton k)
  exact test_exists fun k => (hk k).inter (h (decode k))

lemma peak_bot {R : ℕ → Prop} (hr : ∀ k, ¬R k) : decode (code R) = ⊥ := by
  have h : code R = 0 := pick_default (p := fun i => R i ∧ ∀ j, R j → j ≤ i)
    Nat.succ 0 fun i hi => hr i hi.1
  rw [h,decode]

lemma peak_eq {R : ℕ → Prop} {k : ℕ} (hr : R k) (hu : ∀ j, R j → j ≤ k) :
    decode (code R) = ↑((k : ℝ) / 4) := by
  have h : code R = k.succ :=
    pick_eq (p := fun i => R i ∧ ∀ j, R j → j ≤ i) (i := k) Nat.succ 0
      ⟨⟨hr,hu⟩,fun j hj => le_antisymm (hu j hj.1) (hj.2 k hr)⟩
  rw [h,decode]

def reaches (n : Counts) (T s t : Time) (x y : ℤ) (k : ℕ) : Prop :=
  ∃ cs : List ℤ, trace n T s cs y (Ioc s t) x ∧ reward (3/4) cs = (k : ℝ) / 4

lemma reaches_meas {N : Ω → Counts} {s t : Ω → Time}
    (hN : Measurable N) (hs : Measurable s) (ht : Measurable t)
    (T : Time) (x y : ℤ) (k : ℕ) :
    MeasurableSet {ω | reaches (N ω) T (s ω) (t ω) x y k} := by
  unfold reaches
  refine test_exists fun cs =>
    (trace_meas hN hs T cs y x (fun ω => Ioc (s ω) (t ω)) ?_).inter (test_const _)
  intro p
  exact (measurableSet_lt hs (stamp_measurable hN T p)).inter
    (measurableSet_le (stamp_measurable hN T p) ht)

variable {n : Counts} {T s t : Time} {x y : ℤ} {k : ℕ}

lemma reaches_iff (hn : regular n) (ht : t ≤ T) :
    reaches n T s t x y k ↔
      ∃ cs, moves (3/4) n full s y (Ioc s t) cs x ((k : ℝ) / 4) := by
  refine exists_congr fun cs => and_congr ?_ eq_comm
  exact trace_iff (s := s) hn cs y x (w := Ioc s t) (T := T) fun _ hu => hu.2.trans ht

private lemma units_le {j k : ℕ} (h : (j : ℝ) / 4 ≤ (k : ℝ) / 4) : j ≤ k := by
  exact_mod_cast (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mp h

/-- Missing arrivals stay at bottom, including after any real offer. -/
lemma read_best_eq (hp : PathMaxima) (hn : good n) (hst : s ≤ t) (ht : t ≤ T) (x y : ℤ) :
    decode (code (reaches n T s t x y)) = best (3/4) n full s t x y := by
  have hx := ((((hp (3/4) (by constructor <;> norm_num)).2 n hn full).2 s t hst y).2.2.1 x)
  by_cases he : best (3/4) n full s t x y = ⊥
  · rw [he]
    apply peak_bot
    intro k hk
    have hk' : (k : ℝ) / 4 ∈ valuesAt (3/4) n full s t x y := (reaches_iff hn.1 ht).mp hk
    rw [hx.1.mp he] at hk'
    exact hk'
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp he
  have hg := (hx.2.1 v).mp hv.symm
  obtain ⟨cs,hcs⟩ := hg.1
  have eq : v = (quarterUnits cs : ℝ) / 4 := hcs.2.trans (reward_full cs)
  rw [← hv,eq]
  refine peak_eq (R := reaches n T s t x y) (k := quarterUnits cs) ?_ ?_
  · exact (reaches_iff hn.1 ht).mpr ⟨cs,hcs.1,(reward_full cs).symm⟩
  intro j hj
  have hu : (j : ℝ) / 4 ≤ v := hg.2 ((reaches_iff hn.1 ht).mp hj)
  exact units_le (hu.trans_eq eq)

lemma read_free_eq (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (ht : t ≤ T) (y : ℤ) :
    decode (code fun k => ∃ x, reaches n T 0 t x y k) = ↑(continuation n t y) := by
  have hg := (((hp (3/4) (by constructor <;> norm_num)).2 n hn full).2 0 t bot_le y).2.2.2 0
  obtain ⟨x,v,cs,hcs,he⟩ := hg.1
  have eq : run (3/4) n full 0 0 t y = (quarterUnits cs : ℝ) / 4 := by
    simpa only [Pi.zero_apply,zero_add,hcs.2,reward_full] using he
  rw [continuation_eq_run hs hn,eq]
  refine peak_eq (R := fun k => ∃ x, reaches n T 0 t x y k) (k := quarterUnits cs) ?_ ?_
  · exact ⟨x,(reaches_iff hn.1 ht).mpr ⟨cs,hcs.1,(reward_full cs).symm⟩⟩
  rintro j ⟨x',hx'⟩
  obtain ⟨w,hw⟩ := (reaches_iff hn.1 ht).mp hx'
  have hu : (j : ℝ) / 4 ≤ run (3/4) n full 0 0 t y :=
    hg.2 ⟨x',(j : ℝ) / 4,w,hw,by simp⟩
  exact units_le (hu.trans_eq eq)

end TetrominoDeposition.Sh.Upright.IntegerContacts.Reader
