/-
Le Chen. Confinement of paths with arbitrary faces in the slab. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Affected
public import TetrominoDeposition.Shells.LineInput.Peel

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Contacts

open Graphical Shells
open Anchor (pre post path)
open AnchorTest (band inside)
open CuttingPlanarity (past site_delta)

variable {n : Counts} {s ℓ : Time} {a b : Layer} {k : ℕ} {i : ℤ} {w : ℝ}
  {p : History}

/-- Each recorded action, including a stay, spends one step of depth.
After the first decision the next upper time is strictly excluded. -/
private lemma steps_chain (hn : regular n) (hquiet : ∀ z, ¬ ring n z s)
    {ds : List Decision} {W : Set Time} (hb : b ≤ post s)
    (hw : ∀ r, s < r → a ≤ pre r → r ∈ W)
    (hv : ds ∈ LineInput.paths (Anchor.axis n) none a b i) (hl : k ≤ ds.length) :
    chain n s k i W := by
  induction k generalizing a i ds W with
  | zero => trivial
  | succ k ih =>
    cases ds with
    | nil => simp at hl
    | cons d ds =>
      obtain ⟨hm,hd,x,hx,hreq⟩ := LineInput.head_mem hv
      obtain ⟨r,hr,rfl,he,_⟩ :=
        (Anchor.required hn (hd.trans (hb.trans (Anchor.post_zero s)))).mp hreq
      have hsr : s < r := by
        have h : -(r : ℝ) ≤ -(s : ℝ) :=
          Prod.Lex.monotone_fst _ _ (he.symm.le.trans (hd.trans hb))
        refine lt_of_le_of_ne (NNReal.coe_le_coe.mp (neg_le_neg_iff.mp h)) ?_
        rintro rfl
        exact hquiet i hr
      rw [chain]
      refine ⟨r,hw r hsr hx,0,by simp,by simpa using hr,d.move,?_,?_⟩
      · obtain ⟨lo,hi⟩ := LineInput.move_bound hm
        rw [Finset.mem_Icc]
        omega
      · rw [sub_zero]
        refine ih ?_ (LineInput.tail_mem hv) (Nat.le_of_succ_le_succ hl)
        intro t ht hpre
        exact ⟨ht,post_le_pre (he.symm.le.trans hpre)⟩

lemma steps_lt_depth (hn : good n) (hquiet : ∀ z, ¬ ring n z s)
    (hinside : inside s ℓ a b) (hpath : path n a b p)
    (hchain : ¬ chain n s k p.start (Ioc s (s+ℓ))) : p.steps.length < k := by
  have hv : p.steps ∈ LineInput.paths (Anchor.axis n) none a b p.start := by
    rw [← hpath.2.1, ← hpath.2.2]
    exact hpath.1
  refine lt_of_not_ge fun hl => hchain (steps_chain hn.1 hquiet hinside.2.2 ?_ hv hl)
  intro r hr hu
  have h : -((s+ℓ : Time) : ℝ) ≤ -(r : ℝ) :=
    Prod.Lex.monotone_fst _ _ (hinside.2.1.trans hu)
  exact ⟨hr,NNReal.coe_le_coe.mp (neg_le_neg_iff.mp h)⟩

private lemma delta_bound {ds : List Decision} (ha : ∀ d ∈ ds, d.Allowed) :
    |CuttingPlanarity.delta ds| ≤ (ds.length : ℤ) := by
  induction ds with
  | nil => simp [CuttingPlanarity.delta]
  | cons d ds ih =>
    obtain ⟨lo,hi⟩ := LineInput.move_bound (ha d List.mem_cons_self)
    have ht := ih (fun e he => ha e (List.mem_cons_of_mem _ he))
    simp only [CuttingPlanarity.delta, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one, abs_le] at ht ⊢
    omega

/-- The actual movement is at most one per decision. -/
lemma path_band_tight (hn : good n) (hquiet : ∀ z, ¬ ring n z s) (_hk : 1 ≤ k)
    (hinside : inside s ℓ a b) (hpath : path n a b p) (hstart : p.start ∈ band i w)
    (hchain : ¬ chain n s k p.start (Ioc s (s+ℓ))) :
    ∀ c ∈ Icc a b, p.site c ∈ band i (w+k) := by
  have hlen := steps_lt_depth hn hquiet hinside hpath hchain
  intro c _
  have hd : |p.site c - p.start| ≤ (k : ℤ) := by
    rw [site_delta hpath.1.2.2.2.1, add_sub_cancel_left]
    refine (delta_bound (ds := past p.steps c) (fun d h => (hpath.1.2.2.2.2.1 d (List.mem_filter.mp h).1).1)).trans ?_
    have hl : (past p.steps c).length ≤ p.steps.length := List.length_filter_le _ _
    omega
  have hd' : |(p.site c : ℝ) - p.start| ≤ k := by exact_mod_cast hd
  change |(p.site c : ℝ) - i| ≤ w + k
  rw [add_comm w]
  exact (abs_sub_le _ (p.start : ℝ) _).trans (add_le_add hd' hstart)

/-- The larger band matches the strip in Cell.Slab.deep_local. -/
lemma path_band (hn : good n) (hquiet : ∀ z, ¬ ring n z s) (hk : 1 ≤ k)
    (hinside : inside s ℓ a b) (hpath : path n a b p) (hstart : p.start ∈ band i w)
    (hchain : ¬ chain n s k p.start (Ioc s (s+ℓ))) :
    ∀ c ∈ Icc a b, p.site c ∈ band i (w + 4*k) := by
  intro c hc
  have ht : |(p.site c : ℝ) - i| ≤ w + k :=
    path_band_tight hn hquiet hk hinside hpath hstart hchain c hc
  change |(p.site c : ℝ) - i| ≤ w + 4*k
  exact ht.trans (by linarith only [show 0 ≤ (k : ℝ) by positivity])

end TetrominoDeposition.Sh.Contacts
