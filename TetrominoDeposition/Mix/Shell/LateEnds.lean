/-
Le Chen. L:mix-shell, paths that end in the layer just after a time -s, with s > 0. Such a
path reads the launches at -s too, which is the last piece of `Ring.Box.segment`. One launch
moves a path by at most one site, so a short time with no launch near the path separates the
launch at -s from the later ones. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.Ends
import TetrominoDeposition.Cell.Rule
import TetrominoDeposition.Shells.Diameter.SpliceCut
import TetrominoDeposition.Shells.Diameter.SpliceStay
import TetrominoDeposition.Shells.Variables.PathCost
import TetrominoDeposition.Shells.Variables.Stay

@[expose] public section
noncomputable section

open Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Shell

open Graphical (Counts Time good regular Route)
open Cell (AxisZ Bits storeField fieldOf)
open Shells (History Layer Endpoints Launch RegularAxis Cutting IsLayer time)
open Ring.Confined (traceLine)

variable {n : Counts} {b : Bits} {Y : AxisZ} {s t u : Time} {p : History} {x y z q : ℤ}
  {V : Set ℤ} {w : Set Time} {a : Layer}

/-- No launch at the sites z - 1, z, z + 1 strictly between u and s. -/
def Clear (n : Counts) (u s : Time) (z : ℤ) : Prop :=
  ∀ i ∈ Finset.Icc (z-1) (z+1), ∀ r, u < r → r < s → ¬ Graphical.ring n i r

lemma step_near {z i c : ℤ} {v : Time} {g : Graphical.Mark}
    (fire : Graphical.fires n (Cell.marks b) i v g) (hit : z - i ∈ Graphical.footprint g)
    (read : c ∈ Graphical.readers g) : z = i ∧ i + c ∈ Finset.Icc (z-1) (z+1) := by
  obtain ⟨-, rfl⟩ := fire
  unfold Cell.marks at hit read
  rw [(Cell.cell_data _).1, Finset.mem_singleton] at hit
  rw [(Cell.cell_data _).2.1] at read
  have : c = -1 ∨ c = 0 ∨ c = 1 := by
    split at read <;> simp at read <;> omega
  refine ⟨by omega, Finset.mem_Icc.2 ?_⟩
  omega

/-- The launches at the time s alone, read as a window that starts a little earlier. -/
lemma instant_iff {z y q : ℤ} (hus : u < s) (hc : Clear n u s z) :
    (∃ V, traceLine n b s {s} z y q V) ↔ ∃ V, traceLine n b u (Ioc u s) z y q V := by
  have hz : z ∈ Finset.Icc (z-1) (z+1) := by simp
  constructor
  · rintro ⟨V, cs, h, -⟩
    cases h with
    | stop no =>
      refine ⟨_, [], .stop fun r hr hk => ?_, rfl⟩
      rcases hr.2.lt_or_eq with h | rfl
      · exact hc z hz r hr.1 h (Cell.cover_iff.1 hk)
      · exact no _ rfl hk
    | step hu fire hit last read tail =>
      cases mem_singleton_iff.1 hu
      have near := (step_near fire hit read).2
      cases tail with
      | stop _ =>
        exact ⟨_, _, .step ⟨hus, le_rfl⟩ fire hit (fun v hv _ => hv.2) read
          (.stop fun r hr hk => hc _ near r hr.1 hr.2 (Cell.cover_iff.1 hk)), rfl⟩
      | step hu' => exact absurd (hu'.1.trans hu'.2) (lt_irrefl _)
  · rintro ⟨V, cs, h, -⟩
    cases h with
    | stop no =>
      refine ⟨_, [], .stop fun r hr hk => ?_, rfl⟩
      cases mem_singleton_iff.1 hr
      exact no _ ⟨hus, le_rfl⟩ hk
    | @step _ _ v _ _ _ _ _ _ hu fire hit last read tail =>
      obtain ⟨rfl, near⟩ := step_near fire hit read
      have hv : v = s := hu.2.eq_of_not_lt fun h => hc _ hz v hu.1 h fire.1
      subst hv
      cases tail with
      | stop _ =>
        exact ⟨_, _, .step rfl fire hit (fun r hr _ => (mem_singleton_iff.1 hr).le) read
          (.stop fun r hr _ => absurd (hr.1.trans hr.2) (lt_irrefl _)), rfl⟩
      | step hu' fire' hit' _ read' =>
        obtain ⟨e, -⟩ := step_near fire' hit' read'
        exact (hc _ near _ hu'.1 hu'.2 (e ▸ fire'.1)).elim

lemma instant_near (h : traceLine n b s {s} z y q V) : y ∈ Finset.Icc (z-1) (z+1) := by
  obtain ⟨cs, h, -⟩ := h
  cases h with
  | stop _ => simp
  | step hu fire hit last read tail =>
    cases mem_singleton_iff.1 hu
    cases tail with
    | stop _ => exact (step_near fire hit read).2
    | step hu' => exact absurd (hu'.1.trans hu'.2) (lt_irrefl _)

/-- A path from just after -s to just before -u takes no step if its first site is clear. -/
lemma still_of (hn : regular n) (hY : Y.2 = storeField (fieldOf n b))
    (hq : ∀ r, u < r → r < s → ¬ Graphical.ring n x r)
    (hp : Endpoints Y none (Shells.after (-(s:ℝ))) (Shells.before (-(u:ℝ))) x y p) :
    p.reward = 0 ∧ y = x := by
  obtain ⟨⟨v0, f0, l0⟩, s0, e0⟩ := hp
  have st := first_step (c := Shells.before (-(u:ℝ))) v0 fun r e hl h =>
    no_launch hn hY hq r e (s0 ▸ hl) (f0 ▸ h)
  have hz : p.steps = [] := List.eq_nil_iff_forall_not_mem.2 fun d hd =>
    (st d hd).not_ge (l0 ▸ (v0.2.2.2.2.1 d hd).2.1)
  refine ⟨by simp [History.reward, hz], ?_⟩
  rw [← e0, ← s0]
  change p.site p.last = p.start
  rw [l0]
  exact site_quiet st

/-- The launches at -s alone. -/
theorem instant_history (hr : RegularAxis Y) (hc : Cutting Y) (hn : good n)
    (hY : Y.2 = storeField (fieldOf n b)) (hs : 0 < s) :
    (∃ p, Endpoints Y none (Shells.before (-(s:ℝ))) (Shells.after (-(s:ℝ))) z y p ∧
      p.reward = q) ↔ ∃ V, traceLine n b s {s} z y q V := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨u, -, hus, hF⟩ := quiet_gap hn.1 (insert y (Finset.Icc (z-1) (z+1))) hs
    have hC : Clear n u s z := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hl := after_lt_before (neg_lt_neg (NNReal.coe_lt_coe.2 hus))
    obtain ⟨p₀, hp₀, -⟩ := Shells.Variables.stay hr (.inr (.inl rfl)) (.inl rfl) hl y 0
    have h0 := (still_of hn.1 hY (hF y (Finset.mem_insert_self _ _)) hp₀).1
    have hj := Shells.Variables.join_endpoints hc hp hp₀
    obtain ⟨V, h⟩ := history_trace hn hY hus.le hj
    rw [Shells.Diameter.splice_join_reward, h0, add_zero] at h
    exact (instant_iff hus hC).2 ⟨V, h⟩
  · rintro ⟨V, h⟩
    obtain ⟨u, -, hus, hC⟩ := quiet_gap hn.1 (Finset.Icc (z-1) (z+1)) hs
    have hl := after_lt_before (neg_lt_neg (NNReal.coe_lt_coe.2 hus))
    obtain ⟨W, k⟩ := (instant_iff hus hC).1 ⟨V, h⟩
    obtain ⟨p, ⟨⟨hp, h1, h2⟩, rfl, rfl⟩, rfl⟩ := trace_history hn hY hus.le k
    have hm := (Shells.Diameter.splice_before_lt_after (-(s:ℝ))).le
    have ha : IsLayer none (Shells.after (-(s:ℝ))) := .inr (.inl rfl)
    have l1 : p.first ≤ Shells.after (-(s:ℝ)) := h1 ▸ hm
    have l2 : Shells.after (-(s:ℝ)) ≤ p.last := h2 ▸ hl
    obtain ⟨a1, a2, a3⟩ := Shells.Diameter.splice_restrict hc hp hp.1 ha ⟨le_rfl, l1, l2⟩
    obtain ⟨b1, b2, b3⟩ := Shells.Diameter.splice_restrict hc hp ha hp.2.1 ⟨l1, l2, le_rfl⟩
    have hw := Shells.Diameter.splice_reward_cut hc hp ⟨ha, l1, l2⟩
    -- the first part is a path of the launches at s, so its end is near z
    have near : p.site (Shells.after (-(s:ℝ))) ∈ Finset.Icc (p.start-1) (p.start+1) := by
      obtain ⟨v, -, hvs, hG⟩ := quiet_gap hn.1
        (insert (p.site (Shells.after (-(s:ℝ)))) (Finset.Icc (p.start-1) (p.start+1))) hs
      have hl' := after_lt_before (neg_lt_neg (NNReal.coe_lt_coe.2 hvs))
      obtain ⟨p₀, hp₀, -⟩ := Shells.Variables.stay hr ha (.inl rfl) hl'
        (p.site (Shells.after (-(s:ℝ)))) 0
      have hj := Shells.Variables.join_endpoints hc 
        (p := p.restrict p.first (Shells.after (-(s:ℝ))))
        ⟨a1, a2.trans (Shells.Diameter.splice_start hc hp).symm, a3⟩ hp₀
      rw [h1] at hj
      obtain ⟨U, g⟩ := history_trace hn hY hvs.le hj
      obtain ⟨U, g⟩ := (instant_iff hvs fun i hi => hG i (Finset.mem_insert_of_mem hi)).2 ⟨U, g⟩
      exact instant_near g
    have hz := still_of hn.1 hY (hC _ near) (p := p.restrict (Shells.after (-(s:ℝ))) p.last)
      ⟨by rw [← h2]; exact b1, b2, b3⟩
    refine ⟨p.restrict p.first (Shells.after (-(s:ℝ))),
      ⟨?_, a2.trans (Shells.Diameter.splice_start hc hp).symm, ?_⟩, ?_⟩
    · rw [← h1]; exact a1
    · rw [a3, ← hz.2]
      rfl
    · rw [hw, hz.1, add_zero]

/-- **Paths that end just after -s.** The window w holds the launches between the two ends, apart
from those at s. -/
theorem end_after (hr : RegularAxis Y) (hc : Cutting Y) (hn : good n)
    (hY : Y.2 = storeField (fieldOf n b)) (hs : 0 < s)
    (hl : a ≤ Shells.before (-(s:ℝ))) (hw : w ⊆ Ioi s)
    (H : ∀ x y q, (∃ p, Endpoints Y none a (Shells.before (-(s:ℝ))) x y p ∧ p.reward = q) ↔
      ∃ V, traceLine n b s w x y q V) :
    (∃ p, Endpoints Y none a (Shells.after (-(s:ℝ))) x y p ∧ p.reward = q) ↔
      ∃ V, Ring.Box.segment n b s (insert s w) x y q V := by
  have e1 : insert s w ∩ Ioi s = w := by
    ext r
    simp only [mem_inter_iff, mem_insert_iff, mem_Ioi]
    exact ⟨fun h => h.1.resolve_left h.2.ne', fun h => ⟨.inr h, hw h⟩⟩
  have e2 : insert s w ∩ {s} = {s} := by
    ext r
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    exact ⟨And.right, fun h => ⟨.inl h, h⟩⟩
  have hb : IsLayer none (Shells.before (-(s:ℝ))) := .inl rfl
  have hm := (Shells.Diameter.splice_before_lt_after (-(s:ℝ))).le
  unfold Ring.Box.segment
  rw [e1, e2]
  constructor
  · rintro ⟨p, ⟨⟨hp, h1, h2⟩, rfl, rfl⟩, rfl⟩
    have l1 : p.first ≤ Shells.before (-(s:ℝ)) := h1 ▸ hl
    have l2 : Shells.before (-(s:ℝ)) ≤ p.last := h2 ▸ hm
    obtain ⟨a1, a2, a3⟩ := Shells.Diameter.splice_restrict hc hp hp.1 hb ⟨le_rfl, l1, l2⟩
    obtain ⟨b1, b2, b3⟩ := Shells.Diameter.splice_restrict hc hp hb hp.2.1 ⟨l1, l2, le_rfl⟩
    obtain ⟨U, g⟩ := (H p.start _ _).1 ⟨p.restrict p.first (Shells.before (-(s:ℝ))),
      ⟨by rw [← h1]; exact a1, a2.trans (Shells.Diameter.splice_start hc hp).symm, a3⟩, rfl⟩
    obtain ⟨W, k⟩ := (instant_history hr hc hn hY hs).1
      ⟨p.restrict (Shells.before (-(s:ℝ))) p.last, ⟨by rw [← h2]; exact b1, b2, b3⟩, rfl⟩
    exact ⟨_, _, _, _, U, W, g, k, Shells.Diameter.splice_reward_cut hc hp ⟨hb, l1, l2⟩, rfl⟩
  · rintro ⟨V, z, r, l, U, W, g, k, rfl, -⟩
    obtain ⟨p₁, h₁, rfl⟩ := (H _ _ _).2 ⟨U, g⟩
    obtain ⟨p₂, h₂, rfl⟩ := (instant_history hr hc hn hY hs).2 ⟨W, k⟩
    exact ⟨p₁.join p₂, Shells.Variables.join_endpoints hc h₁ h₂,
      Shells.Diameter.splice_join_reward _ _⟩

end TetrominoDeposition.Mix.Shell
