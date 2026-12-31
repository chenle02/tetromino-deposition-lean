/-
Le Chen. Two optimal prefixes of opposite colours use disjoint launches. Book, Chapter 15. A
shared launch puts both prefixes at one site just after it, and then one of them could copy
the other.
-/
module

public import TetrominoDeposition.Cell.ContactStart
public import TetrominoDeposition.Cell.PowerDisjointConsumerTarget

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Cell.ContactColours

open Graphical IncrementSupply Competition DisjCert

variable {n : Counts} {B : Bits} {s t : Time}

lemma used_path {S : Finset Key} {y x q : ℤ} {b : Marks} {w : Set Time} {cs : List ℤ}
    (h : UsedKeys n b s S y w cs x q) : Route n b s y w cs x q := by
  induction h with
  | stop none => exact .stop none
  | step hu fire hit last read _ ih => exact .step hu fire hit last read ih

/-- A path is cut just after a launch it uses. -/
lemma key_split {S : Finset Key} {y x q : ℤ} {w : Set Time} {cs : List ℤ} (hw : w ⊆ Ioi s)
    (h : UsedKeys n (marks B) s S y w cs x q) {κ : Key} (hκ : κ ∈ S) :
    ∃ (u : Time) (q₁ q₂ : ℤ) (cs₁ cs₂ : List ℤ), s < u ∧ (∃ r ∈ w, u ≤ r) ∧
      ring n κ.1 u ∧
      κ.2 = leftLim (n κ.1) u ∧ Route n (marks B) u y (w ∩ Ioi u) cs₁ κ.1 q₁ ∧
      Route n (marks B) s κ.1 (Ioc s u) cs₂ x q₂ ∧ q = q₁ + q₂ := by
  induction h with
  | stop none => simp at hκ
  | @step x w u a g c cs y z S hu fire hit last read tail ih =>
    have hsu : s < u := hw hu
    rcases Finset.mem_insert.mp hκ with rfl | hS
    · have hg : g = cell (B (a, leftLim (n a) u)) := fire.2.symm
      have hxa : x = a := by
        rw [hg, (cell_data _).1] at hit
        simpa [sub_eq_zero] using hit
      subst hxa
      refine ⟨u, 0, _, [], c :: cs, hsu, ⟨u,hu,le_rfl⟩, fire.1, rfl,
        .stop fun v hv hc => (last v hv.1 hc).not_gt hv.2,
        .step ⟨hsu,le_rfl⟩ fire hit (fun v hv _ => hv.2) read (used_path tail),
        (zero_add _).symm⟩
    · obtain ⟨v,q₁,q₂,cs₁,cs₂,hsv,⟨r,hr',hvr⟩,hr,hk,h₁,h₂,rfl⟩ := ih (fun _ hv => hv.1) hS
      have hv : v ∈ Ioo s u := ⟨hsv,hvr.trans_lt hr'.2⟩
      have hs : Ioo s u ∩ Ioi v = Ioo v u := by
        ext r
        exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hv.1.trans h.1,h.2⟩,h.1⟩⟩
      rw [hs] at h₁
      exact ⟨v, _, q₂, c :: cs₁, cs₂, hsv, ⟨u,hu,hv.2.le⟩, hr, hk,
        .step ⟨hu,hv.2⟩ fire hit (fun r hr => last r hr.1) read h₁, h₂, (add_assoc _ _ _).symm⟩

lemma same_launch (hn : regular n) {a : ℤ} {u v : Time} (hu : ring n a u) (hv : ring n a v)
    (h : leftLim (n a) u = leftLim (n a) v) : u = v := by
  have key : ∀ {u v : Time}, ring n a u → leftLim (n a) u = leftLim (n a) v → ¬ u < v :=
    fun hu h huv => (hu.2.trans_le ((hn a).2.1.le_leftLim huv)).ne h
  exact le_antisymm (not_lt.mp (key hv h.symm)) (not_lt.mp (key hu h))

/-- The best prefixes to the two sides of the cut, one of each colour, have no
launch in common. -/
theorem colours_disjoint (hn : good n) (hst : s ≤ t) {y a : ℤ} (hy : 1 ≤ y) {p q : ℤ}
    {S₁ S₂ : Finset Key} {cs₁ cs₂ : List ℤ}
    (h₁ : UsedKeys n (marks B) s S₁ 0 (Ioc s t) cs₁ (cut n (marks B) t s y a) p)
    (h₂ : UsedKeys n (marks B) s S₂ y (Ioc s t) cs₂ (cut n (marks B) t s y a + 1) q)
    (o₁ : passage n (marks B) s t (cut n (marks B) t s y a) 0 = p)
    (o₂ : passage n (marks B) s t (cut n (marks B) t s y a + 1) y = q) :
    Disjoint S₁ S₂ := by
  rw [Finset.disjoint_left]
  intro κ m₁ m₂
  have hw : Ioc s t ⊆ Ioi s := fun _ hv => hv.1
  obtain ⟨u,p₁,p₂,_,_,hsu,⟨r,hr,hur⟩,r₁,e₁,g₁,g₂,rfl⟩ := key_split hw h₁ m₁
  obtain ⟨u',q₁,q₂,_,_,-,-,r₂,e₂,g₃,g₄,rfl⟩ := key_split hw h₂ m₂
  obtain rfl := same_launch hn.1 r₁ r₂ (e₁.symm.trans e₂)
  have hut : u ≤ t := hur.trans hr.2
  have hI : Ioc s t ∩ Ioi u = Ioc u t := by
    ext v
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hsu.trans h.1,h.2⟩,h.1⟩⟩
  rw [hI] at g₁ g₃
  -- each upper piece followed by the other lower piece
  have c₁ : ((q₁ + p₂ : ℤ) : WithBot ℤ) ≤
      passage n (marks B) s t (cut n (marks B) t s y a) y :=
    add_comm p₂ q₁ ▸ best_weight hn hst ⟨_, join_route hsu.le hut g₃ g₂⟩
  have c₂ : ((p₁ + q₂ : ℤ) : WithBot ℤ) ≤
      passage n (marks B) s t (cut n (marks B) t s y a + 1) 0 :=
    add_comm q₂ p₁ ▸ best_weight hn hst ⟨_, join_route hsu.le hut g₁ g₄⟩
  have hl := (ContactStart.cut_colours (B := B) (a := a) hn hst hy).1
  have d₁ := (add_le_add_left (ContactStart.lift_mono c₁) ((a:ℝ) : WithBot ℝ)).trans hl
  rw [left, o₁] at d₁
  change (((q₁ + p₂ : ℤ) : ℝ) : WithBot ℝ) + ((a:ℝ) : WithBot ℝ) ≤
    (((p₁ + p₂ : ℤ) : ℝ) : WithBot ℝ) at d₁
  -- then the site after the cut would be left
  have hk := left_half_line hn hst B y hy a
  have hne : ¬ isLeft n (marks B) t s y a (cut n (marks B) t s y a + 1) := fun h => by
    have := hk.2 h
    omega
  apply hne
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_of_gt ((WithBot.bot_lt_coe (p₁ + q₂)).trans_le c₂))
  have hle : p₁ + q₂ ≤ v := WithBot.coe_le_coe.mp (c₂.trans_eq hv.symm)
  refine Or.inl ⟨(v:ℝ), by rw [left, ← hv]; rfl, ?_⟩
  rw [right, o₂]
  change (((q₁ + q₂ : ℤ) : ℝ) : WithBot ℝ) + ((a:ℝ) : WithBot ℝ) ≤ ((v:ℝ) : WithBot ℝ)
  rw [← WithBot.coe_add, WithBot.coe_le_coe] at d₁ ⊢
  have : ((p₁ + q₂ : ℤ) : ℝ) ≤ v := by exact_mod_cast hle
  push_cast at *
  linarith

end TetrominoDeposition.Cell.ContactColours
