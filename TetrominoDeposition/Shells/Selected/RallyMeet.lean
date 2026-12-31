/-
Le Chen. Meet on both sides of the central layer. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.RallyIdentity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Rally

variable {X : AxisZ} {T h b : ℝ} {m n : ℕ}
  {site : Fin m → ℤ} {r : Fin m → ℝ} {p q : History}

def Twice (T : ℝ) (p q : History) : Prop :=
  ∃ a b, p.MeetsAt q none a ∧ p.MeetsAt q none b ∧ before (0.40*T) ≤ a ∧
    centre T ∈ Icc a b ∧ b ≤ after (0.49*T)

lemma twice (hT : 0 < T) (hh : h ≤ 0.02*T) (hm : MeetsOften T h b site r X)
    (hp : Contender (slab 0 T X) (Free site r) b p) (hq : Chosen T site r true X q) :
    Twice T p q := by
  have he := hm p hp true q hq
  obtain ⟨a,⟨ha,ha'⟩,hpq⟩ :=
    he (0.40*T) (0.42*T) (by linarith) (by linarith) (by linarith)
  obtain ⟨d,⟨hd,hd'⟩,hpq'⟩ :=
    he (0.47*T) (0.49*T) (by linarith) (by linarith) (by linarith)
  have h₁ : time a < 0.45*T := by linarith
  have h₂ : 0.45*T < time d := by linarith
  exact ⟨a,d,hpq,hpq',Prod.Lex.le_iff.mpr (.inl ha),⟨Prod.Lex.le_iff.mpr (.inl h₁),
    Prod.Lex.le_iff.mpr (.inl h₂)⟩,Prod.Lex.le_iff.mpr (.inl hd')⟩

lemma twice_route (hcut : Cutting X) (hT : 0 < T) (hp : slab 0 T X p)
    (hq : Chosen T site r true X q) (ht : Twice T p q) :
    Reroute T X p (q.site (centre T)) := by
  obtain ⟨_,_,ha,hb,hl,hc,hr⟩ := ht
  have hu : 0.49*T < T := by linarith
  exact route hcut hp hq ha hb hl hc hr (Prod.Lex.le_iff.mpr (.inl hu))

lemma twice_chosen {other : Fin n → ℤ} {s : Fin n → ℝ}
    (hcut : Cutting X) (hplan : Planarity X) (hT : 0 < T)
    (hp : Chosen T other s true X p) (hq : Chosen T site r true X q) (ht : Twice T p q) :
    p.site (centre T) = q.site (centre T) := by
  obtain ⟨a,_,ha,_,_,hc,_⟩ := ht
  have he := ((hplan (before 0) (after (0+T))).2 true
    (fun x u => ∃ i, other i = x ∧ s i = u) (fun _ => ↑(0:ℝ))).2
    (fun x u => ∃ i, site i = x ∧ r i = u) p q hp hq a ha
  rw [zero_add] at he
  have hp' := whole.mp (chosen_slab hp)
  have hq' := whole.mp (chosen_slab hq)
  obtain ⟨hu,hv⟩ := interval hp' ha.1
  exact same_site hcut hp'.1 hq'.1 ha.1.1 (end_layer hp') (within hp' hu hv le_rfl)
    (within hq' hu hv le_rfl) he ⟨hc.1,(centre_inside hT).2⟩

end Rally

end TetrominoDeposition.Shells.Selected
