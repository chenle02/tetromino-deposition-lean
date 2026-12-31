/-
Le Chen. Count gains over all boxes before restricting to a good event. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Visit
public import TetrominoDeposition.Shells.Diameter.Tally
public import TetrominoDeposition.Shells.Diameter.Bad
public import TetrominoDeposition.Shells.Diameter.TrialTail
public import TetrominoDeposition.Shells.Diameter.SeeBridge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

universe u

namespace Frame

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {f : Price} {floor : Option ℝ} {i : ℕ × ℤ} {j : ℤ}
  {E V Y : Set AxisZ} {p d t₀ : ℝ} {N : ℕ}

def deviation (F : Frame) (N : ℕ) (t : ℝ) : ℝ :=
  N * Real.exp (-(t^2/(2*N^2*F.size)))

lemma finite_bound (hF : F.Ready) (htest : Tests D F d p)
    (hd : 2*d*F.W ≤ F.R) (hp : 0 < p) (hN : 0 < N) (hsep : 2*d < (N:ℝ))
    {n : ℕ} (l : Layout n) (r : Fin n → ℝ) (floor : Option ℝ)
    (hstart : ∀ X q y, Scores (slab F.a F.T X) (l.price r) q y →
      |(q.start:ℝ)| + F.L*F.S.W F.T ≤ (F.G-1)*F.W)
    {t : ℝ} (ht : 0 < t) :
    let b := D.law.real (bad D F (l.price r))
    D.law.real {ω | F.failure l r floor (D.read ω)} ≤
      b + (t*(10 + (F.boxes.card:ℝ)*b) +
        (F.boxes.card:ℝ)*F.tests.card*F.deviation N t)/(p*F.m/2) := by
  have hy (j : ℤ) : ∃ Y, Reads (F.leads (l.price r) floor j) Y := sees_leads
  have hv (j : ℤ) (i : ℕ × ℤ) : ∃ V, Reads (F.bridge (l.price r) floor j i) V := sees_bridge
  choose Y hY using hy
  choose V hV using hv
  choose E hE hlocal hin hprob using htest
  refine D.tally F.tests F.boxes Y V E _ _ hF.one hp ht (fun j _ => (hY j).1)
    (fun j _ i _ => (hV j i).1) (fun j _ i _ => (hE j i).1) ?_ ?_ ?_ ?_
  · exact fun j _ i hi => Ready.compare D hF hd hi (hY j) (hV j i) (hE j i)
      (hlocal j i) (hin j i) (hprob j i)
  · exact fun j _ => Ready.trial_tail D hF hN hsep j (E j) (fun i => (hE j i).1)
      (hlocal j) ht
  · filter_upwards [D.support] with ω hω hb
    obtain ⟨L,hl,hh⟩ := lead_visits hF hω.2 (good D hb).1 floor
    exact ⟨L,hl,fun j hj hy' => hh _ hj (((hY j).2 _ hω.1).mp hy')⟩
  · filter_upwards [D.support] with ω hω hb he
    obtain ⟨hc,hu⟩ := good D hb
    obtain ⟨j,hj,hn,L,hl,hm,hh⟩ :=
      fail_visits hF (D.cut _ hω.1) hu hc (hstart _) he
    exact ⟨j,hj,mt ((hY j).2 _ hω.1).mp hn,L,hl,hm,
      fun i hi => ((hV j i).2 _ hω.1).mpr (hh _ hi)⟩

end Frame

end TetrominoDeposition.Shells.Diameter
