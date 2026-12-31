/-
Le Chen. Two consecutive zero-time decisions and an ordinary launch at equal times. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.PathCost
public import TetrominoDeposition.Cell.Rule

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
open scoped Classical
variable {X : AxisZ} {o : ZeroOption} {p : History}

lemma decision_bound {d : Decision} (h : d.Allowed) :
    |d.move| ≤ 1 ∧ 0 ≤ d.reward ∧ d.reward ≤ 1 := by
  unfold Decision.Allowed at h
  unfold Decision.reward
  cases he : d.tag with
  | none => simp [he] at h; simp [h]
  | some z =>
    rw [he] at h
    change d.move ∈ Graphical.readers (Cell.cell z.2) at h
    dsimp only
    rw [(Cell.cell_data z.2).2.2 _ h]
    rw [(Cell.cell_data z.2).2.1] at h
    simp only [abs_le]
    split at h <;> simp at h <;> split <;> omega

lemma list_bound {L : List Decision} (h : ∀ d ∈ L, d.Allowed) (x : ℤ) (k : ℕ) :
    |Cell.tracedSites (L.map Decision.move) x k - x| ≤ L.length ∧
    0 ≤ (L.map Decision.reward).sum ∧ (L.map Decision.reward).sum ≤ L.length := by
  induction L generalizing x k with
  | nil => simp [Cell.tracedSites]
  | cons a L ih =>
    have ha := decision_bound (h a (by simp))
    have hh := ih (fun d hd => h d (by simp [hd])) (x+a.move) (k-1)
    simp only [abs_le] at ha hh ⊢
    cases k <;> simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add,
      Nat.cast_one, Cell.tracedSites] <;> first | omega | (rw [Nat.add_sub_cancel] at hh; omega)

lemma instant_length (hp : p.Valid X o) (ht : time p.first = time p.last) :
    p.steps.length ≤ 2 := by
  let L := p.steps.map Decision.post
  have hl : L.Pairwise (· < ·) := List.pairwise_map.mpr hp.2.2.2.1
  have hn : L.Nodup := hl.imp fun h => ne_of_lt h
  let A : Finset Layer := {between,after (time p.first)}
  have hs : L.toFinset ⊆ A := by
    intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    obtain ⟨_,he,a,ha,hr⟩ := hp.2.2.2.2.1 d hd
    have hh : time p.first = time d.post := (time_mono (after_first hp hd).le).antisymm
      ((time_mono he).trans ht.ge)
    rw [show A = {between,after (time p.first)} from rfl,hh]
    rcases hr with ⟨t,e,_,_,eq,_⟩|⟨s,_,_,eq,_⟩|⟨i,_,_,eq,_⟩ <;> simp [eq]
  have hb := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hn,show L.length = p.steps.length from List.length_map _] at hb
  exact hb.trans ((Finset.card_insert_le _ _).trans (by simp))

lemma instant (hp : p.Valid X o) (ht : time p.first = time p.last) (v : ℝ) :
    |(p.finish:ℝ) - p.start| ≤ 2 ∧ |p.cost v| ≤ 2 := by
  have hh := instant_length hp ht
  have hz := list_bound (L := p.steps) (fun d hd => (hp.2.2.2.2.1 d hd).1)
    p.start (p.steps.takeWhile (fun d => decide (d.post ≤ p.last))).length
  have ha : |p.finish - p.start| ≤ 2 := hz.1.trans (by exact_mod_cast hh)
  have hr : |p.reward| ≤ 2 := by rw [abs_le]; unfold History.reward; omega
  rw [History.cost,History.duration,ht,sub_self,mul_zero,zero_sub,abs_neg]
  exact ⟨by exact_mod_cast ha,by exact_mod_cast hr⟩

end TetrominoDeposition.Shells.Variables
