/-
Le Chen. One countable family suffices for all common-layer comparisons. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.ReadProbe

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

variable {X : AxisZ} {a c : Layer} {p q : History}

private lemma probe_steps (l : List Decision) (ha : a ≤ c)
    (h : ∀ d ∈ l, d.post ≤ c → d.post ≤ a) :
    l.takeWhile (fun d => decide (d.post ≤ a)) =
      l.takeWhile (fun d => decide (d.post ≤ c)) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    by_cases he : d.post ≤ c
    · have hd := h d (List.mem_cons_self) he
      have hh := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
      simp [List.takeWhile,he,hd,hh]
    · have hd : ¬ d.post ≤ a := fun h => he (h.trans ha)
      simp [List.takeWhile,he,hd]

private lemma probe_site (p : History) (ha : a ≤ c)
    (h : ∀ d ∈ p.steps, d.post ≤ c → d.post ≤ a) : p.site a = p.site c := by
  rw [History.site,History.site,probe_steps _ ha h]

private lemma probe_post (hX : RegularAxis X) (hp : p.Valid X none)
    (a b : Layer) (d : Decision) (hd : d ∈ p.steps) :
    ∃ j, IsLayer none (probe a b j X) ∧ probe a b j X = d.post := by
  obtain ⟨_,_,_,_,hr⟩ := hp.2.2.2.2.1 d hd
  rcases hr with ⟨t,e,ht,_,he,_⟩|⟨_,h,_⟩|⟨_,h,_⟩
  · obtain ⟨j,hj⟩ := (probe_launch hX ht a b).2
    exact ⟨j,by rw [hj]; exact .inr (.inl rfl),hj.trans he.symm⟩
  · cases h
  · cases h

lemma probe_pair (hX : RegularAxis X) (hp : p.Valid X none) (hq : q.Valid X none)
    (ha : IsLayer none a) (hac : a ≤ c) (b : Layer) :
    ∃ j, IsLayer none (probe a b j X) ∧ a ≤ probe a b j X ∧ probe a b j X ≤ c ∧
      p.site (probe a b j X) = p.site c ∧ q.site (probe a b j X) = q.site c := by
  let L := p.steps ++ q.steps
  let F := insert a (((L.map Decision.post).toFinset).filter (· ≤ c))
  have hm : a ∈ F := Finset.mem_insert_self _ _
  let r := F.max' ⟨a,hm⟩
  have he : r ≤ c ∧ ∃ j, IsLayer none (probe a b j X) ∧ probe a b j X = r := by
    rcases Finset.mem_insert.mp (F.max'_mem ⟨a,hm⟩) with hr|hr
    · exact ⟨hr.trans_le hac,.inl false,ha,hr.symm⟩
    obtain ⟨hl,hc⟩ := Finset.mem_filter.mp hr
    obtain ⟨d,hd,hd'⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
    refine ⟨hc,?_⟩
    rw [show r = d.post from hd'.symm]
    exact (List.mem_append.mp hd).elim (probe_post hX hp a b d) (probe_post hX hq a b d)
  have hd (d : Decision) (h : d ∈ L) (hc : d.post ≤ c) : d.post ≤ r :=
    F.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,h,rfl⟩),hc⟩))
  obtain ⟨hc,j,hj,hj'⟩ := he
  refine ⟨j,hj,?_⟩
  rw [hj']
  exact ⟨F.le_max' _ hm,hc,probe_site p hc (fun d h => hd d (List.mem_append.mpr (.inl h))),
    probe_site q hc (fun d h => hd d (List.mem_append.mpr (.inr h)))⟩

end TetrominoDeposition.Shells.Diameter
