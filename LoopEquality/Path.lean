module

public import Mathlib
public import LoopEquality.Split
public import LoopEquality.Degree

@[expose] public section

/-!
# Arcs are simple paths

The edges of a simple path `a = x₀, x₁, …, xₙ = z` (`n ≥ 1`) form a linkage on `{a, z}` with `n` edges in which `a`
and `z` are joined; conversely every such linkage is the edge set of exactly one simple path from `a`.

With Claude (Anthropic).
-/

namespace LoopEqualityProof

open Classical

/-- The edges of a path given by its list of atoms. -/
def pathEdges : List Atom → Finset (Sym2 Atom)
  | a :: b :: t => insert s(a, b) (pathEdges (b :: t))
  | _ => ∅

theorem pathEdges_cons2 (a b : Atom) (t : List Atom) : pathEdges (a :: b :: t) = insert s(a, b) (pathEdges (b :: t)) := rfl

theorem atom_of_pathEdges : ∀ {l : List Atom} {e : Sym2 Atom}, e ∈ pathEdges l → ∀ w ∈ e, w ∈ l
  | [], e, he => by simp [pathEdges] at he
  | [_], e, he => by simp [pathEdges] at he
  | a :: b :: t, e, he => by
    intro w hw
    rw [pathEdges_cons2, Finset.mem_insert] at he
    rcases he with rfl | he
    · rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (atom_of_pathEdges he w hw)

theorem degS_pathEdges_out {l : List Atom} {w : Atom} (hw : w ∉ l) : degS (pathEdges l) w = 0 := by
  unfold degS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hwe; exact hw (atom_of_pathEdges he w hwe)

/-- **A simple path is an arc.** -/
theorem path_linkage : ∀ (t : List Atom) (a b : Atom), (a :: b :: t).Nodup →
    IsLinkageOn (pathEdges (a :: b :: t)) {a, (b :: t).getLast (List.cons_ne_nil _ _)} ∧
      (pathEdges (a :: b :: t)).card = t.length + 1 ∧
      Conn (pathEdges (a :: b :: t)) a ((b :: t).getLast (List.cons_ne_nil _ _))
  | [], a, b, hnd => by
    have hab : a ≠ b := by intro h; simp [h] at hnd
    have hE : pathEdges [a, b] = {s(a, b)} := by simp [pathEdges]
    simp only [List.getLast_singleton]
    rw [hE]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, by simp, ?_⟩
    · intro w hw
      unfold degS
      rw [Finset.card_eq_one]
      refine ⟨s(a, b), ?_⟩
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨h, -⟩; exact h
      · rintro rfl
        refine ⟨rfl, ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Sym2.mem_mk_left _ _
        · rw [Finset.mem_singleton.mp hw]; exact Sym2.mem_mk_right _ _
    · intro w hw; left
      unfold degS; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hwe
      rw [Finset.mem_singleton.mp he] at hwe
      rcases Sym2.mem_iff.mp hwe with rfl | rfl <;> simp at hw
    · intro G hG hne hcl
      obtain ⟨e, he⟩ := hne
      have he' := Finset.mem_singleton.mp (hG he)
      have : degS G a = 1 := by
        unfold degS; rw [Finset.card_eq_one]
        refine ⟨e, ?_⟩
        ext f; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hf, -⟩; rw [Finset.mem_singleton.mp (hG hf), he']
        · rintro rfl; exact ⟨he, by rw [he']; exact Sym2.mem_mk_left _ _⟩
      have h2 := hcl a; rw [this] at h2; exact (Nat.not_even_one) h2
    · intro e he; rw [Finset.mem_singleton.mp he]; exact Sym2.mk_isDiag_iff.not.mpr hab
    · exact Relation.ReflTransGen.single ⟨by simp, hab⟩
  | c :: t', a, b, hnd => by
    have hnd' : (b :: c :: t').Nodup := (List.nodup_cons.mp hnd).2
    have ha : a ∉ b :: c :: t' := (List.nodup_cons.mp hnd).1
    obtain ⟨hL, hcard, hconn⟩ := path_linkage t' b c hnd'
    set z := (c :: t').getLast (List.cons_ne_nil _ _) with hz
    have hlast : (b :: c :: t').getLast (List.cons_ne_nil _ _) = z := by rw [List.getLast_cons]
    rw [hlast]
    set L' := pathEdges (b :: c :: t')
    have hzmem : z ∈ c :: t' := List.getLast_mem _
    have hbz : b ≠ z := fun h => (List.nodup_cons.mp hnd').1 (h ▸ hzmem)
    have haz : a ≠ z := fun h => ha (List.mem_cons_of_mem _ (h ▸ hzmem))
    have hab : a ≠ b := fun h => ha (h ▸ List.mem_cons_self)
    have hnot : s(a, b) ∉ L' := fun h => ha (atom_of_pathEdges h a (Sym2.mem_mk_left _ _))
    have hdeg : ∀ w, degS (pathEdges (a :: b :: c :: t')) w = degS L' w + (if w ∈ s(a, b) then 1 else 0) :=
      fun w => by rw [pathEdges_cons2]; exact degS_insert L' hnot w
    have ha0 : degS L' a = 0 := degS_pathEdges_out ha
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro w hw
      rw [hdeg]
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rw [ha0, if_pos (Sym2.mem_mk_left _ _)]
      · rw [Finset.mem_singleton.mp hw, hL.1 z (by simp)]
        rw [if_neg]; intro hm
        rcases Sym2.mem_iff.mp hm with h | h
        · exact haz h.symm
        · exact hbz h.symm
    · intro w hw
      rw [hdeg]
      have hwa : w ≠ a := fun h => hw (by simp [h])
      have hwz : w ≠ z := fun h => hw (by simp [h])
      by_cases hwb : w = b
      · subst hwb
        rw [hL.1 w (by simp), if_pos (Sym2.mem_mk_right _ _)]; right; rfl
      · rw [if_neg (by intro hm; rcases Sym2.mem_iff.mp hm with h | h <;> contradiction), add_zero]
        exact hL.2.1 w (by simp [hwb, hwz])
    · intro G hG hne hcl
      have hGa : degS G a = 0 := by
        have h1 := degS_mono hG a
        rw [hdeg, ha0, if_pos (Sym2.mem_mk_left _ _)] at h1
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h | h
        · exact h
        · have := hcl a; rw [h] at this; exact absurd this Nat.not_even_one
      have hsub : G ⊆ L' := by
        intro e he
        rcases Finset.mem_insert.mp (hG he) with rfl | h
        · exact absurd hGa (degS_pos_of' he (Sym2.mem_mk_left a b)).ne'
        · exact h
      exact hL.2.2.1 G hsub hne hcl
    · intro e he
      rw [pathEdges_cons2] at he
      rcases Finset.mem_insert.mp he with rfl | h
      · exact Sym2.mk_isDiag_iff.not.mpr hab
      · exact hL.2.2.2 e h
    · rw [pathEdges_cons2, Finset.card_insert_of_notMem hnot, hcard]; simp
    · rw [pathEdges_cons2]
      exact Relation.ReflTransGen.head ⟨Finset.mem_insert_self _ _, hab⟩ (conn_mono (Finset.subset_insert _ _) hconn)

end LoopEqualityProof
