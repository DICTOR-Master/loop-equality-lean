module

public import Mathlib
public import LoopEquality.Weighted

@[expose] public section

/-!
# One cycle from two matchings

Two different matchings of four points close into one cycle; a matching with itself does not.

With Claude (Anthropic).
-/

namespace LoopEqualityProof

theorem oneCycle_two {a b c d : ℤ × ℤ} :
    OneCycleRel {a, b, c, d} (pr2 a b ∪ pr2 c d) (pr2 a c ∪ pr2 b d) := by
  intro Q hQ hne hM hN
  obtain ⟨x, hx⟩ := hne
  have mem : ∀ y ∈ ({a, b, c, d} : Finset (ℤ × ℤ)), y ∈ Q → ∀ z ∈ ({a, b, c, d} : Finset (ℤ × ℤ)),
      ((y, z) ∈ pr2 a b ∪ pr2 c d ∨ (y, z) ∈ pr2 a c ∪ pr2 b d) → z ∈ Q := by
    rintro y - hy z hz (h | h)
    · exact hM y hy z hz h
    · exact hN y hy z hz h
  have P : ∀ y z, y ∈ Q → ((y, z) ∈ pr2 a b ∪ pr2 c d ∨ (y, z) ∈ pr2 a c ∪ pr2 b d) → z ∈ Q := by
    intro y z hy h
    have hyS := hQ hy
    have hzS : z ∈ ({a, b, c, d} : Finset (ℤ × ℤ)) := by
      rcases h with h | h <;> simp only [pr2, Finset.mem_union, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton] at h <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto
    exact mem y hyS hy z hzS h
  have step : ∀ y z, y ∈ Q → (y, z) ∈ pr2 a b ∪ pr2 c d ∨ (y, z) ∈ pr2 a c ∪ pr2 b d → z ∈ Q := P
  have hS := hQ hx
  apply Finset.Subset.antisymm hQ
  -- from any point reach a, then everything
  have ha : a ∈ Q := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact hx
    · exact step _ _ hx (Or.inl (by simp [pr2]))
    · exact step _ _ hx (Or.inr (by simp [pr2]))
    · have hb : b ∈ Q := step _ _ hx (Or.inr (by simp [pr2]))
      exact step _ _ hb (Or.inl (by simp [pr2]))
  have hb : b ∈ Q := step _ _ ha (Or.inl (by simp [pr2]))
  have hc : c ∈ Q := step _ _ ha (Or.inr (by simp [pr2]))
  have hd : d ∈ Q := step _ _ hb (Or.inr (by simp [pr2]))
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> assumption

theorem oneCycle_symm {P : Finset (ℤ × ℤ)} {M N : Finset ((ℤ × ℤ) × (ℤ × ℤ))} (h : OneCycleRel P M N) :
    OneCycleRel P N M := fun Q hQ hne h1 h2 => h Q hQ hne h2 h1

theorem not_oneCycle_self {a b c d : ℤ × ℤ} (hD : Dist4 a b c d) :
    ¬ OneCycleRel {a, b, c, d} (pr2 a b ∪ pr2 c d) (pr2 a b ∪ pr2 c d) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hD
  intro h
  have := h {a, b} (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto) ⟨a, by simp⟩
    (by intro p hp q _ hpq
        simp only [pr2, Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hp hpq ⊢
        rcases hpq with ⟨-, h⟩ | ⟨h1, -⟩
        · exact h
        · rcases h1 with rfl | rfl <;> rcases hp with h | h <;> simp_all)
    (by intro p hp q _ hpq
        simp only [pr2, Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hp hpq ⊢
        rcases hpq with ⟨-, h⟩ | ⟨h1, -⟩
        · exact h
        · rcases h1 with rfl | rfl <;> rcases hp with h | h <;> simp_all)
  have hc : c ∈ ({a, b} : Finset (ℤ × ℤ)) := this ▸ (by simp : c ∈ ({a, b, c, d} : Finset (ℤ × ℤ)))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with h | h
  · exact hac h.symm
  · exact hbc h.symm

end LoopEqualityProof
