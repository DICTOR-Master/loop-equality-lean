module

public import Mathlib
public import LoopEquality.Sixteen
public import LoopEquality.Counts

@[expose] public section

/-!
# The (6, 6) terms over the three matchings

For a crossing set `{p₁, p₂, p₃, p₄}`, the root and far pairings that carry linkages are among the three matchings,
so the sum over all pairing relations in `G16` is a sum over pairs of matchings.

With Claude (Anthropic).
-/

namespace LoopEqualityProof

open Classical

def Mt (p₁ p₂ p₃ p₄ : ℤ × ℤ) : Finset (Finset ((ℤ × ℤ) × (ℤ × ℤ))) :=
  {pr2 p₁ p₂ ∪ pr2 p₃ p₄, pr2 p₁ p₃ ∪ pr2 p₂ p₄, pr2 p₁ p₄ ∪ pr2 p₂ p₃}

def Dist4 (p₁ p₂ p₃ p₄ : ℤ × ℤ) : Prop :=
  p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄

theorem pr2_congr {a b c d : ℤ × ℤ} (h : ({a, b} : Finset (ℤ × ℤ)) = {c, d}) : pr2 a b = pr2 c d := by
  unfold pr2; rw [h]

theorem pr2_comm (a b : ℤ × ℤ) : pr2 a b = pr2 b a := pr2_congr (Finset.pair_comm a b)

/-- A split `{p₁, b} | {c, d}` of `{p₁, p₂, p₃, p₄}` is one of the three matchings. -/
theorem split_mem_Mt {p₁ p₂ p₃ p₄ b c d : ℤ × ℤ} (hD : Dist4 p₁ p₂ p₃ p₄)
    (hS : ({p₁, p₂, p₃, p₄} : Finset (ℤ × ℤ)) = {p₁, b, c, d})
    (hdis : ∀ p ∈ ({p₁, b} : Finset (ℤ × ℤ)), ∀ q ∈ ({c, d} : Finset (ℤ × ℤ)), p ≠ q) (hb : p₁ ≠ b) :
    pr2 p₁ b ∪ pr2 c d ∈ Mt p₁ p₂ p₃ p₄ := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hD
  have mS : ∀ x, x ∈ ({p₁, p₂, p₃, p₄} : Finset (ℤ × ℤ)) ↔ (x = p₁ ∨ x = b ∨ x = c ∨ x = d) := fun x => by
    rw [hS]; simp
  have hc1 : c ≠ p₁ := fun h => hdis p₁ (by simp) c (by simp) h.symm
  have hd1 : d ≠ p₁ := fun h => hdis p₁ (by simp) d (by simp) h.symm
  have hcb : c ≠ b := fun h => hdis b (by simp) c (by simp) h.symm
  have hdb : d ≠ b := fun h => hdis b (by simp) d (by simp) h.symm
  have rest : ∀ x, (x = c ∨ x = d) ↔ (x ∈ ({p₁, p₂, p₃, p₄} : Finset (ℤ × ℤ)) ∧ x ≠ p₁ ∧ x ≠ b) := fun x => by
    rw [mS]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨by tauto, hc1, hcb⟩
      · exact ⟨by tauto, hd1, hdb⟩
    · rintro ⟨h, h1, h2⟩; tauto
  have hbS : b ∈ ({p₁, p₂, p₃, p₄} : Finset (ℤ × ℤ)) := (mS b).mpr (by tauto)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hbS
  unfold Mt
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hbS with rfl | rfl | rfl | rfl
  · exact absurd rfl hb
  · left; congr 1; apply pr2_congr; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [rest]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h | h | h, h1, h2⟩ <;> first | exact absurd h h1 | exact absurd h h2 | tauto
    · rintro (rfl | rfl) <;> refine ⟨by tauto, ?_, ?_⟩ <;> intro h <;> simp_all
  · right; left; congr 1; apply pr2_congr; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [rest]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h | h | h, h1, h2⟩ <;> first | exact absurd h h1 | exact absurd h h2 | tauto
    · rintro (rfl | rfl) <;> refine ⟨by tauto, ?_, ?_⟩ <;> intro h <;> simp_all
  · right; right; congr 1; apply pr2_congr; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [rest]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h | h | h, h1, h2⟩ <;> first | exact absurd h h1 | exact absurd h h2 | tauto
    · rintro (rfl | rfl) <;> refine ⟨by tauto, ?_, ?_⟩ <;> intro h <;> simp_all

end LoopEqualityProof
