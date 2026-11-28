module

public import Mathlib
public import LoopEquality.Defs
public import LoopEquality.Twist
public import LoopEquality.Polygons
public import LoopEquality.TheoremA
public import LoopEquality.Linkage
public import LoopEquality.Parts
public import LoopEquality.Counting
public import LoopEquality.Finiteness
public import LoopEquality.TheoremB

@[expose] public section

/-!
# Pairings of linkages (Lean paper, Theorem B in #102's form, step 2a-2b)

* `pairR k R P`, `pairF k F P`: the pairs of crossing points joined by the root (far) linkage, as a finset of `P ×ˢ P`.
* `OneCycleRel P M M'`: no nonempty proper subset of `P` is closed under both relations; `singleCycle_iff`:
  `SingleCycle k P R F ↔ OneCycleRel P (pairR k R P) (pairF k F P)`.
* `linkage_near`: every atom of a linkage with ends `B` is joined to an end (so lies within reach of `B`).

With Claude (Anthropic).
-/

namespace LoopEqualityProof

open Classical

noncomputable def pairR (k : ℤ) (R : Finset (Sym2 Atom)) (P : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (P ×ˢ P).filter (fun pq => Conn R (loA k pq.1) (loA k pq.2))

noncomputable def pairF (k : ℤ) (F : Finset (Sym2 Atom)) (P : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (P ×ˢ P).filter (fun pq => Conn F (upA k pq.1) (upA k pq.2))

/-- No nonempty proper subset of `P` is closed under both relations. -/
def OneCycleRel (P : Finset (ℤ × ℤ)) (M M' : Finset ((ℤ × ℤ) × (ℤ × ℤ))) : Prop :=
  ∀ Q ⊆ P, Q.Nonempty → (∀ p ∈ Q, ∀ q ∈ P, (p, q) ∈ M → q ∈ Q) → (∀ p ∈ Q, ∀ q ∈ P, (p, q) ∈ M' → q ∈ Q) → Q = P

theorem singleCycle_iff (k : ℤ) (P : Finset (ℤ × ℤ)) (R F : Finset (Sym2 Atom)) :
    SingleCycle k P R F ↔ OneCycleRel P (pairR k R P) (pairF k F P) := by
  unfold SingleCycle OneCycleRel pairR pairF
  constructor
  · intro h Q hQ hne h1 h2
    apply h Q hQ hne
    · intro p hp q hq hc; exact h1 p hp q hq (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hQ hp, hq⟩, hc⟩)
    · intro p hp q hq hc; exact h2 p hp q hq (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hQ hp, hq⟩, hc⟩)
  · intro h Q hQ hne h1 h2
    apply h Q hQ hne
    · intro p hp q hq hm; exact h1 p hp q hq (Finset.mem_filter.mp hm).2
    · intro p hp q hq hm; exact h2 p hp q hq (Finset.mem_filter.mp hm).2

/-! ## Step 2c: counting pairs of linkages by their pairings and sizes -/

/-- Root linkages of `G σ` through `v` ending at `P`, with `r` edges and pairing `M`. -/
def RootSet (σ : ℤ → ZMod 3) (v : Atom) (k : ℤ) (P : Finset (ℤ × ℤ)) (M : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (r : ℕ) :
    Set (Finset (Sym2 Atom)) :=
  {R | RootL σ k P R ∧ 0 < degS R v ∧ R.card = r ∧ pairR k R P = M}

/-- Far linkages of `G σ` ending at `Q`, with `s` edges and pairing `N`. -/
def FarSet (σ : ℤ → ZMod 3) (k : ℤ) (Q : Finset (ℤ × ℤ)) (N : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (s : ℕ) :
    Set (Finset (Sym2 Atom)) :=
  {F | FarL σ k Q F ∧ F.card = s ∧ pairF k F Q = N}

/-- Pairs (root linkage through `v` ending at `P`, far linkage ending at `Q`) with `l` edges in all (counting
`|P|` vertical bonds) whose pairings satisfy `C`. -/
def GenParts (σ : ℤ → ZMod 3) (v : Atom) (l : ℕ) (k : ℤ) (P Q : Finset (ℤ × ℤ))
    (C : Finset ((ℤ × ℤ) × (ℤ × ℤ)) → Finset ((ℤ × ℤ) × (ℤ × ℤ)) → Prop) :
    Set (Finset (Sym2 Atom) × Finset (Sym2 Atom)) :=
  {RF | RootL σ k P RF.1 ∧ FarL σ k Q RF.2 ∧ 0 < degS RF.1 v ∧ RF.1.card + P.card + RF.2.card = l ∧
    C (pairR k RF.1 P) (pairF k RF.2 Q)}

/-- The index set: pairings `M ⊆ P × P`, `N ⊆ Q × Q`, sizes `r`, `s` with `r + |P| + s = l`, and `C M N`. -/
noncomputable def idxSet (l : ℕ) (P Q : Finset (ℤ × ℤ))
    (C : Finset ((ℤ × ℤ) × (ℤ × ℤ)) → Finset ((ℤ × ℤ) × (ℤ × ℤ)) → Prop) :
    Finset ((Finset ((ℤ × ℤ) × (ℤ × ℤ)) × Finset ((ℤ × ℤ) × (ℤ × ℤ))) × (ℕ × ℕ)) :=
  (((P ×ˢ P).powerset ×ˢ (Q ×ˢ Q).powerset) ×ˢ (Finset.range (l + 1) ×ˢ Finset.range (l + 1))).filter
    (fun x => x.2.1 + P.card + x.2.2 = l ∧ C x.1.1 x.1.2)

theorem pairR_sub (k : ℤ) (R : Finset (Sym2 Atom)) (P : Finset (ℤ × ℤ)) : pairR k R P ⊆ P ×ˢ P :=
  Finset.filter_subset _ _
theorem pairF_sub (k : ℤ) (F : Finset (Sym2 Atom)) (P : Finset (ℤ × ℤ)) : pairF k F P ⊆ P ×ˢ P :=
  Finset.filter_subset _ _

theorem genParts_eq (σ : ℤ → ZMod 3) (v : Atom) (l : ℕ) (k : ℤ) (P Q : Finset (ℤ × ℤ))
    (C : Finset ((ℤ × ℤ) × (ℤ × ℤ)) → Finset ((ℤ × ℤ) × (ℤ × ℤ)) → Prop) :
    GenParts σ v l k P Q C = ⋃ x ∈ (↑(idxSet l P Q C) : Set ((Finset ((ℤ × ℤ) × (ℤ × ℤ)) × Finset ((ℤ × ℤ) × (ℤ × ℤ))) × (ℕ × ℕ))),
      RootSet σ v k P x.1.1 x.2.1 ×ˢ FarSet σ k Q x.1.2 x.2.2 := by
  ext ⟨R, F⟩
  simp only [Set.mem_iUnion, Set.mem_prod, exists_prop, Finset.mem_coe]
  constructor
  · rintro ⟨hR, hF, hd, hc, hC⟩
    change R.card + P.card + F.card = l at hc
    refine ⟨((pairR k R P, pairF k F Q), (R.card, F.card)), ?_, ⟨hR, hd, rfl, rfl⟩, ⟨hF, rfl, rfl⟩⟩
    simp only [idxSet, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_range]
    exact ⟨⟨⟨pairR_sub k R P, pairF_sub k F Q⟩, by omega, by omega⟩, hc, hC⟩
  · rintro ⟨x, hx, ⟨hR, hd, hr, hM⟩, ⟨hF, hs, hN⟩⟩
    simp only [idxSet, Finset.mem_filter] at hx
    refine ⟨hR, hF, hd, by rw [hr, hs]; exact hx.2.1, by rw [hM, hN]; exact hx.2.2⟩

/-- **Counting by pairings.** If the pairs are finitely many, their number is
`Σ_{(M, N, r, s)} #RootSet(P, M, r) · #FarSet(Q, N, s)` over the index set. -/
theorem ncard_genParts {σ : ℤ → ZMod 3} {v : Atom} {l : ℕ} {k : ℤ} {P Q : Finset (ℤ × ℤ)}
    {C : Finset ((ℤ × ℤ) × (ℤ × ℤ)) → Finset ((ℤ × ℤ) × (ℤ × ℤ)) → Prop}
    (hfin : (GenParts σ v l k P Q C).Finite) :
    (GenParts σ v l k P Q C).ncard = ∑ x ∈ idxSet l P Q C,
      (RootSet σ v k P x.1.1 x.2.1).ncard * (FarSet σ k Q x.1.2 x.2.2).ncard := by
  have hE := genParts_eq σ v l k P Q C
  rw [hE, Set.Finite.ncard_biUnion (Finset.finite_toSet _)]
  · rw [finsum_mem_coe_finset]
    exact Finset.sum_congr rfl (fun x _ => Set.ncard_prod)
  · intro x hx
    apply hfin.subset
    rw [hE]; exact Set.subset_biUnion_of_mem (u := fun x => RootSet σ v k P x.1.1 x.2.1 ×ˢ FarSet σ k Q x.1.2 x.2.2) hx
  · intro x _ y _ hxy
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨R, F⟩ ⟨⟨-, -, hr, hM⟩, ⟨-, hs, hN⟩⟩ ⟨⟨-, -, hr', hM'⟩, ⟨-, hs', hN'⟩⟩
    apply hxy
    ext1
    · ext1
      · exact hM.symm.trans hM'
      · exact hN.symm.trans hN'
    · ext1
      · exact hr.symm.trans hr'
      · exact hs.symm.trans hs'

end LoopEqualityProof
