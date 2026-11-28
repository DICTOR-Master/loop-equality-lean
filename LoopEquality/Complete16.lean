module

public import Mathlib
public import LoopEquality.LetterLocal

@[expose] public section

/-!
# The list of shapes at l = 16 misses nothing

Every crossing set with a non-zero (6, 6) term carries a pair of far arcs (2 + 4 edges) that meet, at itself or at its
half-turn. Moving the start of the first arc to a fixed point `b₀` by a lattice vector, the pair appears in the explicit
list `candQuads`; a kernel check that every candidate's class (and its half-turn's) is in `Z` then gives completeness.

With Claude (Anthropic).
-/

namespace LoopEqualityProof

/-! ## Translating far paths by lattice vectors -/

theorem bondChain_map {σ : ℤ → ZMod 3} {t : ℤ × ℤ} (ht : GoodVec t) :
    ∀ l : List Atom, BondChain σ l → BondChain σ (l.map (posA t))
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: r, h => by
    refine ⟨?_, bondChain_map ht (y :: r) h.2⟩
    have := bond_posA (s := 0) ⟨ht.1, ht.2⟩ h.1
    simpa using this

theorem farPaths_translate {τ : ℤ → ZMod 3} {k : ℤ} {a b : ℤ × ℤ} {i : ℕ} {t : ℤ × ℤ} (ht : GoodVec t)
    {l : List Atom} (hl : l ∈ FarPaths τ k a b i) : l.map (posA t) ∈ FarPaths τ k (a + t) (b + t) i := by
  obtain ⟨hh, hlast, hnd, hlen, hb, hf⟩ := hl
  have hinj : Function.Injective (posA t) := fun x y h => by
    have := congrArg (posA (-t)) h; rwa [posA_posA, posA_posA] at this
  refine ⟨by rw [List.head?_map, hh]; rfl, by rw [List.getLast?_map, hlast]; rfl, hnd.map hinj,
    by rw [List.length_map, hlen], (bondChain_iff_edges _).mp (bondChain_map ht l ((bondChain_iff_edges l).mpr hb)), ?_⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  have := hf z hz
  unfold IsFar at this ⊢; exact this

/-! ## The candidates -/

def endB (k : ℤ) (y : Atom) : Bool := y.1 == k && y.2.2 == 1
def headEnd (k : ℤ) (l : List Atom) : Bool := match l.head? with | some y => endB k y | none => false
def headPos (l : List Atom) : ℤ × ℤ := match l.head? with | some y => y.2.1 | none => (0, 0)

def offs : List ℤ := (List.range 25).map (fun n : ℕ => (n : ℤ) - 12)

/-- Points `b₀ + d` with `d` a lattice vector, `|d| ≤ 12` in both coordinates. -/
def boxPts (b₀ : ℤ × ℤ) : List (ℤ × ℤ) :=
  (offs.flatMap (fun dx => offs.map (fun dy => (b₀.1 + dx, b₀.2 + dy)))).filter
    (fun p => (p.1 - b₀.1) % 3 == 0 && (p.2 - b₀.2) % 3 == 0)

theorem mem_offs {d : ℤ} (h : |d| ≤ 12) : d ∈ offs := by
  rw [abs_le] at h
  exact List.mem_map.mpr ⟨(d + 12).toNat, List.mem_range.mpr (by omega), by omega⟩

/-- Crossing points `(a, b₀, e, f)` of meeting pairs: an arc from `b₀` to `a` and an arc from `f` to `e`. -/
def candQuads (τ : ℤ → ZMod 3) (k : ℤ) (b₀ : ℤ × ℤ) : List ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
  [2, 4].flatMap (fun i => ((ext τ k i [upA k b₀]).filter (headEnd k)).flatMap (fun l₁ =>
    (boxPts b₀).flatMap (fun f => ((((ext τ k (6 - i) [upA k f]).filter (headEnd k)).filter
      (fun l₂ => !disjB l₁ l₂)).map (fun l₂ => (headPos l₁, b₀, headPos l₂, f))))))

def toSet (q : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : Finset (ℤ × ℤ) := {q.1, q.2.1, q.2.2.1, q.2.2.2}

theorem mem_boxPts {b₀ p : ℤ × ℤ} (h1 : |p.1 - b₀.1| ≤ 12) (h2 : |p.2 - b₀.2| ≤ 12) (h3 : (p.1 - b₀.1) % 3 = 0)
    (h4 : (p.2 - b₀.2) % 3 = 0) : p ∈ boxPts b₀ := by
  unfold boxPts
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨p.1 - b₀.1, mem_offs h1,
    List.mem_map.mpr ⟨p.2 - b₀.2, mem_offs h2, by ext <;> simp⟩⟩, by simp [h3, h4]⟩

theorem arcList_head {τ : ℤ → ZMod 3} {k : ℤ} {a b : ℤ × ℤ} {i : ℕ} {l : List Atom} (hl : l ∈ arcList τ k a b i) :
    headEnd k l = true ∧ headPos l = a := by
  have hh := (mem_arcList.mp hl).1
  simp only [headEnd, headPos, hh, endB, upA]; simp

theorem arcList_ext {τ : ℤ → ZMod 3} {k : ℤ} {a b : ℤ × ℤ} {i : ℕ} {l : List Atom} (hl : l ∈ arcList τ k a b i) :
    l ∈ ext τ k i [upA k b] := (List.mem_filter.mp hl).1

theorem disjB_map {t : ℤ × ℤ} (l₁ l₂ : List Atom) : disjB (l₁.map (posA t)) (l₂.map (posA t)) = disjB l₁ l₂ := by
  have hinj : Function.Injective (posA t) := fun x y h => by
    have := congrArg (posA (-t)) h; rwa [posA_posA, posA_posA] at this
  unfold disjB
  rw [List.all_map]
  congr 1; funext x
  simp only [Function.comp_apply]
  congr 1
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨y, hy, hxy⟩ => hinj hxy ▸ hy, fun h => ⟨x, h, rfl⟩⟩

/-- **A meeting pair, moved to start at `b₀`, is a candidate.** -/
theorem meet_in_cand {τ : ℤ → ZMod 3} {k : ℤ} {a b e f b₀ : ℤ × ℤ} {i : ℕ} (hi : i = 2 ∨ i = 4)
    {l₁ l₂ : List Atom} (h1 : l₁ ∈ arcList τ k a b i) (h2 : l₂ ∈ arcList τ k e f (6 - i)) (hm : disjB l₁ l₂ = false)
    (ht : GoodVec (b₀ - b)) (hf3 : ((f - b).1) % 3 = 0 ∧ ((f - b).2) % 3 = 0) :
    ∃ q ∈ candQuads τ k b₀, toSet q = trP (b₀ - b) {a, b, e, f} := by
  set t := b₀ - b
  have h1' : l₁.map (posA t) ∈ arcList τ k (a + t) b₀ i := by
    rw [mem_arcList]; have := farPaths_translate ht (mem_arcList.mp h1); rwa [show b + t = b₀ by simp [t]] at this
  have h2' : l₂.map (posA t) ∈ arcList τ k (e + t) (f + t) (6 - i) := by
    rw [mem_arcList]; exact farPaths_translate ht (mem_arcList.mp h2)
  -- the second arc starts within 12 of b₀
  obtain ⟨w, hw1, hw2⟩ : ∃ w, w ∈ l₁ ∧ w ∈ l₂ := by
    unfold disjB at hm
    simp only [List.all_eq_false, Bool.not_eq_eq_eq_not, Bool.not_false, List.contains_iff_mem] at hm
    obtain ⟨w, hw, h⟩ := hm
    exact ⟨w, hw, by simpa using h⟩
  obtain ⟨b1, b2⟩ := farPath_bound h1 hw1
  obtain ⟨c1, c2⟩ := farPath_bound h2 hw2
  have hbox : f + t ∈ boxPts b₀ := by
    apply mem_boxPts
    · simp only [Prod.fst_add, t, Prod.fst_sub]; rw [abs_le] at b1 c1 ⊢; push_cast at b1 c1; constructor <;> omega
    · simp only [Prod.snd_add, t, Prod.snd_sub]; rw [abs_le] at b2 c2 ⊢; push_cast at b2 c2; constructor <;> omega
    · simp only [Prod.fst_add, t, Prod.fst_sub]; simp only [Prod.fst_sub] at hf3; omega
    · simp only [Prod.snd_add, t, Prod.snd_sub]; simp only [Prod.snd_sub] at hf3; omega
  refine ⟨(a + t, b₀, e + t, f + t), ?_, ?_⟩
  · unfold candQuads
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true]
    refine ⟨i, by rcases hi with rfl | rfl <;> simp, l₁.map (posA t), ⟨arcList_ext h1', (arcList_head h1').1⟩,
      f + t, hbox, l₂.map (posA t), ⟨⟨arcList_ext h2', (arcList_head h2').1⟩, by rw [disjB_map]; exact hm⟩, ?_⟩
    rw [(arcList_head h1').2, (arcList_head h2').2]
  · unfold toSet trP
    simp only [Finset.image_insert, Finset.image_singleton]
    rw [show b + t = b₀ by simp [t]]

end LoopEqualityProof
