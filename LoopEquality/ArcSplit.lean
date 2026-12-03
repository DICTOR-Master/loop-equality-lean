module

public import Mathlib
public import LoopEquality.CodeU

@[expose] public section

/-!
# The first-arc check in slices of partner arcs

`arcOK` checks one first arc against every partner arc of the table. Here the partner arcs are taken in slices: `arcOKr … j len`
checks the partner arcs `j, …, j + len - 1` only, and `arcOK_of_slices` puts the slices back together. Each slice is a small kernel
computation, so an independent checker that runs many declarations at once needs little memory for each.

With Claude (Anthropic).
-/

namespace LoopEqualityProof

/-- The candidates of `pieceC` from a given list of partner arcs. -/
def pieceCL (_i : ℕ) (z₁ : List ℤ) (Z₂ : List (List ℤ)) : List Quad :=
  (Z₂.flatMap (fun z₂ => z₁.flatMap (fun a =>
    (z₂.filter (fun b => kjZ a == kjZ b && kuZ a == kuZ b)).map (fun b =>
      (headPosZ z₁, ((0 : ℤ), (0 : ℤ)), headPosZ z₂ + (kxZ a - kxZ b, kyZ a - kyZ b),
        (kxZ a - kxZ b, kyZ a - kyZ b)))))).filter dist4B

/-- The partner arcs of the table (length `n - i`, filtered). -/
def partners (T : ℕ → List (List ℤ)) (n i : ℕ) : List (List ℤ) := (T (n - i)).filter (headEndZ 0)

/-- The first arc number `k` (empty beyond the end). -/
def firstArc (T : ℕ → List (List ℤ)) (i k : ℕ) : List ℤ := ((T i).filter (headEndZ 0)).getD k []

/-- The check of first arc `k` against the partner arcs from number `j` on. -/
def arcOKd (codes : List ℤ) (T : ℕ → List (List ℤ)) (n i k j : ℕ) : Bool :=
  (pieceCL i (firstArc T i k) ((partners T n i).drop j)).all (okC codes)

/-- The check of first arc `k` against the slice of partner arcs `j, …, j + len - 1`. -/
def arcOKr (codes : List ℤ) (T : ℕ → List (List ℤ)) (n i k j len : ℕ) : Bool :=
  (pieceCL i (firstArc T i k) (((partners T n i).drop j).take len)).all (okC codes)

theorem pieceCL_append (i : ℕ) (z₁ : List ℤ) (A B : List (List ℤ)) (f : Quad → Bool) :
    (pieceCL i z₁ (A ++ B)).all f = ((pieceCL i z₁ A).all f && (pieceCL i z₁ B).all f) := by
  simp only [pieceCL, List.flatMap_append, List.filter_append, List.all_append]

theorem arcOK_eq_arcOKd (codes : List ℤ) (T : ℕ → List (List ℤ)) (n i k : ℕ) :
    arcOK codes T n i k = arcOKd codes T n i k 0 := by
  simp only [arcOK, arcOKd, pieceC, pieceCL, partners, firstArc, List.drop_zero]

theorem arcOKd_split (codes : List ℤ) (T : ℕ → List (List ℤ)) (n i k j len : ℕ) :
    arcOKd codes T n i k j = (arcOKr codes T n i k j len && arcOKd codes T n i k (j + len)) := by
  unfold arcOKd arcOKr
  have e : List.drop (j + len) (partners T n i) = List.drop len (List.drop j (partners T n i)) := by
    simp [List.drop_drop]
  rw [← pieceCL_append, e, List.take_append_drop]

theorem arcOKd_end (codes : List ℤ) (T : ℕ → List (List ℤ)) (n i k j : ℕ) (h : (partners T n i).length ≤ j) :
    arcOKd codes T n i k j = true := by
  unfold arcOKd
  rw [List.drop_eq_nil_of_le h]
  simp [pieceCL]

/-- **The slices put back together.** If the `r` slices of `len` partner arcs from `j` on all pass, and they reach past the last
partner arc, the first arc passes from `j` on. -/
theorem arcOKd_of_slices (codes : List ℤ) (T : ℕ → List (List ℤ)) (n i k len : ℕ) :
    ∀ (r j : ℕ), (partners T n i).length ≤ j + r * len → (∀ c < r, arcOKr codes T n i k (j + c * len) len = true) →
      arcOKd codes T n i k j = true := by
  intro r
  induction r with
  | zero => intro j hj _; exact arcOKd_end codes T n i k j (by simpa using hj)
  | succ r ih =>
    intro j hj hc
    have h0 := hc 0 (Nat.succ_pos r)
    simp only [Nat.zero_mul, Nat.add_zero] at h0
    rw [arcOKd_split codes T n i k j len, h0, Bool.true_and]
    refine ih (j + len) (by rw [Nat.succ_mul] at hj; omega) (fun c hcr => ?_)
    have := hc (c + 1) (by omega)
    rwa [show j + (c + 1) * len = j + len + c * len by ring] at this

/-- **One first arc from its slices.** -/
theorem arcOK_of_slices {codes : List ℤ} {T : ℕ → List (List ℤ)} {n i k : ℕ} (len r : ℕ)
    (hlen : (partners T n i).length ≤ r * len) (hc : ∀ c < r, arcOKr codes T n i k (c * len) len = true) :
    (List.range' k 1).all (arcOK codes T n i) = true := by
  have h := arcOKd_of_slices codes T n i k len r 0 (by simpa using hlen) (fun c hcr => by simpa using hc c hcr)
  simp only [List.range'_one, List.all_cons, List.all_nil, Bool.and_true, arcOK_eq_arcOKd]
  exact h

end LoopEqualityProof
