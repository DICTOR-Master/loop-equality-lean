module

public import Mathlib
public import LoopEquality.ClosedWalks

@[expose] public section

/-!
# Bala's identity: the chain form equals Domb's closed form, for every `n`

#102 counts the closed walks of length `2n` at a site in the chain form
`Σ_{a ≤ n} C(n, a)² H(a)`, with `H(a)` the closed walks of length `2a` on the
honeycomb net (OEIS A002893), and identifies it with the Domb numbers
`Σ_k C(n, k)² C(2k, k) C(2n − 2k, n − k)` (Domb 1960; OEIS A002895) by Peter
Bala's comment on A002895: the Domb numbers are the row sums of the cube of the
triangle `C(n, k)²`. Here the identity is proved for every `n`.

Proof (the row sums of the cube of `T = (C(n, k)²)`):
* `honeycomb_eq`: `H(a) = Σ_k C(a, k)² C(2k, k)`, the row sums of `T²`
  (group the multinomial `a! / (i! j! (a − i − j)!)` as `C(a, k) C(k, j)` with
  `k = a − i`, then `Σ_j C(k, j)² = C(2k, k)`);
* `chainWalks_eq_domb`: exchange the two sums and use
  `C(n, a) C(a, k) = C(n, k) C(n − k, a − k)` (Mathlib `Nat.choose_mul`), then
  `Σ_a C(n − k, a − k)² = C(2(n − k), n − k)` (Mathlib `Nat.sum_range_choose_sq`,
  Vandermonde).
-/

namespace LoopEqualityProof

open Finset

/-- `H(a) = Σ_k C(a, k)² C(2k, k)` (OEIS A002893, the row sums of `T²`). -/
theorem honeycomb_eq (a : ℕ) :
    honeycomb a = ∑ k ∈ range (a + 1), a.choose k ^ 2 * (2 * k).choose k := by
  unfold honeycomb
  rw [← sum_range_reflect (fun k => a.choose k ^ 2 * (2 * k).choose k)]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [show a + 1 - 1 - i = a - i by omega, Nat.choose_symm hi']
  simp_rw [mul_pow]
  rw [← mul_sum, Nat.sum_range_choose_sq]

/-- **Bala's identity** (comment on OEIS A002895): the chain form of the closed
walks equals Domb's closed form, for every `n`. -/
theorem chainWalks_eq_domb (n : ℕ) : chainWalks n = domb n := by
  unfold chainWalks domb
  have ext : ∀ a ∈ range (n + 1), n.choose a ^ 2 * honeycomb a =
      ∑ k ∈ range (n + 1), n.choose a ^ 2 * (a.choose k ^ 2 * (2 * k).choose k) := by
    intro a ha
    have ha' : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
    rw [honeycomb_eq, mul_sum]
    refine sum_subset (fun x hx => ?_) (fun k _ hk => ?_)
    · simp only [mem_range] at hx ⊢; omega
    · simp only [mem_range, not_lt] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega : a < k)]
      simp
  refine (sum_congr rfl ext).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have term : ∀ a ∈ range (n + 1), n.choose a ^ 2 * (a.choose k ^ 2 * (2 * k).choose k) =
      if k ≤ a then n.choose k ^ 2 * (2 * k).choose k * (n - k).choose (a - k) ^ 2 else 0 := by
    intro a _
    split_ifs with hka
    · have h := Nat.choose_mul (n := n) hka
      calc n.choose a ^ 2 * (a.choose k ^ 2 * (2 * k).choose k)
          = (n.choose a * a.choose k) ^ 2 * (2 * k).choose k := by ring
        _ = _ := by rw [h]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : a < k)]
      simp
  refine (sum_congr rfl term).trans ?_
  rw [show n + 1 = k + (n - k + 1) by omega, sum_range_add,
    sum_eq_zero (fun a ha => by
      simp only [mem_range] at ha; rw [ite_eq_right_iff]; intro h; omega), zero_add]
  simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [← mul_sum, Nat.sum_range_choose_sq]

/-- The closed walks of length `2n` at a site are the Domb numbers, for every `n`. -/
theorem closedWalks_domb (n : ℕ) : closedWalks (2 * n) = domb n := by
  unfold closedWalks
  simp only [show 2 * n % 2 = 0 by omega, ↓reduceIte, show 2 * n / 2 = n by omega,
    chainWalks_eq_domb]

end LoopEqualityProof
