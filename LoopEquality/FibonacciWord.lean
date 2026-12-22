module

public import Mathlib
public import LoopEquality.Fibonacci

@[expose] public section

/-!
# The cut-and-project and substitution forms of the Fibonacci word agree everywhere

`IsH k` (the cut-and-project form, `⌊(k+2)α⌋ ≠ ⌊(k+1)α⌋` with `α = (3 − √5)/2`)
and the word `fibWord n` of the substitution `c ↦ ch`, `h ↦ c` from `c` have the
same letter at every position `k` and for every `n` with `k` inside `fibWord n`
(`isH_eq_word_all`), so at every position (`isH_eq_word_every`). This is the
classical identification of the Fibonacci word with the characteristic Sturmian
word of slope `(3 − √5)/2` (Morse–Hedlund 1940; Lothaire, *Algebraic
Combinatorics on Words*, 2002, Chapter 2). The proof here is direct:

* `fibWord_add_two`: `fibWord (n + 2) = fibWord (n + 1) ++ fibWord n`, so
  `fibWord n` has length `F(n+2)` (`fibWord_length`);
* `fibEps_eq`: `F(m+2) α − F(m) = (−r)^(m+2)` with `r = (√5 − 1)/2`;
* `sep`: for `t ≥ 1` and an integer `q` with `|tα − q| < 1`,
  `|tα − q| (1 + t√5) ≥ 1`, because `(tα − q)(tα − q + t√5) = t² − 3tq + q²` is a
  nonzero integer;
* `floor_shift`: for `n ≥ 4` and `1 ≤ t ≤ F(n+2) + 1`,
  `⌊(F(n+3) + t) α⌋ = F(n+1) + ⌊tα⌋`, since `r^(n+3) (1 + t√5) < 1`;
* so the letters at `F(n+3) + i` and `i` agree for `i < F(n+2)`, which is the
  recursion of the substitution word; the words up to `fibWord 5` are checked by
  kernel evaluation.
-/

namespace LoopEqualityProof

open Finset

/-! ## The substitution word -/

theorem fibWord_succ (n : ℕ) : fibWord (n + 1) = fibSubst (fibWord n) := by
  unfold fibWord; rw [Function.iterate_succ_apply']

theorem fibSubst_append (u v : List Bool) : fibSubst (u ++ v) = fibSubst u ++ fibSubst v := by
  unfold fibSubst; rw [List.flatMap_append]

theorem fibWord_add_two (n : ℕ) : fibWord (n + 2) = fibWord (n + 1) ++ fibWord n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := fibWord_succ (n + 2)
    rw [ih, fibSubst_append, ← fibWord_succ, ← fibWord_succ] at h
    rw [show n + 1 + 2 = n + 2 + 1 by ring, h]

theorem fibWord_length (n : ℕ) : (fibWord n).length = Nat.fib (n + 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | n + 2, ih =>
      rw [fibWord_add_two, List.length_append, ih (n + 1) (by omega), ih n (by omega),
        Nat.fib_add_two (n := n + 2), show n + 1 + 2 = n + 2 + 1 by ring]
      ring

theorem lt_fibWord_length (k : ℕ) : k + 1 ≤ (fibWord k).length := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => decide
    | 1, _ => decide
    | k + 2, ih =>
      rw [fibWord_add_two, List.length_append]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      omega

/-! ## `α` and the Fibonacci numbers -/

/-- `r = (√5 − 1)/2 = 1/φ`. -/
noncomputable def fibR : ℝ := (Real.sqrt 5 - 1) / 2

theorem sqrt5_sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)

theorem fibR_sq : fibR ^ 2 = 1 - fibR := by
  unfold fibR; nlinarith [sqrt5_sq]

theorem fibR_pos : 0 < fibR := by unfold fibR; linarith [sqrt5_bounds.1]

theorem fibR_lt_one : fibR < 1 := by unfold fibR; linarith [sqrt5_bounds.2]

/-- `F(m+2) α − F(m)`. -/
noncomputable def fibEps (m : ℕ) : ℝ := (Nat.fib (m + 2) : ℝ) * fibAlpha - Nat.fib m

theorem fibEps_eq (m : ℕ) : fibEps m = (-fibR) ^ (m + 2) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ =>
      unfold fibEps fibAlpha
      rw [show Nat.fib (0 + 2) = 1 from rfl, Nat.fib_zero, show (0 : ℕ) + 2 = 2 from rfl, neg_sq,
        fibR_sq]
      unfold fibR; simp only [Nat.cast_one, Nat.cast_zero]; ring
    | 1, _ =>
      unfold fibEps fibAlpha
      rw [show Nat.fib (1 + 2) = 2 from rfl, Nat.fib_one]
      have e : (-fibR) ^ (1 + 2) = -(fibR * fibR ^ 2) := by ring
      rw [e, fibR_sq]
      unfold fibR; simp only [Nat.cast_one, Nat.cast_ofNat]
      linear_combination (-1 / 4 : ℝ) * sqrt5_sq
    | m + 2, ih =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      unfold fibEps at h1 h0 ⊢
      have f1 : (Nat.fib (m + 2 + 2) : ℝ) = Nat.fib (m + 2) + Nat.fib (m + 1 + 2) := by
        have := Nat.fib_add_two (n := m + 2)
        rw [show m + 2 + 1 = m + 1 + 2 by ring] at this
        exact_mod_cast this
      have f0 : (Nat.fib (m + 2) : ℝ) = Nat.fib m + Nat.fib (m + 1) := by
        exact_mod_cast Nat.fib_add_two (n := m)
      have hr : (-fibR) ^ 2 = -fibR + 1 := by rw [neg_sq, fibR_sq]; ring
      linear_combination h1 + h0 + fibAlpha * f1 - f0 - (-fibR) ^ (m + 2) * hr

theorem fib_mul_pow_le (m : ℕ) : (Nat.fib (m + 1) : ℝ) * fibR ^ m ≤ 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp
    | 1, _ =>
      rw [show Nat.fib (1 + 1) = 1 from rfl, Nat.cast_one, one_mul, pow_one]
      exact fibR_lt_one.le
    | m + 2, ih =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have f : (Nat.fib (m + 2 + 1) : ℝ) = Nat.fib (m + 1) + Nat.fib (m + 1 + 1) := by
        rw [show m + 2 + 1 = (m + 1) + 2 by ring, Nat.fib_add_two, Nat.cast_add]
      rw [f]
      have hr := fibR_sq
      have hp := fibR_pos
      have e : ((Nat.fib (m + 1) : ℝ) + Nat.fib (m + 1 + 1)) * fibR ^ (m + 2) =
          (Nat.fib (m + 1) * fibR ^ m) * fibR ^ 2 + (Nat.fib (m + 1 + 1) * fibR ^ (m + 1)) * fibR := by
        ring
      rw [e]
      have a : (Nat.fib (m + 1) * fibR ^ m) * fibR ^ 2 ≤ fibR ^ 2 :=
        mul_le_of_le_one_left (by positivity) h0
      have b : (Nat.fib (m + 1 + 1) * fibR ^ (m + 1)) * fibR ≤ fibR :=
        mul_le_of_le_one_left hp.le h1
      nlinarith

/-! ## The separation of `tα` from the integers -/

theorem alpha_mul_ne (t : ℕ) (ht : 1 ≤ t) (q : ℤ) : (t : ℝ) * fibAlpha ≠ q := by
  intro h
  apply sqrt5_irrational
  refine ⟨3 - 2 * (q : ℚ) / t, ?_⟩
  have ht' : (t : ℝ) ≠ 0 := by positivity
  unfold fibAlpha at h
  push_cast
  field_simp
  linarith

theorem sep (t : ℕ) (ht : 1 ≤ t) (q : ℤ) (hq : |(t : ℝ) * fibAlpha - q| < 1) :
    1 ≤ |(t : ℝ) * fibAlpha - q| * (1 + t * Real.sqrt 5) := by
  set x := (t : ℝ) * fibAlpha - q with hx
  have hx0 : x ≠ 0 := sub_ne_zero.2 (alpha_mul_ne t ht q)
  have hN : x * (x + t * Real.sqrt 5) = ((t ^ 2 - 3 * t * q + q ^ 2 : ℤ) : ℝ) := by
    rw [hx]; unfold fibAlpha; push_cast
    linear_combination (-(t : ℝ) ^ 2 / 4) * sqrt5_sq
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hs := sqrt5_bounds
  have hxl := (abs_lt.1 hq).1
  have hxu := (abs_lt.1 hq).2
  have hpos : 0 < x + t * Real.sqrt 5 := by nlinarith
  have hNne : (t ^ 2 - 3 * t * q + q ^ 2 : ℤ) ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hN
    rcases mul_eq_zero.1 hN with h | h
    · exact hx0 h
    · linarith
  have hN1 : (1 : ℝ) ≤ |((t ^ 2 - 3 * t * q + q ^ 2 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hNne
  rw [← hN, abs_mul, abs_of_pos hpos] at hN1
  have hxabs : 0 ≤ |x| := abs_nonneg x
  have : x + t * Real.sqrt 5 ≤ 1 + t * Real.sqrt 5 := by linarith [le_abs_self x, hq]
  nlinarith

/-- For `n ≥ 4` and `1 ≤ t ≤ F(n+2) + 1`: `⌊(F(n+3) + t) α⌋ = F(n+1) + ⌊tα⌋`. -/
theorem floor_shift (n : ℕ) (hn : 4 ≤ n) (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ Nat.fib (n + 2) + 1) :
    ⌊((Nat.fib (n + 3) + t : ℕ) : ℝ) * fibAlpha⌋ = (Nat.fib (n + 1) : ℤ) + ⌊(t : ℝ) * fibAlpha⌋ := by
  set ε := fibEps (n + 1) with hε
  have hεv : ε = (-fibR) ^ (n + 3) := by rw [hε, fibEps_eq]
  have habs : |ε| = fibR ^ (n + 3) := by rw [hεv, abs_pow, abs_neg, abs_of_pos fibR_pos]
  have hs := sqrt5_bounds
  have hr := fibR_pos
  have hr1 := fibR_lt_one
  have hr2 := fibR_sq
  -- the key bound `|ε| (1 + t√5) < 1`
  have hbound : |ε| * (1 + t * Real.sqrt 5) < 1 := by
    rw [habs]
    have hfib := fib_mul_pow_le (n + 1)
    rw [show n + 1 + 1 = n + 2 by ring] at hfib
    have ht2' : (t : ℝ) ≤ Nat.fib (n + 2) + 1 := by exact_mod_cast ht2
    have h7 : fibR ^ (n + 3) ≤ fibR ^ 7 := pow_le_pow_of_le_one hr.le hr1.le (by omega)
    have e7 : fibR ^ 7 = 13 * fibR - 8 := by
      have : fibR ^ 7 = fibR * (fibR ^ 2) ^ 3 := by ring
      rw [this, hr2]; nlinarith [hr2]
    have hfr : (Nat.fib (n + 2) : ℝ) * fibR ^ (n + 3) ≤ fibR ^ 2 := by
      have : (Nat.fib (n + 2) : ℝ) * fibR ^ (n + 3) = (Nat.fib (n + 2) * fibR ^ (n + 1)) * fibR ^ 2 := by
        ring
      rw [this]; exact mul_le_of_le_one_left (by positivity) hfib
    have hs29 : (29 : ℝ) / 13 < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hpow : 0 ≤ fibR ^ (n + 3) := by positivity
    calc fibR ^ (n + 3) * (1 + t * Real.sqrt 5)
        ≤ fibR ^ (n + 3) * (1 + (Nat.fib (n + 2) + 1) * Real.sqrt 5) := by
          apply mul_le_mul_of_nonneg_left _ hpow; nlinarith
      _ = fibR ^ (n + 3) * (1 + Real.sqrt 5) + (Nat.fib (n + 2) * fibR ^ (n + 3)) * Real.sqrt 5 := by
          ring
      _ ≤ fibR ^ 7 * (1 + Real.sqrt 5) + fibR ^ 2 * Real.sqrt 5 := by
          have := mul_le_mul_of_nonneg_right h7 (by linarith : (0 : ℝ) ≤ 1 + Real.sqrt 5)
          have := mul_le_mul_of_nonneg_right hfr (by linarith : (0 : ℝ) ≤ Real.sqrt 5)
          linarith
      _ = (31 - 13 * Real.sqrt 5) / 2 := by
          rw [e7, hr2]; unfold fibR; nlinarith [sqrt5_sq]
      _ < 1 := by linarith
  -- the floor of `tα` is not moved by `ε`
  set p := ⌊(t : ℝ) * fibAlpha⌋ with hp
  have hp1 := Int.floor_le ((t : ℝ) * fibAlpha)
  have hp2 := Int.lt_floor_add_one ((t : ℝ) * fibAlpha)
  rw [← hp] at hp1 hp2
  have hpos : 0 < 1 + t * Real.sqrt 5 := by positivity
  have s0 := sep t ht1 p (by rw [abs_lt]; constructor <;> linarith)
  have hx0 : 0 < (t : ℝ) * fibAlpha - p :=
    lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.2 (alpha_mul_ne t ht1 p)))
  have s1 := sep t ht1 (p + 1) (by rw [abs_lt]; push_cast; constructor <;> linarith)
  rw [abs_of_pos hx0] at s0
  rw [abs_of_neg (by push_cast; linarith)] at s1
  have hε1 : |ε| < (t : ℝ) * fibAlpha - p := by nlinarith
  have hε2 : |ε| < -((t : ℝ) * fibAlpha - ((p + 1 : ℤ) : ℝ)) := by nlinarith
  push_cast at hε2
  have hεl := neg_abs_le ε
  have hεu := le_abs_self ε
  have hF : ((Nat.fib (n + 3) + t : ℕ) : ℝ) * fibAlpha = Nat.fib (n + 1) + ε + t * fibAlpha := by
    rw [hε]; unfold fibEps; rw [show n + 1 + 2 = n + 3 by ring]; push_cast; ring
  rw [hF, Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-! ## Every position -/

theorem isH_iff_floor (k : ℕ) :
    IsH k ↔ ⌊((k + 2 : ℕ) : ℝ) * fibAlpha⌋ ≠ ⌊((k + 1 : ℕ) : ℝ) * fibAlpha⌋ := by
  have e1 : ((k : ℤ) : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
  have e2 : (((k : ℤ) - 1 : ℤ) : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  unfold IsH fibFlip
  rw [e1, e2]

/-- The letter at position `F(n+3) + i` is the letter at `i`, for `n ≥ 4`, `i < F(n+2)`. -/
theorem isH_shift (n : ℕ) (hn : 4 ≤ n) (i : ℕ) (hi : i < Nat.fib (n + 2)) :
    IsH (Nat.fib (n + 3) + i : ℕ) ↔ IsH i := by
  rw [isH_iff_floor, isH_iff_floor, show Nat.fib (n + 3) + i + 2 = Nat.fib (n + 3) + (i + 2) by ring,
    show Nat.fib (n + 3) + i + 1 = Nat.fib (n + 3) + (i + 1) by ring,
    floor_shift n hn (i + 2) (by omega) (by omega), floor_shift n hn (i + 1) (by omega) (by omega)]
  constructor <;> intro h h' <;> exact h (by omega)

/-- The first six substitution words are prefixes of `fibWord 10` (kernel evaluation). -/
theorem fibWord_prefix_small : ∀ n < 6, ∀ j < (fibWord n).length,
    (fibWord 10).getD j false = (fibWord n).getD j false := by
  decide +kernel

theorem fibWord_length_small : ∀ n < 6, (fibWord n).length ≤ 21 := by
  decide +kernel

/-- **The two forms of the Fibonacci word agree at every position**: for every
`n` and every position `k` of `fibWord n`, the cut-and-project letter is the
letter of the substitution word. -/
theorem isH_eq_word_all (n k : ℕ) (hk : k < (fibWord n).length) :
    IsH k ↔ (fibWord n).getD k false = true := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    rcases lt_or_ge n 6 with hn | hn
    · have hl := fibWord_length_small n hn
      rw [← fibWord_prefix_small n hn k hk]
      exact isH_eq_word k (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [fibWord_add_two] at hk ⊢
      rw [List.length_append] at hk
      rcases lt_or_ge k (fibWord (m + 1)).length with h1 | h1
      · rw [List.getD_append _ _ _ _ h1]
        exact ih (m + 1) (by omega) k h1
      · rw [List.getD_append_right _ _ _ _ h1]
        have hL1 : (fibWord (m + 1)).length = Nat.fib (m + 3) := by
          rw [fibWord_length]
        have hL0 : (fibWord m).length = Nat.fib (m + 2) := fibWord_length m
        have hi : k - (fibWord (m + 1)).length < (fibWord m).length := by omega
        rw [← ih m (by omega) _ hi]
        have hk' : k = Nat.fib (m + 3) + (k - (fibWord (m + 1)).length) := by omega
        conv_lhs => rw [hk']
        exact isH_shift m (by omega) _ (by omega)

/-- **At every position** `k` the cut-and-project letter is the letter of the
substitution word `fibWord (k + 1)` (which has more than `k` letters). -/
theorem isH_eq_word_every (k : ℕ) : IsH k ↔ (fibWord (k + 1)).getD k false = true :=
  isH_eq_word_all (k + 1) k (by have := lt_fibWord_length (k + 1); omega)

end LoopEqualityProof
