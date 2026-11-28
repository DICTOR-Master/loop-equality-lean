module

public import Mathlib
public import LoopEquality.Defs
public import LoopEquality.Twist
public import LoopEquality.Polygons
public import LoopEquality.TheoremA
public import LoopEquality.Parts
public import LoopEquality.Counting
public import LoopEquality.Transfer
public import LoopEquality.TheoremB
public import LoopEquality.Pairings

@[expose] public section

/-!
# Theorem B in #102's form: `2 Δ = − Σ A_w · A_f` (Lean paper, step 2e)

#102, §5: `p_l(v; σ') − p_l(v; σ) = −½ Σ A_root(S, M, R) · A_far(S, M', F)`. Here, per site `v` below the cut and
with whole numbers, `2 · (#polygons after the flip − #polygons before) = − Σ_P Σ_{(M, M', r, s)} A_w · A_f`, where
`A_w(P, M, r) = W(P, M, r) − W(gP, gM, r)` and `A_f(P, M', s) = F(P, M', s) − F(gP, gM', s)`, `W` counting root
linkages through `v` and `F` far linkages by their ends `P`, pairing and size, and `g` the half-turn `p ↦ c − p`.

With Claude (Anthropic).
-/

namespace LoopEqualityProof

open Classical

/-! ## The half-turn on crossing sets and pairings -/

def gP (c : ℤ × ℤ) (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := P.image (fun p => c - p)
def gM (c : ℤ × ℤ) (M : Finset ((ℤ × ℤ) × (ℤ × ℤ))) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := M.image (gg c)

theorem gP_gP (c : ℤ × ℤ) (P : Finset (ℤ × ℤ)) : gP c (gP c P) = P := image_sub_sub c P

theorem gg_gg (c : ℤ × ℤ) (x : (ℤ × ℤ) × (ℤ × ℤ)) : gg c (gg c x) = x := by
  obtain ⟨p, q⟩ := x; simp [gg]

theorem gM_gM (c : ℤ × ℤ) (M : Finset ((ℤ × ℤ) × (ℤ × ℤ))) : gM c (gM c M) = M := by
  unfold gM; rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := M)]
  exact Finset.image_congr (fun x _ => gg_gg c x)

theorem card_gP (c : ℤ × ℤ) (P : Finset (ℤ × ℤ)) : (gP c P).card = P.card :=
  Finset.card_image_of_injective _ (fun a b h => by simpa using h)

theorem mem_gP {c : ℤ × ℤ} {P : Finset (ℤ × ℤ)} {p : ℤ × ℤ} : p ∈ gP c P ↔ c - p ∈ P := by
  unfold gP; constructor
  · rintro h; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h; simpa using hq
  · intro h; exact Finset.mem_image.mpr ⟨c - p, h, by simp⟩

theorem mem_gM {c : ℤ × ℤ} {M : Finset ((ℤ × ℤ) × (ℤ × ℤ))} {x : (ℤ × ℤ) × (ℤ × ℤ)} : x ∈ gM c M ↔ gg c x ∈ M := by
  unfold gM; constructor
  · rintro h; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h; rwa [gg_gg]
  · intro h; exact Finset.mem_image.mpr ⟨gg c x, h, gg_gg c x⟩

theorem gM_sub {c : ℤ × ℤ} {P : Finset (ℤ × ℤ)} {M : Finset ((ℤ × ℤ) × (ℤ × ℤ))} (h : M ⊆ P ×ˢ P) :
    gM c M ⊆ gP c P ×ˢ gP c P := by
  intro x hx
  have := h (mem_gM.mp hx)
  obtain ⟨p, q⟩ := x
  simp only [gg, Finset.mem_product] at this ⊢
  exact ⟨mem_gP.mpr this.1, mem_gP.mpr this.2⟩

theorem oneCycle_g {c : ℤ × ℤ} {P : Finset (ℤ × ℤ)} {M N : Finset ((ℤ × ℤ) × (ℤ × ℤ))} (h : OneCycleRel P M N) :
    OneCycleRel (gP c P) (gM c M) (gM c N) := by
  intro Q hQ hne h1 h2
  have key := h (gP c Q) (fun p hp => by
      have := hQ (mem_gP.mp hp); rw [mem_gP, sub_sub_cancel] at this; exact this)
    (by obtain ⟨q, hq⟩ := hne; exact ⟨c - q, mem_gP.mpr (by rwa [sub_sub_cancel])⟩)
    (fun p hp q hq hm => by
      rw [mem_gP] at hp ⊢
      have := h1 (c - p) hp (c - q) (mem_gP.mpr (by rwa [sub_sub_cancel])) (mem_gM.mpr (by simpa [gg] using hm))
      exact this)
    (fun p hp q hq hm => by
      rw [mem_gP] at hp ⊢
      exact h2 (c - p) hp (c - q) (mem_gP.mpr (by rwa [sub_sub_cancel])) (mem_gM.mpr (by simpa [gg] using hm)))
  have := congrArg (gP c) key
  rwa [gP_gP] at this

/-! ## The counts and their asymmetries -/

noncomputable def Wc (σ : ℤ → ZMod 3) (v : Atom) (k : ℤ) (P : Finset (ℤ × ℤ)) (M : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (r : ℕ) : ℤ := (RootSet σ v k P M r).ncard
noncomputable def Fc (σ : ℤ → ZMod 3) (k : ℤ) (P : Finset (ℤ × ℤ)) (N : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (s : ℕ) : ℤ :=
  (FarSet σ k P N s).ncard
noncomputable def Aw (σ : ℤ → ZMod 3) (v : Atom) (k : ℤ) (c : ℤ × ℤ) (P : Finset (ℤ × ℤ))
    (M : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (r : ℕ) : ℤ := Wc σ v k P M r - Wc σ v k (gP c P) (gM c M) r
noncomputable def Af (σ : ℤ → ZMod 3) (k : ℤ) (c : ℤ × ℤ) (P : Finset (ℤ × ℤ))
    (N : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (s : ℕ) : ℤ := Fc σ k P N s - Fc σ k (gP c P) (gM c N) s

theorem Af_g (σ : ℤ → ZMod 3) (k : ℤ) (c : ℤ × ℤ) (P : Finset (ℤ × ℤ)) (N : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (s : ℕ) :
    Af σ k c (gP c P) (gM c N) s = - Af σ k c P N s := by
  unfold Af; rw [gP_gP, gM_gM]; ring

/-! ## Each crossing set: the change is `− Σ W · A_f` -/

theorem ncard_partsCross_sum {σ : ℤ → ZMod 3} {v : Atom} {l : ℕ} {k : ℤ} {P : Finset (ℤ × ℤ)}
    (hP : P.Nonempty) (hV : ∀ p ∈ P, BondS σ (vert k p)) :
    ((PartsCross σ v l k P).ncard : ℤ) =
      ∑ x ∈ idxSet l P P (OneCycleRel P), Wc σ v k P x.1.1 x.2.1 * Fc σ k P x.1.2 x.2.2 := by
  have hfin := partsCross_finite (v := v) (l := l) hP hV
  rw [partsCross_eq_gen] at hfin ⊢
  rw [ncard_genParts hfin]; push_cast; rfl

theorem idx_flip_mem {l : ℕ} {c : ℤ × ℤ} {P : Finset (ℤ × ℤ)} {x} (hx : x ∈ idxSet l P P (OneCycleRel P)) :
    ((x.1.1, gM c x.1.2), x.2) ∈ idxSet l P (gP c P) (fun M N => OneCycleRel P M (N.image (gg c))) := by
  simp only [idxSet, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hx ⊢
  refine ⟨⟨⟨hx.1.1.1, gM_sub hx.1.1.2⟩, hx.1.2⟩, hx.2.1, ?_⟩
  show OneCycleRel P x.1.1 (gM c (gM c x.1.2)); rw [gM_gM]; exact hx.2.2

theorem idx_flip_mem' {l : ℕ} {c : ℤ × ℤ} {P : Finset (ℤ × ℤ)} {x}
    (hx : x ∈ idxSet l P (gP c P) (fun M N => OneCycleRel P M (N.image (gg c)))) :
    ((x.1.1, gM c x.1.2), x.2) ∈ idxSet l P P (OneCycleRel P) := by
  simp only [idxSet, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hx ⊢
  refine ⟨⟨⟨hx.1.1.1, ?_⟩, hx.1.2⟩, hx.2.1, hx.2.2⟩
  have := gM_sub (c := c) hx.1.1.2; rwa [gP_gP] at this

theorem ncard_flipParts_sum {σ : ℤ → ZMod 3} {v : Atom} {l : ℕ} {k : ℤ} {c : ℤ × ℤ} (hc : GoodCentre σ k c)
    {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) (hV : ∀ p ∈ P, BondS σ (vert k p)) :
    ((FlipParts σ v l k P c).ncard : ℤ) =
      ∑ x ∈ idxSet l P P (OneCycleRel P), Wc σ v k P x.1.1 x.2.1 * Fc σ k (gP c P) (gM c x.1.2) x.2.2 := by
  have hfin := flipParts_finite (v := v) (l := l) hc hP hV
  rw [flipParts_eq_gen] at hfin ⊢
  rw [ncard_genParts hfin]; push_cast
  symm
  apply Finset.sum_nbij' (fun x => ((x.1.1, gM c x.1.2), x.2)) (fun x => ((x.1.1, gM c x.1.2), x.2))
  · intro x hx; exact idx_flip_mem hx
  · intro x hx; exact idx_flip_mem' hx
  · intro x _; simp [gM_gM]
  · intro x _; simp [gM_gM]
  · intro x _; rfl

/-- One crossing set: the flipped count minus the count is `− Σ W · A_f`. -/
theorem change_at {σ : ℤ → ZMod 3} {v : Atom} {l : ℕ} {k : ℤ} {c : ℤ × ℤ} (hc : GoodCentre σ k c)
    {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) (hV : ∀ p ∈ P, BondS σ (vert k p)) :
    ((FlipParts σ v l k P c).ncard : ℤ) - (PartsCross σ v l k P).ncard =
      - ∑ x ∈ idxSet l P P (OneCycleRel P), Wc σ v k P x.1.1 x.2.1 * Af σ k c P x.1.2 x.2.2 := by
  rw [ncard_flipParts_sum hc hP hV, ncard_partsCross_sum hP hV, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro x _; unfold Af; ring

end LoopEqualityProof
