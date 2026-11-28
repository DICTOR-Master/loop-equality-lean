module

public import Mathlib
public import LoopEquality.Defs
public import LoopEquality.Twist
public import LoopEquality.Polygons
public import LoopEquality.TheoremA
public import LoopEquality.Linkage
public import LoopEquality.Parts
public import LoopEquality.Counting
public import LoopEquality.Transfer
public import LoopEquality.Pairings
public import LoopEquality.BSym
public import LoopEquality.SingleArc
public import LoopEquality.Minimal
public import LoopEquality.Translate

@[expose] public section

/-!
# The sign-reversing pairing for minimal linkages through a site (toward l = 14)

On the far side (the root side is reached by the mirror):
* `farSet_htS`: the half-turn about a good centre carries a far linkage to one of the flipped stacking.
* `swapF_htS`: the middle swap commutes with the half-turn.

With Claude (Anthropic).
-/

namespace LoopEqualityProof

open Classical

theorem farSet_htS {τ : ℤ → ZMod 3} {k : ℤ} {c : ℤ × ℤ} (hc : GoodCentre τ k c) {P : Finset (ℤ × ℤ)}
    {N : Finset ((ℤ × ℤ) × (ℤ × ℤ))} {s : ℕ} {F : Finset (Sym2 Atom)} (hF : F ∈ FarSet τ k P N s) :
    F.image (htS c) ∈ FarSet (flipAt τ k) k (gP c P) (gM c N) s := by
  obtain ⟨⟨hFl, hFs, hFb⟩, hs, hN⟩ := hF
  obtain ⟨t1, t2, t3, t4, -⟩ := flip_transfer hc hFl hFs hFb
  refine ⟨⟨t1, t2, t3⟩, by rw [t4, hs], ?_⟩
  have := pairF_image c k F (gP c P)
  rw [show (gP c P).image (fun p => c - p) = P from gP_gP c P] at this
  show pairF k (F.image (htS c)) (gP c P) = gM c N
  rw [this, hN]; rfl

theorem minF_htS {τ : ℤ → ZMod 3} {k : ℤ} {c : ℤ × ℤ} (hc : GoodCentre τ k c) {Q : Finset (ℤ × ℤ)}
    {F : Finset (Sym2 Atom)} (hF : MinF τ k Q F) : MinF (flipAt τ k) k (gP c Q) (F.image (htS c)) := by
  have h := farSet_htS hc (show F ∈ FarSet τ k Q (pairF k F Q) Q.card from ⟨hF.1, hF.2, rfl⟩)
  exact ⟨h.1, by rw [h.2.1, card_gP]⟩

theorem htS_mk (c : ℤ × ℤ) (a b : Atom) : htS c s(a, b) = s(htA c a, htA c b) := rfl
theorem htA_mid (c : ℤ × ℤ) (k : ℤ) (m : ℤ × ℤ) : htA c ((k + 1, m, 0) : Atom) = (k + 1, c - m, 0) := rfl

/-- The middle swap commutes with the half-turn. -/
theorem swapF_htS {τ : ℤ → ZMod 3} {k : ℤ} {c : ℤ × ℤ} (hc : GoodCentre τ k c) {Q : Finset (ℤ × ℤ)}
    {G : Finset (Sym2 Atom)} (hG : MinF τ k Q G) :
    (swapF k G).image (htS c) = swapF k (G.image (htS c)) := by
  have hG' := minF_htS hc hG
  ext e'
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨e, he, rfl⟩ := swapF_mem.mp hf
    obtain ⟨p, hp, q, hq, m, hpq, rfl, hqG, himg, -, -⟩ := swap_edge hG he
    have hpe : s(upA k (c - p), ((k + 1, c - m, 0) : Atom)) ∈ G.image (htS c) := Finset.mem_image.mpr ⟨_, he, rfl⟩
    have hqe : s(upA k (c - q), ((k + 1, c - m, 0) : Atom)) ∈ G.image (htS c) := Finset.mem_image.mpr ⟨_, hqG, rfl⟩
    have hd := mid_deg hG' (mem_gP.mpr (by rwa [sub_sub_cancel])) (mem_gP.mpr (by rwa [sub_sub_cancel]))
      (fun h => hpq (by simpa using h)) hpe hqe
    have hin : s(upA k (c - p), ((k + 1, (c - p) + (c - q) - (c - m), 0) : Atom)) ∈ swapF k (G.image (htS c)) := by
      have : s(upA k (c - p), ((k + 1, (c - p) + (c - q) - (c - m), 0) : Atom)) ∈
          (swapF k (G.image (htS c))).filter (fun e => ((k + 1, (c - p) + (c - q) - (c - m), 0) : Atom) ∈ e) := by
        rw [hd]; simp
      exact (Finset.mem_filter.mp this).1
    have heq : htS c (Sym2.map (swapAt k G) s(upA k p, ((k + 1, m, 0) : Atom))) =
        s(upA k (c - p), ((k + 1, (c - p) + (c - q) - (c - m), 0) : Atom)) := by
      rw [himg, htS_mk]
      show s(upA k (c - p), ((k + 1, c - (p + q - m), 0) : Atom)) = _
      congr 2; congr 1; abel
    rw [heq]; exact hin
  · intro he'
    obtain ⟨g, hg, rfl⟩ := swapF_mem.mp he'
    obtain ⟨p', hp', q', hq', m', hpq', rfl, hqG', himg', -, -⟩ := swap_edge hG' hg
    obtain ⟨f, hf, hfe⟩ := Finset.mem_image.mp hg
    obtain ⟨p, hp, q, hq, m, hpq, rfl, hqG, himg, -, -⟩ := swap_edge hG hf
    rw [htS_mk] at hfe
    have e1 : c - p = p' ∧ c - m = m' := by
      rcases Sym2.eq_iff.mp hfe with ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact ⟨upA_inj h1, by have := congrArg (fun a : Atom => a.2.1) h2; simpa [htA] using this⟩
      · exact absurd h1 upA_ne_mid
    obtain ⟨rfl, rfl⟩ := e1
    have hqe : s(upA k (c - q), ((k + 1, c - m, 0) : Atom)) ∈ G.image (htS c) := Finset.mem_image.mpr ⟨_, hqG, rfl⟩
    have hq'q : q' = c - q := by
      rcases mid_pair hG' hpq' hg hqG' hqe (Sym2.mem_mk_right _ _) with h | h
      · exfalso
        rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hpq (by have h2 := upA_inj h1; simpa using h2.symm)
        · exact absurd h1 upA_ne_mid
      · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact (upA_inj h1).symm
        · exact absurd h1 upA_ne_mid
    subst hq'q
    refine ⟨_, swapF_mem.mpr ⟨_, hf, himg⟩, ?_⟩
    rw [himg', htS_mk]
    show s(upA k (c - p), ((k + 1, c - (p + q - m), 0) : Atom)) = s(upA k (c - p), (k + 1, (c - p) + (c - q) - (c - m), 0))
    congr 2; congr 1; abel

end LoopEqualityProof
