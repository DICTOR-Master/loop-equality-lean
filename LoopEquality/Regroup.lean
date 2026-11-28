module

public import Mathlib
public import LoopEquality.Matching
public import LoopEquality.Pairing14

@[expose] public section

/-!
# Translation invariance of the root counts and the far asymmetry

Toward regrouping the crossing sets of Theorem B by translation class.

With Claude (Anthropic).
-/

namespace LoopEqualityProof

open Classical

def GoodVec (d : ℤ × ℤ) : Prop := (d.1 : ZMod 3) = 0 ∧ (d.2 : ZMod 3) = 0

theorem goodVec_neg {d : ℤ × ℤ} (h : GoodVec d) : GoodVec (-d) := by
  unfold GoodVec at *; simp [h.1, h.2]

theorem mirA_posA (d : ℤ × ℤ) (a : Atom) : mirA (posA d a) = posA d (mirA a) := rfl

theorem degS_posA {F : Finset (Sym2 Atom)} (d : ℤ × ℤ) (w : Atom) :
    degS (F.image (Sym2.map (posA d))) (posA d w) = degS F w := by
  have hinv : ∀ a, posA (-d) (posA d a) = a := posA_posA d
  have hinj : Function.Injective (posA d) := fun a b h => by rw [← hinv a, h, hinv]
  unfold degS
  rw [Finset.filter_image, Finset.card_image_of_injective _ (Sym2.map.injective hinj)]
  congr 1; ext e; simp only [Finset.mem_filter, Function.comp, Sym2.mem_map]
  constructor
  · rintro ⟨he, b, hb, hbw⟩; exact ⟨he, (hinj hbw) ▸ hb⟩
  · rintro ⟨he, hw⟩; exact ⟨he, w, hw, rfl⟩

/-- **Root counts are invariant under lattice translations** (of the crossing set, the pairing and `v` together). -/
theorem Wc_translate {σ : ℤ → ZMod 3} {k : ℤ} {d : ℤ × ℤ} (hd : GoodVec d) (v : Atom) (P : Finset (ℤ × ℤ))
    (M : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (r : ℕ) :
    Wc σ (posA d v) k (trP d P) (trM d M) r = Wc σ v k P M r := by
  rw [Wc_mir, Wc_mir]
  have hd' := goodVec_neg hd
  have hinv : ∀ a, posA (-d) (posA d a) = a := posA_posA d
  have hinv' : ∀ a, posA d (posA (-d) a) = a := fun a => by have := posA_posA (-d) a; rwa [neg_neg] at this
  have hinj : Function.Injective (posA d) := fun a b h => by rw [← hinv a, h, hinv]
  congr 1
  symm
  apply Set.ncard_congr (fun F _ => F.image (Sym2.map (posA d)))
  · rintro F ⟨hF, hv⟩
    refine ⟨farSet_translate hd hF, ?_⟩
    rw [mirA_posA, degS_posA]; exact hv
  · intro F₁ F₂ _ _ h; exact Finset.image_injective (Sym2.map.injective hinj) h
  · rintro G ⟨hG, hv⟩
    have h2 := farSet_translate hd' hG
    rw [trP_neg, trM_neg] at h2
    refine ⟨_, ⟨h2, ?_⟩, ?_⟩
    · have := degS_posA (F := G) (-d) (posA d (mirA v))
      rw [hinv] at this
      rw [this, ← mirA_posA]; exact hv
    · show (G.image (Sym2.map (posA (-d)))).image (Sym2.map (posA d)) = G
      rw [Finset.image_image, show Sym2.map (posA d) ∘ Sym2.map (posA (-d)) = id from funext (map_left_inv hinv'),
        Finset.image_id]

theorem gP_trP (c d : ℤ × ℤ) (P : Finset (ℤ × ℤ)) : gP c (trP d P) = trP (-d) (gP c P) := by
  unfold gP trP; rw [Finset.image_image, Finset.image_image]; congr 1; funext p; simp; abel

theorem gM_trM (c d : ℤ × ℤ) (N : Finset ((ℤ × ℤ) × (ℤ × ℤ))) : gM c (trM d N) = trM (-d) (gM c N) := by
  unfold gM trM; rw [Finset.image_image, Finset.image_image]; congr 1; funext x; simp [gg]; constructor <;> abel

/-- **The far asymmetry is invariant under lattice translations.** -/
theorem Af_translate {σ : ℤ → ZMod 3} {k : ℤ} {c d : ℤ × ℤ} (hd : GoodVec d) (P : Finset (ℤ × ℤ))
    (N : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (s : ℕ) : Af σ k c (trP d P) (trM d N) s = Af σ k c P N s := by
  unfold Af
  rw [Fc_translate hd, gP_trP, gM_trM, Fc_translate (goodVec_neg hd)]

end LoopEqualityProof
