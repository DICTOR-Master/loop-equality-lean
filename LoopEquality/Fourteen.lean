module

public import Mathlib
public import LoopEquality.Pairing14
public import LoopEquality.Twelve
public import LoopEquality.Lemma7
public import LoopEquality.Theorem5

@[expose] public section

/-!
# One flip keeps the polygons of length 14

At `l = 14` only the terms with four crossing points and a root linkage of minimal size (4 edges) are left. They are
split by the centre of the arc at `v` (twice `v`'s own crossing point when `v` is an end, the sum of its two ends when
`v` is a middle). For each centre `c'`, the half-turn about `c'` followed by the middle swap (on the root side, read
through the mirror) keeps the count, and it turns the far asymmetry into its negative, so the terms cancel in pairs.

With Claude (Anthropic).
-/

namespace LoopEqualityProof

open Classical

/-! ## Support: a non-zero term lives in the window -/

theorem window_of_parts {σ : ℤ → ZMod 3} {v : Atom} {k : ℤ} {P : Finset (ℤ × ℤ)}
    (hv : ¬ IsFar k v) (hP : P.Nonempty) (hV : ∀ p ∈ P, BondS σ (vert k p))
    {M N : Finset ((ℤ × ℤ) × (ℤ × ℤ))} {r s : ℕ} {R F : Finset (Sym2 Atom)}
    (hR : R ∈ RootSet σ v k P M r) (hF : F ∈ FarSet σ k P N s) (hOC : OneCycleRel P M N) :
    P ⊆ window v (r + P.card + s) := by
  obtain ⟨⟨hRl, hRs, hRb⟩, hdv, hr, hM⟩ := hR
  obtain ⟨⟨hFl, hFs, hFb⟩, hs, hN⟩ := hF
  have hsc : SingleCycle k P R F := by rw [singleCycle_iff, hM, hN]; exact hOC
  apply polysCross_window (σ := σ) (k := k) (E := R ∪ P.image (vert k) ∪ F)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine parts_to_polygon hP hRl hFl hRs hFs (fun e he => ?_) hsc
    rcases Finset.mem_union.mp he with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact hRb e h
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h; exact hV p hp
    · exact hFb e h
  · rw [degS_pos_root hRl hRs hFs hv]; exact hdv
  · rw [card_three hRs hFs, hr, hs]
  · intro p
    constructor
    · intro hp; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact absurd (isFar_upA k p) (hRs _ h _ (by rw [vert_eq]; exact Sym2.mem_mk_right _ _))
        · obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp h; rw [← vert_inj hqp]; exact hq
      · exact absurd (hFs _ h _ (by rw [vert_eq]; exact Sym2.mem_mk_left _ _)) (not_isFar_loA k p)

theorem window_of_term {σ : ℤ → ZMod 3} {v : Atom} {k : ℤ} {c : ℤ × ℤ} (hc : GoodCentre σ k c)
    {P : Finset (ℤ × ℤ)} (hv : ¬ IsFar k v) (hP : P.Nonempty) (hV : ∀ p ∈ P, BondS σ (vert k p))
    {M N : Finset ((ℤ × ℤ) × (ℤ × ℤ))} {r s : ℕ} (hOC : OneCycleRel P M N)
    (hW : Wc σ v k P M r ≠ 0) (hA : Af σ k c P N s ≠ 0) : P ⊆ window v (r + P.card + s) := by
  obtain ⟨R, hR⟩ : (RootSet σ v k P M r).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro h; apply hW; unfold Wc; rw [h]; simp
  by_cases h1 : (FarSet σ k P N s).Nonempty
  · obtain ⟨F, hF⟩ := h1; exact window_of_parts hv hP hV hR hF hOC
  · have h2 : (FarSet σ k (gP c P) (gM c N) s).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; intro h; apply hA; unfold Af Fc
      rw [Set.not_nonempty_iff_eq_empty.mp h1, h]; simp
    obtain ⟨F', hF'⟩ := h2
    have hF := farSet_htS hc hF'
    rw [gP_gP, gM_gM] at hF
    have hR' : R ∈ RootSet (flipAt σ k) v k P M r := ⟨(rootL_flip hc).mp hR.1, hR.2⟩
    exact window_of_parts hv hP (fun p hp => bondS_vert_flip.mp (hV p hp)) hR' hF hOC

/-! ## Minimal far linkages: finitely many; the centre of the arc at an atom -/

theorem minFar_finite (τ : ℤ → ZMod 3) (k : ℤ) (Q : Finset (ℤ × ℤ)) (N : Finset ((ℤ × ℤ) × (ℤ × ℤ))) :
    (FarSet τ k Q N Q.card).Finite := by
  apply (((Q ×ˢ shortVecs).image
    (fun x => s(upA k x.1, ((k + 1, x.1 + x.2, 0) : Atom)))).powerset.finite_toSet).subset
  intro F hF
  refine Finset.mem_coe.mpr (Finset.mem_powerset.mpr ?_)
  intro e he
  obtain ⟨p, hp, m, rfl, hm⟩ := minF_edge ⟨hF.1, hF.2.1⟩ he
  exact Finset.mem_image.mpr ⟨(p, m - p), Finset.mem_product.mpr ⟨hp, hm⟩, by simp⟩

theorem degS_pos_of {F : Finset (Sym2 Atom)} {e : Sym2 Atom} {w : Atom} (he : e ∈ F) (hw : w ∈ e) :
    0 < degS F w := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hw⟩⟩

theorem exists_edge_of_degS {F : Finset (Sym2 Atom)} {w : Atom} (h : 0 < degS F w) : ∃ e ∈ F, w ∈ e := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp h
  exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩

theorem mid_filter {τ : ℤ → ZMod 3} {k : ℤ} {Q : Finset (ℤ × ℤ)} {F : Finset (Sym2 Atom)} (hF : MinF τ k Q F)
    {p q m : ℤ × ℤ} (hpq : p ≠ q) (hpF : s(upA k p, ((k + 1, m, 0) : Atom)) ∈ F)
    (hqF : s(upA k q, ((k + 1, m, 0) : Atom)) ∈ F) :
    F.filter (fun e => ((k + 1, m, 0) : Atom) ∈ e) =
      {s(upA k p, (k + 1, m, 0)), s(upA k q, (k + 1, m, 0))} := by
  ext f
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hf, hmf⟩; exact mid_pair hF hpq hpF hqF hf hmf
  · rintro (rfl | rfl)
    · exact ⟨hpF, Sym2.mem_mk_right _ _⟩
    · exact ⟨hqF, Sym2.mem_mk_right _ _⟩

/-- The centre of the arc at `w`: twice `w`'s position if `w` is an end, else the sum of its two neighbours. -/
noncomputable def cenAt (k : ℤ) (w : Atom) (F : Finset (Sym2 Atom)) : ℤ × ℤ :=
  if w.1 = k ∧ w.2.2 = 1 then w.2.1 + w.2.1 else nbSum F w

/-- The possible centres at `w`. -/
def cenSet (w : Atom) : Finset (ℤ × ℤ) :=
  insert (w.2.1 + w.2.1) ((shortVecs ×ˢ shortVecs).image (fun d => (w.2.1 - d.1) + (w.2.1 - d.2)))

theorem cenAt_end (k : ℤ) (p : ℤ × ℤ) (F : Finset (Sym2 Atom)) : cenAt k (upA k p) F = p + p := by
  unfold cenAt upA; simp

theorem cenAt_mid (k : ℤ) (m : ℤ × ℤ) (F : Finset (Sym2 Atom)) :
    cenAt k ((k + 1, m, 0) : Atom) F = nbSum F (k + 1, m, 0) := by
  unfold cenAt; rw [if_neg (by simp)]

theorem cen_spec {τ : ℤ → ZMod 3} {k : ℤ} {Q : Finset (ℤ × ℤ)} {N : Finset ((ℤ × ℤ) × (ℤ × ℤ))}
    {F : Finset (Sym2 Atom)} {w : Atom} (hF : F ∈ FarSet τ k Q N Q.card) (hw : 0 < degS F w) :
    (∃ p ∈ Q, ∃ q ∈ Q, cenAt k w F = p + q) ∧ cenAt k w F ∈ cenSet w := by
  have hm : MinF τ k Q F := ⟨hF.1, hF.2.1⟩
  obtain ⟨e, he, hwe⟩ := exists_edge_of_degS hw
  obtain ⟨p, hp, q, hq, m, hpq, rfl, hqF, -, hmp, hmq⟩ := swap_edge hm he
  rcases Sym2.mem_iff.mp hwe with rfl | rfl
  · rw [cenAt_end]
    exact ⟨⟨p, hp, p, hp, rfl⟩, by unfold cenSet upA; simp⟩
  · rw [cenAt_mid, minF_nb hm hpq (mid_filter hm hpq he hqF)]
    refine ⟨⟨p, hp, q, hq, rfl⟩, ?_⟩
    unfold cenSet
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(m - p, m - q), Finset.mem_product.mpr ⟨hmp, hmq⟩, ?_⟩)
    simp

/-- The pairing map about the centre keeps "`w` is on the linkage, with this centre". -/
theorem cond_cen {τ : ℤ → ZMod 3} {k : ℤ} {w : Atom} {c' : ℤ × ℤ} (hc : GoodCentre τ k c')
    (Q : Finset (ℤ × ℤ)) (N : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (F : Finset (Sym2 Atom))
    (hF : F ∈ FarSet τ k Q N Q.card) (hC : 0 < degS F w ∧ cenAt k w F = c') :
    0 < degS (pairMap k c' F) w ∧ cenAt k w (pairMap k c' F) = c' := by
  have hm : MinF τ k Q F := ⟨hF.1, hF.2.1⟩
  have hF2 := pairMap_mem hc hF
  have hm2 : MinF τ k (gP c' Q) (pairMap k c' F) := ⟨hF2.1, by rw [hF2.2.1, card_gP]⟩
  obtain ⟨e, he, hwe⟩ := exists_edge_of_degS hC.1
  obtain ⟨p, hp, q, hq, m, hpq, rfl, hqF, -, -, -⟩ := swap_edge hm he
  rcases Sym2.mem_iff.mp hwe with rfl | rfl
  · rw [cenAt_end] at hC
    obtain ⟨-, rfl⟩ := hC
    obtain ⟨e', he', hpe'⟩ := cond_end Q N F hF ⟨_, he, Sym2.mem_mk_left _ _⟩
    exact ⟨degS_pos_of he' hpe', cenAt_end _ _ _⟩
  · rw [cenAt_mid, minF_nb hm hpq (mid_filter hm hpq he hqF)] at hC
    obtain ⟨-, rfl⟩ := hC
    obtain ⟨h1, h2⟩ := cond_mid hc hpq Q N F hF ⟨he, hqF⟩
    exact ⟨degS_pos_of h1 (Sym2.mem_mk_right _ _), by rw [cenAt_mid, minF_nb hm2 hpq (mid_filter hm2 hpq h1 h2)]⟩

/-- Minimal far linkages through `w` with centre `c'`. -/
noncomputable def Wcen (τ : ℤ → ZMod 3) (k : ℤ) (w : Atom) (c' : ℤ × ℤ) (Q : Finset (ℤ × ℤ))
    (N : Finset ((ℤ × ℤ) × (ℤ × ℤ))) : ℤ :=
  ({F | F ∈ FarSet τ k Q N Q.card ∧ (0 < degS F w ∧ cenAt k w F = c')} : Set (Finset (Sym2 Atom))).ncard

theorem Wcen_g {τ : ℤ → ZMod 3} {k : ℤ} {w : Atom} {c' : ℤ × ℤ} (hc : GoodCentre τ k c')
    (Q : Finset (ℤ × ℤ)) (N : Finset ((ℤ × ℤ) × (ℤ × ℤ))) :
    Wcen τ k w c' (gP c' Q) (gM c' N) = Wcen τ k w c' Q N := by
  unfold Wcen; rw [card_gP]
  have := count_sym hc (fun F => 0 < degS F w ∧ cenAt k w F = c') (fun Q N F hF hC => cond_cen hc Q N F hF hC) Q N
  exact_mod_cast this.symm

/-- **The root count at minimal size, split by the centre.** -/
theorem Wc_cen (σ : ℤ → ZMod 3) (v : Atom) (k : ℤ) (P : Finset (ℤ × ℤ)) (M : Finset ((ℤ × ℤ) × (ℤ × ℤ))) :
    Wc σ v k P M P.card = ∑ c' ∈ cenSet (mirA v), Wcen (mirS σ) (-k) (mirA v) c' P M := by
  rw [Wc_mir]
  set S : Set (Finset (Sym2 Atom)) := {F | F ∈ FarSet (mirS σ) (-k) P M P.card ∧ 0 < degS F (mirA v)} with hSdef
  have hfin : S.Finite := (minFar_finite _ _ P M).subset (fun F hF => hF.1)
  rw [Set.ncard_eq_toFinset_card S hfin,
    Finset.card_eq_sum_card_fiberwise (f := cenAt (-k) (mirA v)) (t := cenSet (mirA v)) ?_]
  · push_cast
    apply Finset.sum_congr rfl; intro c' _
    unfold Wcen
    rw [← Set.ncard_coe_finset]
    congr 2; ext F
    simp [S, and_assoc]
  · intro F hF
    have hF' := (Set.Finite.mem_toFinset hfin).mp hF
    exact (cen_spec hF'.1 hF'.2).2

theorem good_mirS {σ : ℤ → ZMod 3} {k : ℤ} {c : ℤ × ℤ} (h : GoodCentre σ k c) : GoodCentre (mirS σ) (-k) c := by
  unfold GoodCentre mirS at *; simpa using h

theorem Wcen_bad {σ : ℤ → ZMod 3} {k : ℤ} {v : Atom} {c' : ℤ × ℤ} {P : Finset (ℤ × ℤ)}
    {M : Finset ((ℤ × ℤ) × (ℤ × ℤ))} (hV : ∀ p ∈ P, BondS σ (vert k p)) (hc : ¬ GoodCentre σ k c') :
    Wcen (mirS σ) (-k) (mirA v) c' P M = 0 := by
  unfold Wcen
  have : ({F | F ∈ FarSet (mirS σ) (-k) P M P.card ∧ (0 < degS F (mirA v) ∧ cenAt (-k) (mirA v) F = c')} :
      Set (Finset (Sym2 Atom))) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro F ⟨hF, hw, he⟩
    obtain ⟨⟨p, hp, q, hq, hpq⟩, -⟩ := cen_spec hF hw
    apply hc; rw [← he, hpq]
    have h1 := bondS_vert_iff.mp (hV p hp); have h2 := bondS_vert_iff.mp (hV q hq)
    unfold GoodCentre
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, h1.1, h1.2, h2.1, h2.2]
    constructor <;> ring
  rw [this]; simp

end LoopEqualityProof
