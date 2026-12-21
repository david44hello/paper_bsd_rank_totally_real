-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankTotallyReal.Defs.CyclicPermBasis
public import BSDRankTotallyReal.Defs.SignOrbits
public import BSDRankTotallyReal.Defs.IsogenyAlgebra
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace BSDRankTotallyReal

open scoped BigOperators TensorProduct

/-! ### Helper Lemmas for Lemma 2.1 (`lem:cycbasis`) -/

/-- A left coset `x C` is fixed by `g` iff `x⁻¹ * g * x ∈ C`. -/
private lemma smul_mk_eq_mk_iff {G : Type} [Group G] (C : Subgroup G) (g x : G) :
    g • (x : G ⧸ C) = (x : G ⧸ C) ↔ x⁻¹ * g * x ∈ C := by
  change ((g * x : G) : G ⧸ C) = (x : G ⧸ C) ↔ x⁻¹ * g * x ∈ C
  rw [QuotientGroup.eq]
  have h : (g * x)⁻¹ * x = (x⁻¹ * g * x)⁻¹ := by group
  rw [h, Subgroup.inv_mem_iff]

/-- If `permChar C g ≠ 0`, then `⟨g⟩` is conjugate to a subgroup of `C`. -/
private lemma conj_zpowers_le_of_permChar_ne_zero {G : Type} [Group G] [Fintype G]
    (C : Subgroup G) (g : G) (h : permChar C g ≠ 0) :
    ∃ x : G, Subgroup.map (MulAut.conj x).toMonoidHom (Subgroup.zpowers g) ≤ C := by
  unfold permChar at h
  have hpos : 0 < Nat.card { q : G ⧸ C // g • q = q } := by
    by_contra h0
    have h0' : Nat.card { q : G ⧸ C // g • q = q } = 0 := Nat.eq_zero_of_not_pos h0
    exact h (by simp [h0'])
  have hne : Nonempty { q : G ⧸ C // g • q = q } := (Nat.card_pos_iff.mp hpos).1
  rcases hne with ⟨⟨q, hq⟩⟩
  induction q using QuotientGroup.induction_on with
  | H x =>
    have hx : x⁻¹ * g * x ∈ C := (smul_mk_eq_mk_iff C g x).mp hq
    refine ⟨x⁻¹, ?_⟩
    rintro y ⟨u, hu, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
    rw [map_zpow]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    exact C.zpow_mem hx k

/-- At a generator `g` of `C`, `permChar C g > 0`. -/
private lemma permChar_pos_of_mem {G : Type} [Group G] [Fintype G]
    (C : Subgroup G) (g : G) (hg : g ∈ C) : 0 < permChar C g := by
  unfold permChar
  have h1 : g • ((1 : G) : G ⧸ C) = ((1 : G) : G ⧸ C) := by
    rw [smul_mk_eq_mk_iff]
    simpa using hg
  have hfin : Finite { q : G ⧸ C // g • q = q } := Subtype.finite
  have hpos : 0 < Nat.card { q : G ⧸ C // g • q = q } :=
    Nat.card_pos_iff.mpr ⟨⟨⟨((1 : G) : G ⧸ C), h1⟩⟩, hfin⟩
  exact Nat.cast_pos.mpr hpos

/-- Any subgroup contained in `C` with the same finite cardinality equals `C`. -/
private lemma eq_of_le_of_card_eq {G : Type} [Group G] [Fintype G]
    {K C : Subgroup G} (hle : K ≤ C) (hcard : Nat.card K = Nat.card C) : K = C := by
  classical
  have hfin : (K : Set G).toFinset ⊆ (C : Set G).toFinset := by
    intro x hx
    rw [Set.mem_toFinset] at hx ⊢
    exact hle hx
  have hcard' : (K : Set G).toFinset.card = (C : Set G).toFinset.card := by
    simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using hcard
  have heq : (K : Set G).toFinset = (C : Set G).toFinset :=
    Finset.eq_of_subset_of_card_le hfin (le_of_eq hcard'.symm)
  ext x
  have := Finset.ext_iff.mp heq x
  simpa using this

/-- Every cyclic subgroup of `G` has a generator `g` with `Subgroup.zpowers g = C`. -/
private lemma exists_zpowers_eq {G : Type} [Group G] (C : CyclicSubgroup G) :
    ∃ g : G, Subgroup.zpowers g = C.1 := by
  rcases C.2.exists_generator with ⟨⟨g, hg⟩, hgen⟩
  refine ⟨g, ?_⟩
  ext x
  constructor
  · intro hx
    rcases Subgroup.mem_zpowers_iff.mp hx with ⟨k, rfl⟩
    exact C.1.zpow_mem hg k
  · intro hx
    rcases hgen ⟨x, hx⟩ with ⟨k, hk⟩
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨k, ?_⟩
    have := congrArg Subtype.val hk
    simpa using this

/-- The cyclic subgroup `⟨g⟩` packaged as a `CyclicSubgroup G`. -/
private def zpowersCyc {G : Type} [Group G] (g : G) : CyclicSubgroup G :=
  ⟨Subgroup.zpowers g, inferInstance⟩

/-- Explicit `ℚ`-linear equivalence `CyclicClassFunc G ≃ₗ[ℚ] (CycConjClass G → ℚ)` showing
`finrank ℚ (CyclicClassFunc G) = Fintype.card (CycConjClass G)`. -/
private noncomputable def cyclicClassFuncEquiv (G : Type) [Group G] [Fintype G] :
    CyclicClassFunc G ≃ₗ[ℚ] (CycConjClass G → ℚ) where
  toFun f c := f.1 (exists_zpowers_eq (cycClassRep c)).choose
  invFun v :=
    ⟨fun g => v ⟦zpowersCyc g⟧, by
      intro g h ⟨x, hx⟩
      exact congrArg v (Quotient.sound (s := cycConjSetoid G) (a := zpowersCyc g) (b := zpowersCyc h) ⟨x, hx⟩)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext g
    set c : CycConjClass G := ⟦zpowersCyc g⟧
    set g₀ := (exists_zpowers_eq (cycClassRep c)).choose
    have hg₀ : Subgroup.zpowers g₀ = (cycClassRep c).1 :=
      (exists_zpowers_eq (cycClassRep c)).choose_spec
    have hrel : cycConjRel (cycClassRep c) (zpowersCyc g) :=
      Quotient.exact (Quotient.out_eq c)
    rcases hrel with ⟨x, hx⟩
    exact f.2 g₀ g ⟨x, by rw [hg₀]; exact hx⟩
  right_inv v := by
    ext c
    set g₀ := (exists_zpowers_eq (cycClassRep c)).choose
    have hg₀ : Subgroup.zpowers g₀ = (cycClassRep c).1 :=
      (exists_zpowers_eq (cycClassRep c)).choose_spec
    have hq : (⟦zpowersCyc g₀⟧ : CycConjClass G) = c := by
      have h1 : zpowersCyc g₀ = cycClassRep c := Subtype.ext hg₀
      rw [h1]
      exact Quotient.out_eq c
    exact congrArg v hq

/-- Proof of Lemma 2.1 (Part 1, `lem:cycbasis`): the permutation characters `Ind_C^G 1`
(one cyclic subgroup `C` per conjugacy class) form a `ℚ`-basis of `CyclicClassFunc G`. -/
theorem cyclic_perm_chars_basis_proof (G : Type) [Group G] [Fintype G] :
    LinearIndependent ℚ (permCharElem (G := G)) ∧
    Submodule.span ℚ (Set.range (permCharElem (G := G))) = ⊤ := by
  classical
  have hli : LinearIndependent ℚ (permCharElem (G := G)) := by
    rw [Fintype.linearIndependent_iff]
    intro w hw
    by_contra hne
    have hnonempty : (Finset.univ.filter (fun c : CycConjClass G => w c ≠ 0)).Nonempty := by
      rw [Finset.filter_nonempty_iff]
      by_contra hall
      push Not at hall
      exact hne (fun c => hall c (Finset.mem_univ c))
    obtain ⟨c₀, hc₀_mem, hc₀_max⟩ :=
      Finset.exists_max_image (Finset.univ.filter (fun c : CycConjClass G => w c ≠ 0))
        (fun c => Nat.card (cycClassRep c).1) hnonempty
    have hw0 : w c₀ ≠ 0 := (Finset.mem_filter.mp hc₀_mem).2
    set g₀ := (exists_zpowers_eq (cycClassRep c₀)).choose
    have hg₀ : Subgroup.zpowers g₀ = (cycClassRep c₀).1 :=
      (exists_zpowers_eq (cycClassRep c₀)).choose_spec
    have heval : (∑ c : CycConjClass G, w c * permChar (cycClassRep c).1 g₀) = 0 := by
      have h0 := congrArg (fun f : CyclicClassFunc G => f.1 g₀) hw
      simpa [Finset.sum_apply, permCharElem] using h0
    have hvanish : ∀ c : CycConjClass G, c ≠ c₀ → w c * permChar (cycClassRep c).1 g₀ = 0 := by
      intro c hcc₀
      by_cases hwc : w c = 0
      · simp [hwc]
      · by_cases hpc : permChar (cycClassRep c).1 g₀ = 0
        · simp [hpc]
        · exfalso
          obtain ⟨x, hx⟩ := conj_zpowers_le_of_permChar_ne_zero (cycClassRep c).1 g₀ hpc
          rw [hg₀] at hx
          have hcard_conj :
              Nat.card (Subgroup.map (MulAut.conj x).toMonoidHom (cycClassRep c₀).1) =
              Nat.card (cycClassRep c₀).1 := by
            apply Nat.card_congr
            exact ((Subgroup.equivMapOfInjective (cycClassRep c₀).1 (MulAut.conj x).toMonoidHom
              (MulAut.conj x).injective).symm).toEquiv
          have hle_card : Nat.card (cycClassRep c₀).1 ≤ Nat.card (cycClassRep c).1 := by
            rw [← hcard_conj]
            exact Nat.card_mono (Set.toFinite _) hx
          have hge_card : Nat.card (cycClassRep c).1 ≤ Nat.card (cycClassRep c₀).1 :=
            hc₀_max c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hwc⟩)
          have heq_card :
              Nat.card (Subgroup.map (MulAut.conj x).toMonoidHom (cycClassRep c₀).1) =
              Nat.card (cycClassRep c).1 := by
            rw [hcard_conj]
            exact le_antisymm hle_card hge_card
          have heq_sub :
              Subgroup.map (MulAut.conj x).toMonoidHom (cycClassRep c₀).1 = (cycClassRep c).1 :=
            eq_of_le_of_card_eq hx heq_card
          have hq : c₀ = c := by
            rw [← Quotient.out_eq c₀, ← Quotient.out_eq c]
            exact Quotient.sound ⟨x, heq_sub⟩
          exact hcc₀ hq.symm
    have hsingle : w c₀ * permChar (cycClassRep c₀).1 g₀ = 0 := by
      rw [← heval, Finset.sum_eq_single c₀]
      · intro c _ hcc₀; exact hvanish c hcc₀
      · intro h; exact absurd (Finset.mem_univ c₀) h
    have hpos : 0 < permChar (cycClassRep c₀).1 g₀ := by
      apply permChar_pos_of_mem
      rw [← hg₀]
      exact Subgroup.mem_zpowers g₀
    exact (mul_ne_zero hw0 hpos.ne') hsingle
  refine ⟨hli, ?_⟩
  have : Nonempty (CycConjClass G) := ⟨⟦zpowersCyc (1 : G)⟧⟩
  have hfin : Module.finrank ℚ (CyclicClassFunc G) = Fintype.card (CycConjClass G) := by
    rw [(cyclicClassFuncEquiv G).finrank_eq, Module.finrank_pi]
  exact hli.span_eq_top_of_card_eq_finrank hfin.symm

/-! ### Helper Lemmas for Lemma 2.1 Part 2 (Cyclotomic Galois Invariance) -/

/-- Trace of binary product map `LinearMap.prodMap f₁ f₂` equals sum of traces. -/
private lemma trace_prodMap_eq {V₁ V₂ : Type}
    [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    (f₁ : V₁ →ₗ[ℂ] V₁) (f₂ : V₂ →ₗ[ℂ] V₂) :
    LinearMap.trace ℂ (V₁ × V₂) (LinearMap.prodMap f₁ f₂) =
      LinearMap.trace ℂ V₁ f₁ + LinearMap.trace ℂ V₂ f₂ := by
  let b₁ := Module.finBasis ℂ V₁
  let b₂ := Module.finBasis ℂ V₂
  let b := b₁.prod b₂
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b₁,
    LinearMap.trace_eq_matrix_trace ℂ b₂, Matrix.trace, Matrix.trace, Matrix.trace,
    Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Matrix.diag_apply, LinearMap.toMatrix_apply, b]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [Matrix.diag_apply, LinearMap.toMatrix_apply, b]

/-- Trace of an idempotent linear operator `P^2 = P` on a finite-dimensional `ℂ`-vector space
equals `Module.finrank ℂ (LinearMap.range P)`. -/
private lemma trace_idempotent_eq_finrank {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (P : V →ₗ[ℂ] V) (hP : P * P = P) :
    LinearMap.trace ℂ V P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro x ⟨y, rfl⟩ hx
      rw [LinearMap.mem_ker] at hx
      have h1 : P (P y) = P y := congrArg (fun f : V →ₗ[ℂ] V => f y) hP
      rw [← h1, hx]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hdecomp : x = P x + (x - P x) := by abel
      rw [hdecomp]
      refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
      rw [LinearMap.mem_ker, map_sub]
      have h1 : P (P x) = P x := congrArg (fun f : V →ₗ[ℂ] V => f x) hP
      rw [h1, sub_self]
  let e : (LinearMap.range P × LinearMap.ker P) ≃ₗ[ℂ] V :=
    Submodule.prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) hcompl
  have hconj : e.symm.conj P =
      LinearMap.prodMap LinearMap.id (0 : LinearMap.ker P →ₗ[ℂ] LinearMap.ker P) := by
    apply LinearMap.ext
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    apply e.injective
    change e (e.symm (P (x + y))) = x + 0
    rw [e.apply_symm_apply, add_zero]
    rcases hx with ⟨u, rfl⟩
    have h1 : P (P u) = P u := congrArg (fun f : V →ₗ[ℂ] V => f u) hP
    have h2 : P y = 0 := LinearMap.mem_ker.mp hy
    rw [map_add, h1, h2, add_zero]
  have htr : LinearMap.trace ℂ V P =
      LinearMap.trace ℂ (LinearMap.range P × LinearMap.ker P) (e.symm.conj P) :=
    (LinearMap.trace_conj' P e.symm).symm
  rw [htr, hconj, trace_prodMap_eq, LinearMap.trace_id, map_zero, add_zero]

/-- Character of a finite-order operator `T^d = 1` expressed as a nonnegative integer combination
of powers of the primitive `d`-th root of unity `ζ = exp(2πi/d)`:
for every `k : ℕ`, `trace (T^k) = ∑_{r : Fin d} (m_r : ℂ) * (ζ^k)^r`. -/
private lemma trace_pow_eq_sum_roots {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) {d : ℕ} (hd : 0 < d) (hTd : T ^ d = 1) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
    ∃ m : Fin d → ℕ, ∀ k : ℕ,
      LinearMap.trace ℂ V (T ^ k) = ∑ r : Fin d, (m r : ℂ) * (ζ ^ k) ^ r.val := by
  intro ζ
  have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hζd : ζ ^ d = 1 := hprim.pow_eq_one
  have hζne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let P : Fin d → (V →ₗ[ℂ] V) := fun r =>
    ((d : ℂ)⁻¹) • ∑ j : Fin d, (ζ⁻¹) ^ (r.val * j.val) • (T ^ j.val)
  have hgeom : ∀ (w : ℂ), w ^ d = 1 →
      (∑ j : Fin d, w ^ j.val) = if w = 1 then (d : ℂ) else 0 := by
    intro w hw
    rw [Fin.sum_univ_eq_sum_range (fun j => w ^ j)]
    by_cases hw1 : w = 1
    · subst hw1; simp
    · simp only [hw1, ↓reduceIte]
      have hmul : (w - 1) * ∑ j ∈ Finset.range d, w ^ j = w ^ d - 1 := by
        simpa [mul_comm] using geom_sum_mul w d
      rw [hw, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hw1)
  have hTmod : ∀ a : ℕ, T ^ a = T ^ (a % d) := by
    intro a
    conv_lhs => rw [← Nat.div_add_mod a d, pow_add, pow_mul, hTd, one_pow, one_mul]
  have hζmod : ∀ a : ℕ, ζ ^ a = ζ ^ (a % d) := by
    intro a
    conv_lhs => rw [← Nat.div_add_mod a d, pow_add, pow_mul, hζd, one_pow, one_mul]
  have hTP : ∀ r : Fin d, T * P r = (ζ ^ r.val) • P r := by
    intro r
    have hshift : ∑ j : Fin d, (ζ⁻¹) ^ (r.val * j.val) • (T * T ^ j.val) =
        ∑ j : Fin d, (ζ ^ r.val * (ζ⁻¹) ^ (r.val * ((j.val + 1) % d))) • T ^ ((j.val + 1) % d) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hT1 : T * T ^ j.val = T ^ ((j.val + 1) % d) := by
        rw [← pow_succ', hTmod]
      rw [hT1]
      congr 1
      have hpow : (ζ⁻¹) ^ (r.val * ((j.val + 1) % d)) = (ζ⁻¹) ^ (r.val * (j.val + 1)) := by
        have h1 : (ζ ^ (r.val * ((j.val + 1) % d))) = ζ ^ (r.val * (j.val + 1)) := by
          rw [hζmod (r.val * ((j.val + 1) % d)), hζmod (r.val * (j.val + 1)),
            Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [inv_pow, inv_pow, h1]
      rw [hpow, mul_add, mul_one, pow_add]
      have hcancel : ζ ^ r.val * (ζ⁻¹) ^ r.val = 1 := by
        rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hζne)]
      calc (ζ⁻¹) ^ (r.val * j.val)
          = 1 * (ζ⁻¹) ^ (r.val * j.val) := (one_mul _).symm
        _ = (ζ ^ r.val * (ζ⁻¹) ^ r.val) * (ζ⁻¹) ^ (r.val * j.val) := by rw [hcancel]
        _ = ζ ^ r.val * ((ζ⁻¹) ^ (r.val * j.val) * (ζ⁻¹) ^ r.val) := by ring
    let σ : Fin d ≃ Fin d :=
      { toFun := fun j => ⟨(j.val + 1) % d, Nat.mod_lt _ hd⟩
        invFun := fun j => ⟨(j.val + (d - 1)) % d, Nat.mod_lt _ hd⟩
        left_inv := fun j => by
          ext; dsimp
          have hj : j.val < d := j.isLt
          have hmod : (j.val + 1) % d + (d - 1) ≡ j.val + 1 + (d - 1) [MOD d] :=
            Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
          have h2 : j.val + 1 + (d - 1) = j.val + d := by omega
          rw [Nat.ModEq] at hmod
          rw [hmod, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        right_inv := fun j => by
          ext; dsimp
          have hj : j.val < d := j.isLt
          have hmod : (j.val + (d - 1)) % d + 1 ≡ j.val + (d - 1) + 1 [MOD d] :=
            Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
          have h2 : j.val + (d - 1) + 1 = j.val + d := by omega
          rw [Nat.ModEq] at hmod
          rw [hmod, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
    have hsum_eq := Equiv.sum_comp σ
      (fun j : Fin d => (ζ ^ r.val * (ζ⁻¹) ^ (r.val * j.val)) • T ^ j.val)
    calc T * P r
        = (d : ℂ)⁻¹ • ∑ j : Fin d, (ζ⁻¹) ^ (r.val * j.val) • (T * T ^ j.val) := by
            simp only [P, mul_smul_comm, Finset.mul_sum]
      _ = (d : ℂ)⁻¹ • ∑ j : Fin d, (ζ ^ r.val * (ζ⁻¹) ^ (r.val * (σ j).val)) • T ^ (σ j).val := by
            rw [hshift]; rfl
      _ = (d : ℂ)⁻¹ • ∑ j : Fin d, (ζ ^ r.val * (ζ⁻¹) ^ (r.val * j.val)) • T ^ j.val := by
            rw [hsum_eq]
      _ = (ζ ^ r.val) • P r := by
            simp only [P, Finset.smul_sum, smul_smul]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            congr 1; ring
  have hTkP : ∀ (k : ℕ) (r : Fin d), T ^ k * P r = ((ζ ^ k) ^ r.val) • P r := by
    intro k r
    induction k with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, hTP, smul_smul]
      congr 1
      rw [pow_succ', mul_pow, mul_comm (ζ ^ r.val)]
  have hPidemp : ∀ r : Fin d, P r * P r = P r := by
    intro r
    calc P r * P r
        = (d : ℂ)⁻¹ • ∑ j : Fin d, (ζ⁻¹) ^ (r.val * j.val) • (T ^ j.val * P r) := by
            simp only [P, smul_mul_assoc, Finset.sum_mul]
      _ = (d : ℂ)⁻¹ • ∑ j : Fin d, ((ζ⁻¹) ^ (r.val * j.val) * (ζ ^ j.val) ^ r.val) • P r := by
            congr 1; refine Finset.sum_congr rfl (fun j _ => by rw [hTkP, smul_smul])
      _ = (d : ℂ)⁻¹ • ∑ _j : Fin d, (1 : ℂ) • P r := by
            congr 1; refine Finset.sum_congr rfl (fun j _ => ?_)
            congr 1
            rw [inv_pow, ← pow_mul, mul_comm j.val r.val, inv_mul_cancel₀ (pow_ne_zero _ hζne)]
      _ = P r := by
            rw [Finset.sum_const, Finset.card_fin, one_smul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
              inv_mul_cancel₀ hdC, one_smul]
  have hsumP : ∑ r : Fin d, P r = 1 := by
    simp only [P, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin d,
        (∑ r : Fin d, (ζ⁻¹) ^ (r.val * j.val) • T ^ j.val) =
        if j.val = 0 then (d : ℂ) • (1 : V →ₗ[ℂ] V) else 0 := by
      intro j
      rw [← Finset.sum_smul]
      have hw : (((ζ⁻¹) ^ j.val) ^ d) = 1 := by
        rw [← pow_mul, mul_comm j.val d, pow_mul, inv_pow, hζd, inv_one, one_pow]
      have hrew : (∑ r : Fin d, (ζ⁻¹) ^ (r.val * j.val)) =
          ∑ r : Fin d, ((ζ⁻¹) ^ j.val) ^ r.val := by
        refine Finset.sum_congr rfl (fun r _ => by rw [← pow_mul, mul_comm j.val r.val])
      rw [hrew, hgeom _ hw]
      by_cases hj : j.val = 0
      · simp [hj]
      · have hne1 : (ζ⁻¹) ^ j.val ≠ 1 := by
          intro h1
          have h1' : ζ ^ j.val = 1 := by
            rw [inv_pow, inv_eq_one] at h1; exact h1
          have hdvd : d ∣ j.val := hprim.dvd_of_pow_eq_one j.val h1'
          have h0 : j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd j.isLt
          exact hj h0
        simp only [hj, hne1, ↓reduceIte, zero_smul]
    simp_rw [hinner]
    have h0 : (⟨0, hd⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp [smul_smul, inv_mul_cancel₀ hdC]
    · intro j _ hjne
      have hj0 : j.val ≠ 0 := fun h => hjne (Fin.ext h)
      simp [hj0]
    · intro h; exact absurd h0 h
  refine ⟨fun r => Module.finrank ℂ (LinearMap.range (P r)), fun k => ?_⟩
  have hTk : T ^ k = ∑ r : Fin d, ((ζ ^ k) ^ r.val) • P r := by
    calc T ^ k = T ^ k * 1 := (mul_one _).symm
      _ = T ^ k * ∑ r : Fin d, P r := by rw [hsumP]
      _ = ∑ r : Fin d, T ^ k * P r := Finset.mul_sum _ _ _
      _ = ∑ r : Fin d, ((ζ ^ k) ^ r.val) • P r :=
          Finset.sum_congr rfl (fun r _ => hTkP k r)
  rw [hTk, map_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [map_smul, trace_idempotent_eq_finrank (P r) (hPidemp r), smul_eq_mul, mul_comm]

/-- Proof of Lemma 2.1 (Part 2, `lem:cycbasis`): every rational-valued complex character of a
finite group `G` lies in `CyclicClassFunc G`. -/
theorem rational_char_mem_cyclicClassFunc_proof {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hρ : HasRationalChar ρ) :
    IsCyclicClassFunc (fun g => Classical.choose (hρ g)) := by
  intro g h ⟨x, hx⟩
  suffices hchar : ρ.character g = ρ.character h by
    have hg := Classical.choose_spec (hρ g)
    have hh := Classical.choose_spec (hρ h)
    have hcast : ((Classical.choose (hρ g) : ℚ) : ℂ) = ((Classical.choose (hρ h) : ℚ) : ℂ) := by
      rw [← hg, ← hh, hchar]
    exact Rat.cast_injective hcast
  set g' := x * g * x⁻¹
  have hconj_char : ρ.character g' = ρ.character g := ρ.char_conj g x
  rw [← hconj_char]
  have hzp : Subgroup.zpowers g' = Subgroup.zpowers h := by
    rw [← hx]
    ext y
    constructor
    · intro hy
      rcases Subgroup.mem_zpowers_iff.mp hy with ⟨k, rfl⟩
      refine ⟨g ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩, ?_⟩
      rw [map_zpow]; rfl
    · rintro ⟨u, hu, rfl⟩
      rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
      rw [Subgroup.mem_zpowers_iff]
      refine ⟨k, ?_⟩
      rw [map_zpow]; rfl
  set d := orderOf g'
  have hd : 0 < d := orderOf_pos g'
  have hmem_h : h ∈ Subgroup.zpowers g' := by rw [hzp]; exact Subgroup.mem_zpowers h
  have hmem_g' : g' ∈ Subgroup.zpowers h := by rw [← hzp]; exact Subgroup.mem_zpowers g'
  have hpow_ex : ∀ a b : G, b ∈ Subgroup.zpowers a → 0 < orderOf a →
      ∃ k : ℕ, a ^ k = b := by
    intro a b hb ha
    rcases Subgroup.mem_zpowers_iff.mp hb with ⟨z, rfl⟩
    refine ⟨(z % (orderOf a : ℤ)).toNat, ?_⟩
    have hmod_nonneg : 0 ≤ z % (orderOf a : ℤ) := Int.emod_nonneg z (Nat.cast_ne_zero.mpr ha.ne')
    have hdiv : z = (orderOf a : ℤ) * (z / (orderOf a : ℤ)) + z % (orderOf a : ℤ) :=
      (Int.mul_ediv_add_emod z (orderOf a : ℤ)).symm
    conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
    rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg]
  obtain ⟨k, hk⟩ := hpow_ex g' h hmem_h hd
  obtain ⟨m, hm⟩ := hpow_ex h g' hmem_g' (orderOf_pos h)
  have hcop : Nat.Coprime k d := by
    by_cases hd1 : d = 1
    · simp [hd1]
    · have hg1 : g' ^ (k * m) = g' ^ 1 := by
        rw [pow_mul, hk, hm, pow_one]
      have hmod1 : k * m ≡ 1 [MOD d] := (pow_eq_pow_iff_modEq (x := g')).mp hg1
      have hkm_ge : 1 ≤ k * m := by
        by_contra h0
        have hkm0 : k * m = 0 := by omega
        rw [hkm0] at hmod1
        have hdvd1 : d ∣ 1 := Nat.modEq_zero_iff_dvd.mp hmod1.symm
        exact hd1 (Nat.dvd_one.mp hdvd1)
      have hdvd : d ∣ k * m - 1 := (Nat.modEq_iff_dvd' hkm_ge).mp hmod1.symm
      rcases hdvd with ⟨t, ht⟩
      have hbez : k * m = 1 + d * t := by omega
      rw [Nat.coprime_iff_gcd_eq_one]
      have hgcd_dvd_1 : Nat.gcd k d ∣ 1 := by
        have h1 : Nat.gcd k d ∣ k * m := dvd_mul_of_dvd_left (Nat.gcd_dvd_left k d) m
        have h2 : Nat.gcd k d ∣ d * t := dvd_mul_of_dvd_left (Nat.gcd_dvd_right k d) t
        rw [hbez] at h1
        exact (Nat.dvd_add_left h2).mp h1
      exact Nat.dvd_one.mp hgcd_dvd_1
  have hTd : (ρ g') ^ d = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  obtain ⟨m_coeff, hm_tr⟩ := trace_pow_eq_sum_roots (ρ g') hd hTd
  set q : ℚ := Classical.choose (hρ g')
  have hq_eq : ρ.character g' = (q : ℂ) := Classical.choose_spec (hρ g')
  let P : Polynomial ℚ :=
    (∑ r : Fin d, Polynomial.C (m_coeff r : ℚ) * Polynomial.X ^ r.val) - Polynomial.C q
  have hP_eval : ∀ z : ℂ, Polynomial.aeval z P =
      (∑ r : Fin d, (m_coeff r : ℂ) * z ^ r.val) - (q : ℂ) := by
    intro z
    simp [P, map_sub, map_sum, map_mul, map_pow]
  have hP_zero_ζ : Polynomial.aeval ζ P = 0 := by
    rw [hP_eval ζ]
    have h1 := hm_tr 1
    simp only [pow_one] at h1
    change (∑ r : Fin d, (m_coeff r : ℂ) * ζ ^ r.val) - (q : ℂ) = 0
    have hchar1 : LinearMap.trace ℂ V (ρ g') = ρ.character g' := rfl
    rw [← h1, hchar1, hq_eq, sub_self]
  have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  have : NeZero (d : ℚ) := ⟨Nat.cast_ne_zero.mpr hd.ne'⟩
  have : NeZero (d : ℂ) := ⟨Nat.cast_ne_zero.mpr hd.ne'⟩
  have hminpoly : minpoly ℚ ζ = Polynomial.cyclotomic d ℚ :=
    (hprim.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hd)).symm
  have hdvdP : Polynomial.cyclotomic d ℚ ∣ P := by
    rw [← hminpoly]
    exact minpoly.dvd ℚ ζ hP_zero_ζ
  have hprim_k : IsPrimitiveRoot (ζ ^ k) d := hprim.pow_of_coprime k hcop
  have hcyc_zero_k : Polynomial.aeval (ζ ^ k) (Polynomial.cyclotomic d ℚ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hprim_k.isRoot_cyclotomic hd
  have hP_zero_k : Polynomial.aeval (ζ ^ k) P = 0 := by
    rcases hdvdP with ⟨Q, hQ⟩
    rw [hQ, map_mul, hcyc_zero_k, zero_mul]
  rw [hP_eval (ζ ^ k), sub_eq_zero] at hP_zero_k
  have htr_k : ρ.character h = ∑ r : Fin d, (m_coeff r : ℂ) * (ζ ^ k) ^ r.val := by
    rw [← hk]
    have h1 := hm_tr k
    rw [← map_pow] at h1
    exact h1
  rw [htr_k, hP_zero_k, ← hq_eq]

/-- For any finite-dimensional complex representation `ρ` of a finite group `G`,
`ρ.character g⁻¹ = starRingEnd ℂ (ρ.character g)`. -/
theorem char_inv_eq_conj {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G) :
    ρ.character g⁻¹ = starRingEnd ℂ (ρ.character g) := by
  set d := orderOf g
  have hd : 0 < d := orderOf_pos g
  have hTd : (ρ g) ^ d = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  obtain ⟨m, hm⟩ := trace_pow_eq_sum_roots (ρ g) hd hTd
  have hginv : g⁻¹ = g ^ (d - 1) := by
    apply inv_eq_of_mul_eq_one_right
    have : g * g ^ (d - 1) = g ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    rw [this, pow_orderOf_eq_one]
  have htr_g : ρ.character g = ∑ r : Fin d, (m r : ℂ) * ζ ^ r.val := by
    simpa [Representation.character] using hm 1
  have htr_inv : ρ.character g⁻¹ = ∑ r : Fin d, (m r : ℂ) * (ζ ^ (d - 1)) ^ r.val := by
    rw [hginv]
    have h1 := hm (d - 1)
    rw [← map_pow] at h1
    exact h1
  have hζ_conj : starRingEnd ℂ ζ = ζ ^ (d - 1) := by
    have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
    have hζd : ζ ^ d = 1 := hprim.pow_eq_one
    have hmul : ζ ^ (d - 1) * ζ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hd, hζd]
    have hnorm : starRingEnd ℂ ζ * ζ = 1 := by
      have harg : (2 * Real.pi * Complex.I / (d : ℂ)) = ((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [show ζ = Complex.exp (((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I) by rw [← harg]]
      rw [← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add,
        neg_add_cancel, Complex.exp_zero]
    have hζne : ζ ≠ 0 := Complex.exp_ne_zero _
    exact mul_right_cancel₀ hζne (hnorm.trans hmul.symm)
  rw [htr_inv, htr_g, map_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [map_mul, map_natCast, map_pow, hζ_conj]

/-- Proof of Lemma 2.1 (Integral Induction Corollary): clearing denominators from the `ℚ`-basis
expansion yields `n > 0` and `a : CycConjClass G → ℤ` with `n · χ_ρ = ∑ a_C · permChar C`. -/
theorem rational_char_int_linear_comb_perm_proof {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hρ : HasRationalChar ρ) :
    ∃ (n : ℕ) (a : CycConjClass G → ℤ),
      0 < n ∧
      ∀ g : G,
        (n : ℂ) * ρ.character g =
          ∑ c : CycConjClass G, (a c : ℂ) * (permChar (cycClassRep c).1 g : ℂ) := by
  classical
  let f : CyclicClassFunc G :=
    ⟨fun g => Classical.choose (hρ g), rational_char_mem_cyclicClassFunc_proof ρ hρ⟩
  have hbasis := cyclic_perm_chars_basis_proof G
  let b : Module.Basis (CycConjClass G) ℚ (CyclicClassFunc G) :=
    Module.Basis.mk hbasis.1 (le_of_eq hbasis.2.symm)
  let q : CycConjClass G → ℚ := fun c => b.repr f c
  have hf_sum : ∑ c : CycConjClass G, q c • permCharElem c = f := by
    have h1 := b.sum_repr f
    simpa [q, b, Module.Basis.mk_apply] using h1
  let n : ℕ := ∏ c : CycConjClass G, (q c).den
  have hn_pos : 0 < n := Finset.prod_pos (fun c _ => (q c).pos)
  let a : CycConjClass G → ℤ := fun c =>
    (q c).num * ((∏ d ∈ Finset.univ.erase c, (q d).den : ℕ) : ℤ)
  refine ⟨n, a, hn_pos, fun g => ?_⟩
  have hq_eval : (Classical.choose (hρ g) : ℚ) =
      ∑ c : CycConjClass G, q c * permChar (cycClassRep c).1 g := by
    have := congrArg (fun x : CyclicClassFunc G => x.1 g) hf_sum
    simpa [f, permCharElem, Finset.sum_apply] using this.symm
  have hq_mul : (n : ℚ) * Classical.choose (hρ g) =
      ∑ c : CycConjClass G, (a c : ℚ) * permChar (cycClassRep c).1 g := by
    rw [hq_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [← mul_assoc]
    congr 1
    have hsplit : (n : ℚ) = ((q c).den : ℚ) * ((∏ d ∈ Finset.univ.erase c, (q d).den : ℕ) : ℚ) := by
      simp only [n]
      rw [← Finset.mul_prod_erase Finset.univ (fun d => (q d).den) (Finset.mem_univ c),
        Nat.cast_mul]
    rw [hsplit]
    have hq_eq : ((q c).den : ℚ) * q c = ((q c).num : ℚ) := by
      rw [mul_comm, Rat.mul_den_eq_num]
    calc ((q c).den : ℚ) * ((∏ d ∈ Finset.univ.erase c, (q d).den : ℕ) : ℚ) * q c
        = (((q c).den : ℚ) * q c) * ((∏ d ∈ Finset.univ.erase c, (q d).den : ℕ) : ℚ) := by ring
      _ = ((q c).num : ℚ) * ((∏ d ∈ Finset.univ.erase c, (q d).den : ℕ) : ℚ) := by rw [hq_eq]
      _ = (a c : ℚ) := by simp [a]
  have hC := congrArg (fun x : ℚ => (x : ℂ)) hq_mul
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum, Rat.cast_intCast] at hC
  rw [Classical.choose_spec (hρ g)]
  exact hC

/-! ### Character Rigidity (`equiv_of_character_eq`), Frobenius Reciprocity & Induced Characters -/

/-- Character of binary direct sum `prodRep ρ₁ ρ₂` is the sum of characters. -/
theorem prodRep_character {G V₁ V₂ : Type} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) (g : G) :
    (prodRep ρ₁ ρ₂).character g = ρ₁.character g + ρ₂.character g :=
  trace_prodMap_eq (ρ₁ g) (ρ₂ g)

/-- Character of a finite direct sum `directSumRep` is the sum of characters. -/
theorem directSumRep_character {G ι : Type} [Group G] [Fintype ι]
    (V : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) (g : G) :
    (directSumRep V ρ).character g = ∑ i : ι, (ρ i).character g := by
  classical
  let bV : ∀ i, Module.Basis (Fin (Module.finrank ℂ (V i))) ℂ (V i) :=
    fun i => Module.finBasis ℂ (V i)
  let bPi : Module.Basis (Σ i : ι, Fin (Module.finrank ℂ (V i))) ℂ (∀ i, V i) :=
    Pi.basis (fun i => bV i)
  change LinearMap.trace ℂ (∀ i, V i) (directSumRep V ρ g) = ∑ i : ι, LinearMap.trace ℂ (V i) (ρ i g)
  rw [LinearMap.trace_eq_matrix_trace ℂ bPi, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [LinearMap.trace_eq_matrix_trace ℂ (bV i), Matrix.trace]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [LinearMap.toMatrix_apply, bPi, Pi.basis_apply, directSumRep]

/-- Character of the permutation representation `ofMulAction ℂ G (G ⧸ C)` equals `permChar C`. -/
theorem ofMulAction_character_eq_permChar {G : Type} [Group G] [Fintype G]
    (C : Subgroup G) (g : G) :
    (Representation.ofMulAction ℂ G (G ⧸ C)).character g = (permChar C g : ℂ) := by
  classical
  let b : Module.Basis (G ⧸ C) ℂ (MonoidAlgebra ℂ (G ⧸ C)) :=
    { repr :=
        { toFun := fun x => Finsupp.equivFunOnFinite.symm (fun q => x.coeff q)
          invFun := fun f => ∑ q : G ⧸ C, MonoidAlgebra.single q (f q)
          left_inv := fun x => by ext q; simp
          right_inv := fun f => by ext q; simp
          map_add' := fun x y => by ext q; simp
          map_smul' := fun c x => by ext q; simp } }
  change LinearMap.trace ℂ (MonoidAlgebra ℂ (G ⧸ C)) (Representation.ofMulAction ℂ G (G ⧸ C) g) =
    (permChar C g : ℂ)
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have hdiag : ∀ q : G ⧸ C,
      LinearMap.toMatrix b b (Representation.ofMulAction ℂ G (G ⧸ C) g) q q =
        if g • q = q then (1 : ℂ) else 0 := by
    intro q
    rw [LinearMap.toMatrix_apply]
    have hbq : b q = MonoidAlgebra.single q (1 : ℂ) := by
      simp [b]
      ext r
      by_cases hqr : q = r <;> simp [hqr, Finsupp.single_apply]
    rw [hbq]
    have hact : Representation.ofMulAction ℂ G (G ⧸ C) g (MonoidAlgebra.single q (1 : ℂ)) =
        MonoidAlgebra.single (g • q) (1 : ℂ) := by
      simp [Representation.ofMulAction_single]
    rw [hact]
    simp [b, Finsupp.single_apply, eq_comm]
  simp only [Matrix.diag_apply, hdiag, Finset.sum_boole]
  unfold permChar
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

/-- Character of `complexifyRep ρQ` equals the rational character `ρQ.character` coerced to `ℂ`. -/
theorem complexifyRep_character_eq {G V : Type} [Group G]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρQ : Representation ℚ G V) (g : G) :
    (complexifyRep ρQ).character g = ((ρQ.character g : ℚ) : ℂ) := by
  change LinearMap.trace ℂ (ℂ ⊗[ℚ] V) (LinearMap.baseChange ℂ (ρQ g)) =
    ((LinearMap.trace ℚ V (ρQ g) : ℚ) : ℂ)
  simp [LinearMap.trace_baseChange]

/-- Every complexified `ℚ`-representation has a rational-valued character. -/
theorem complexifyRep_hasRationalChar {G V : Type} [Group G]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρQ : Representation ℚ G V) :
    HasRationalChar (complexifyRep ρQ) :=
  fun g => ⟨ρQ.character g, complexifyRep_character_eq ρQ g⟩

/-- For any complexified `ℚ`-representation `V_ℂ`, `V_ℂ.character g⁻¹ = V_ℂ.character g`. -/
theorem complexifyRep_character_inv {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρQ : Representation ℚ G V) (g : G) :
    (complexifyRep ρQ).character g⁻¹ = (complexifyRep ρQ).character g := by
  have hrat := complexifyRep_hasRationalChar ρQ
  have hcyc := rational_char_mem_cyclicClassFunc_proof (complexifyRep ρQ) hrat
  have hzp : Subgroup.map (MulAut.conj (1 : G)).toMonoidHom (Subgroup.zpowers g⁻¹) =
      Subgroup.zpowers g := by
    have h1 : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G := by ext x; simp
    rw [h1, Subgroup.map_id, Subgroup.zpowers_inv]
  have hchoose : Classical.choose (hrat g⁻¹) = Classical.choose (hrat g) :=
    hcyc g⁻¹ g ⟨1, hzp⟩
  rw [Classical.choose_spec (hrat g⁻¹), Classical.choose_spec (hrat g), hchoose]

/-- Multiplicity `m(ρ) = dim_ℂ Hom_G(ρ, V_ℂ)` is invariant under duals when `V_ℂ` is defined
over `ℚ` (`m(ρ^∨) = m(ρ)`). -/
theorem finrank_intertwining_dual_eq {G VQ W : Type} [Group G] [Fintype G]
    [AddCommGroup VQ] [Module ℚ VQ] [FiniteDimensional ℚ VQ]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρQ : Representation ℚ G VQ) (ρ : Representation ℂ G W) :
    Module.finrank ℂ (Representation.IntertwiningMap ρ.dual (complexifyRep ρQ)) =
      Module.finrank ℂ (Representation.IntertwiningMap ρ (complexifyRep ρQ)) := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  have h1 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ.dual (complexifyRep ρQ)
  have h2 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ (complexifyRep ρQ)
  have hsum : (∑ g : G, (complexifyRep ρQ).character g * ρ.dual.character g⁻¹) =
      ∑ g : G, (complexifyRep ρQ).character g * ρ.character g⁻¹ := by
    refine Fintype.sum_equiv (Equiv.inv G) _ _ (fun g => ?_)
    simp only [Equiv.inv_apply, Representation.char_dual, inv_inv]
    rw [complexifyRep_character_inv ρQ g]
  have hcast : (Module.finrank ℂ (Representation.IntertwiningMap ρ.dual (complexifyRep ρQ)) : ℂ) =
      (Module.finrank ℂ (Representation.IntertwiningMap ρ (complexifyRep ρQ)) : ℂ) := by
    rw [← h1, ← h2, hsum]
  exact Nat.cast_injective hcast

/-- Splitting a subrepresentation `S ≤ ρ` via Maschke's theorem gives a `G`-equivariant
isomorphism `ρ ≃_G S × T` with `T` a complementary subrepresentation. -/
private lemma split_subrep {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} (S : Subrepresentation ρ) :
    ∃ (T : Subrepresentation ρ), Nonempty (ρ.Equiv (prodRep S.toRepresentation T.toRepresentation)) := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  have hsemi : Representation.IsSemisimpleRepresentation ρ := inferInstance
  obtain ⟨T, hcompl⟩ := hsemi.exists_isCompl S
  have hcomplSub : IsCompl S.toSubmodule T.toSubmodule := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]
      have h0 : (S ⊓ T).toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hcompl.inf_eq_bot
      exact h0
    · rw [codisjoint_iff]
      have h1 : (S ⊔ T).toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule hcompl.sup_eq_top
      exact h1
  let e : (S.toSubmodule × T.toSubmodule) ≃ₗ[ℂ] V :=
    Submodule.prodEquivOfIsCompl S.toSubmodule T.toSubmodule hcomplSub
  refine ⟨T, ⟨{
    toLinearEquiv := e.symm
    isIntertwining' := fun g => by
      apply LinearMap.ext
      intro v
      apply e.injective
      change e (e.symm (ρ g v)) = e ((prodRep S.toRepresentation T.toRepresentation g) (e.symm v))
      rw [e.apply_symm_apply]
      obtain ⟨⟨s, t⟩, rfl⟩ := e.surjective v
      rw [e.symm_apply_apply]
      change ρ g (s.1 + t.1) = (ρ g s.1) + (ρ g t.1)
      exact map_add (ρ g) s.1 t.1
  }⟩⟩

/-- Every nonzero finite-dimensional complex representation of a finite group contains an
irreducible subrepresentation (minimizing positive `finrank`). -/
private lemma exists_irreducible_subrep {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hpos : 0 < Module.finrank ℂ V) :
    ∃ S : Subrepresentation ρ, Representation.IsIrreducible S.toRepresentation := by
  classical
  let P : ℕ → Prop := fun n =>
    0 < n ∧ ∃ S : Subrepresentation ρ, Module.finrank ℂ S.toSubmodule = n
  have hex : ∃ n, P n := ⟨Module.finrank ℂ V, hpos, ⊤, by
    change Module.finrank ℂ (⊤ : Submodule ℂ V) = Module.finrank ℂ V
    exact finrank_top ℂ V⟩
  let n₀ := Nat.find hex
  obtain ⟨hn₀_pos, S, hS_rank⟩ := Nat.find_spec hex
  refine ⟨S, ?_⟩
  have hS_nontriv : Nontrivial S.toSubmodule := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have := Module.finrank_zero_of_subsingleton (R := ℂ) (M := S.toSubmodule)
    omega
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  have : Nontrivial (Submodule (MonoidAlgebra ℂ G) S.toRepresentation.asModule) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro hbt
    obtain ⟨x, hx⟩ := exists_ne (0 : S.toSubmodule)
    have hmem : (S.toRepresentation.asModuleEquiv.symm x) ∈ (⊥ : Submodule (MonoidAlgebra ℂ G) S.toRepresentation.asModule) := by
      rw [hbt]; trivial
    rw [Submodule.mem_bot] at hmem
    exact hx (S.toRepresentation.asModuleEquiv.symm.injective (by simpa using hmem))
  refine { eq_bot_or_eq_top := fun M => ?_ }
  let M_sub : Subrepresentation S.toRepresentation :=
    (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := S.toRepresentation)).symm M
  let M_in_ρ : Subrepresentation ρ :=
    { toSubmodule := M_sub.toSubmodule.map S.toSubmodule.subtype
      apply_mem_toSubmodule := fun g _ hy => by
        rcases hy with ⟨x, hx, rfl⟩
        exact ⟨S.toRepresentation g x, M_sub.apply_mem_toSubmodule g hx, rfl⟩ }
  by_cases hM0 : M_in_ρ.toSubmodule = ⊥
  · left
    have hbot : M_sub.toSubmodule = ⊥ := by
      ext x
      constructor
      · intro hx
        have : (x : V) ∈ M_in_ρ.toSubmodule := ⟨x, hx, rfl⟩
        rw [hM0, Submodule.mem_bot] at this
        exact Subtype.ext this
      · intro hx
        rw [Submodule.mem_bot] at hx
        subst hx
        exact Submodule.zero_mem _
    exact (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := S.toRepresentation)).symm.injective
      (by ext x; exact SetLike.ext_iff.mp hbot x)
  · right
    have hM_pos : 0 < Module.finrank ℂ M_in_ρ.toSubmodule := by
      rw [Module.finrank_pos_iff]
      exact Submodule.nontrivial_iff_ne_bot.mpr hM0
    have hM_le_S : M_in_ρ.toSubmodule ≤ S.toSubmodule := by
      rintro _ ⟨x, _, rfl⟩; exact x.2
    have hM_rank_le : Module.finrank ℂ M_in_ρ.toSubmodule ≤ n₀ := by
      change Module.finrank ℂ M_in_ρ.toSubmodule ≤ Nat.find hex
      rw [← hS_rank]
      exact Submodule.finrank_mono hM_le_S
    have hM_rank_ge : n₀ ≤ Module.finrank ℂ M_in_ρ.toSubmodule :=
      Nat.find_min' hex ⟨hM_pos, M_in_ρ, rfl⟩
    have hM_eq_S : M_in_ρ.toSubmodule = S.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hM_le_S (by omega)
    have htop : M_sub.toSubmodule = ⊤ := by
      ext x
      constructor
      · intro _; trivial
      · intro _
        have hx : (x : V) ∈ M_in_ρ.toSubmodule := by rw [hM_eq_S]; exact x.2
        rcases hx with ⟨y, hy, hyx⟩
        have : y = x := Subtype.ext hyx
        rwa [← this]
    exact (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := S.toRepresentation)).symm.injective
      (by ext x; exact SetLike.ext_iff.mp htop x)

/-- Proof of Character Rigidity (`equiv_of_character_eq`): over `ℂ`, two finite-dimensional
representations of a finite group with identical characters are isomorphic. -/
theorem equiv_of_character_eq_proof {G V₁ V₂ : Type} [Group G] [Fintype G]
    [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂)
    (hchar : ρ₁.character = ρ₂.character) :
    Nonempty (ρ₁.Equiv ρ₂) := by
  suffices ∀ n : ℕ, ∀ {W₁ W₂ : Type} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
      [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
      (σ₁ : Representation ℂ G W₁) (σ₂ : Representation ℂ G W₂),
      Module.finrank ℂ W₁ = n → σ₁.character = σ₂.character → Nonempty (σ₁.Equiv σ₂) by
    exact this (Module.finrank ℂ V₁) ρ₁ ρ₂ rfl hchar
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W₁ W₂ _ _ _ _ _ _ σ₁ σ₂ hn hch
    have hrank2 : Module.finrank ℂ W₂ = n := by
      have h1 := congrFun hch 1
      rw [σ₁.char_one, σ₂.char_one, hn] at h1
      exact (Nat.cast_injective h1).symm
    by_cases hn0 : n = 0
    · subst hn0
      have : Subsingleton W₁ := Module.finrank_zero_iff.mp hn
      have : Subsingleton W₂ := Module.finrank_zero_iff.mp hrank2
      exact ⟨{
        toLinearEquiv :=
          { toFun := fun _ => 0
            invFun := fun _ => 0
            left_inv := fun _ => Subsingleton.elim _ _
            right_inv := fun _ => Subsingleton.elim _ _
            map_add' := fun _ _ => (add_zero 0).symm
            map_smul' := fun _ _ => (smul_zero _).symm }
        isIntertwining' := fun _ => by ext x; exact Subsingleton.elim _ _
      }⟩
    · have hpos : 0 < Module.finrank ℂ W₁ := by omega
      obtain ⟨S, hSirr⟩ := exists_irreducible_subrep σ₁ hpos
      have : Representation.IsIrreducible S.toRepresentation := hSirr
      obtain ⟨T₁, ⟨e₁⟩⟩ := split_subrep S
      have : Invertible (Nat.card G : ℂ) :=
        invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
      have hhom_eq : Module.finrank ℂ (Representation.IntertwiningMap S.toRepresentation σ₂) =
          Module.finrank ℂ (Representation.IntertwiningMap S.toRepresentation σ₁) := by
        have ha := Representation.card_inv_mul_sum_char_mul_char_eq_finrank S.toRepresentation σ₂
        have hb := Representation.card_inv_mul_sum_char_mul_char_eq_finrank S.toRepresentation σ₁
        rw [hch] at hb
        exact Nat.cast_injective (ha.symm.trans hb)
      let inclS : Representation.IntertwiningMap S.toRepresentation σ₁ :=
        { toLinearMap := S.toSubmodule.subtype
          isIntertwining' := fun _ => rfl }
      have : Nontrivial S.toSubmodule := by
        have hsimp : IsSimpleModule (MonoidAlgebra ℂ G) S.toRepresentation.asModule :=
          (Representation.irreducible_iff_isSimpleModule_asModule (ρ := S.toRepresentation)).mp hSirr
        have : Nontrivial S.toRepresentation.asModule := hsimp.nontrivial
        obtain ⟨a, b, hab⟩ := exists_pair_ne S.toRepresentation.asModule
        exact ⟨⟨S.toRepresentation.asModuleEquiv a, S.toRepresentation.asModuleEquiv b,
          fun h => hab (S.toRepresentation.asModuleEquiv.injective h)⟩⟩
      have hincl_ne : inclS ≠ 0 := by
        intro h0
        obtain ⟨x, hx⟩ := exists_ne (0 : S.toSubmodule)
        have hfx : inclS x = 0 := by rw [h0]; rfl
        exact hx (Subtype.ext hfx)
      have hhom1_pos : 0 < Module.finrank ℂ (Representation.IntertwiningMap S.toRepresentation σ₁) :=
        Module.finrank_pos_iff.mpr ⟨⟨inclS, 0, hincl_ne⟩⟩
      have hhom2_pos : 0 < Module.finrank ℂ (Representation.IntertwiningMap S.toRepresentation σ₂) := by
        rwa [hhom_eq]
      have : Nontrivial (Representation.IntertwiningMap S.toRepresentation σ₂) :=
        Module.finrank_pos_iff.mp hhom2_pos
      obtain ⟨f, hf_ne⟩ := exists_ne (0 : Representation.IntertwiningMap S.toRepresentation σ₂)
      have hf_inj : Function.Injective f.toLinearMap :=
        (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf_ne
      let eS : S.toRepresentation.Equiv f.range.toRepresentation :=
        { toLinearEquiv := LinearEquiv.ofInjective f.toLinearMap hf_inj
          isIntertwining' := fun g => by
            apply LinearMap.ext; intro x
            apply Subtype.ext
            exact congrArg (fun l : S.toSubmodule →ₗ[ℂ] W₂ => l x) (f.isIntertwining' g) }
      obtain ⟨T₂, ⟨e₂⟩⟩ := split_subrep f.range
      have hcharT : T₁.toRepresentation.character = T₂.toRepresentation.character := by
        funext g
        have hc1 : σ₁.character g = S.toRepresentation.character g + T₁.toRepresentation.character g := by
          rw [Representation.char_iso e₁, prodRep_character]
        have hc2 : σ₂.character g = f.range.toRepresentation.character g + T₂.toRepresentation.character g := by
          rw [Representation.char_iso e₂, prodRep_character]
        have hcS : S.toRepresentation.character g = f.range.toRepresentation.character g :=
          congrFun (Representation.char_iso eS) g
        have hcg : σ₁.character g = σ₂.character g := congrFun hch g
        rw [hc1, hc2, hcS] at hcg
        exact add_left_cancel hcg
      have hS_pos : 0 < Module.finrank ℂ S.toSubmodule := Module.finrank_pos_iff.mpr inferInstance
      have hrank_T1 : Module.finrank ℂ T₁.toSubmodule < n := by
        have he1_rank := e₁.toLinearEquiv.finrank_eq
        rw [Module.finrank_prod, hn] at he1_rank
        omega
      obtain ⟨eT⟩ := ih (Module.finrank ℂ T₁.toSubmodule) hrank_T1
        T₁.toRepresentation T₂.toRepresentation rfl hcharT
      let eProd : (prodRep S.toRepresentation T₁.toRepresentation).Equiv
          (prodRep f.range.toRepresentation T₂.toRepresentation) :=
        { toLinearEquiv := LinearEquiv.prodCongr eS.toLinearEquiv eT.toLinearEquiv
          isIntertwining' := fun g => by
            apply LinearMap.ext; intro ⟨s, t⟩
            exact Prod.ext
              (congrArg (fun l : S.toSubmodule →ₗ[ℂ] f.range.toSubmodule => l s) (eS.isIntertwining' g))
              (congrArg (fun l : T₁.toSubmodule →ₗ[ℂ] T₂.toSubmodule => l t) (eT.isIntertwining' g)) }
      exact ⟨e₁.trans (eProd.trans e₂.symm)⟩

/-- Helper expansion of `x : MonoidAlgebra ℂ α` as a finite sum of singles when `α` is finite. -/
lemma monoidAlgebra_eq_sum_single {α : Type} [Fintype α] (x : MonoidAlgebra ℂ α) :
    x = ∑ a : α, MonoidAlgebra.single a (x.coeff a) := by
  ext b; simp

/-- Action of `Representation.leftRegular ℂ G h` on a single basis element `MonoidAlgebra.single g c`. -/
lemma leftRegular_single_apply {G : Type} [Group G] (h g : G) (c : ℂ) :
    Representation.leftRegular ℂ G h (MonoidAlgebra.single g c) = MonoidAlgebra.single (h * g) c := by
  simp [Representation.leftRegular]

/-- Coefficient of `MonoidAlgebra.single a c` at `a`. -/
lemma coeff_single_self {α : Type} (a : α) (c : ℂ) :
    (MonoidAlgebra.single a c).coeff a = c := by
  simp

/-- Coefficient of `MonoidAlgebra.single a c` at `b ≠ a`. -/
lemma coeff_single_ne {α : Type} {a b : α} (h : a ≠ b) (c : ℂ) :
    (MonoidAlgebra.single a c).coeff b = 0 := by
  simp [h]

/-- Coefficient formula for `Representation.leftRegular ℂ G h`. -/
lemma leftRegular_coeff {G : Type} [Group G] [Fintype G]
    (h g : G) (x : MonoidAlgebra ℂ G) :
    (Representation.leftRegular ℂ G h x).coeff g = x.coeff (h⁻¹ * g) := by
  classical
  conv_lhs => rw [monoidAlgebra_eq_sum_single x]
  rw [map_sum]
  simp only [leftRegular_single_apply, MonoidAlgebra.coeff_sum]
  rw [Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single (h⁻¹ * g)]
  · rw [mul_inv_cancel_left]; exact coeff_single_self g (x.coeff (h⁻¹ * g))
  · intro y _ hy
    have hne : h * y ≠ g := fun heq => hy (by rw [← heq]; group)
    exact coeff_single_ne hne (x.coeff y)
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Pointwise additivity of `MonoidAlgebra.coeff`. -/
lemma coeff_add_apply {α : Type} (x₁ x₂ : MonoidAlgebra ℂ α) (a : α) :
    (x₁ + x₂).coeff a = x₁.coeff a + x₂.coeff a := rfl

/-- Pointwise scalar multiplication of `MonoidAlgebra.coeff`. -/
lemma coeff_smul_apply {α : Type} (c : ℂ) (x : MonoidAlgebra ℂ α) (a : α) :
    (c • x).coeff a = c * x.coeff a := rfl

/-- Frobenius reciprocity on finite-dimensional `ℂ`-representations (for finite `G`):
`IntertwiningMap (ind H.subtype τ) V ≃ₗ[ℂ] IntertwiningMap τ (V.comp H.subtype)`. -/
noncomputable def frobeniusReciprocityEquiv {G W V : Type} [Group G] [Fintype G]
    (H : Subgroup G)
    [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ H W) (ρ : Representation ℂ G V) :
    Representation.IntertwiningMap (Representation.ind H.subtype τ) ρ ≃ₗ[ℂ]
      Representation.IntertwiningMap τ (ρ.comp H.subtype) where
  toFun f :=
    { toLinearMap := f.toLinearMap.comp (Representation.IndV.mk H.subtype τ 1)
      isIntertwining' := fun h => by
        apply LinearMap.ext; intro w
        change f (Representation.IndV.mk H.subtype τ 1 (τ h w)) =
          ρ h.1 (f (Representation.IndV.mk H.subtype τ 1 w))
        have hmk : Representation.IndV.mk H.subtype τ 1 (τ h w) =
            Representation.ind H.subtype τ h.1 (Representation.IndV.mk H.subtype τ 1 w) := by
          rw [Representation.ind_mk, one_mul]
          have hcoinv := Representation.Coinvariants.mk_self_apply
            (Representation.tprod ((Representation.leftRegular ℂ G).comp H.subtype) τ)
            h (MonoidAlgebra.single h.1⁻¹ (1 : ℂ) ⊗ₜ[ℂ] w)
          simpa [Representation.IndV.mk, leftRegular_single_apply] using hcoinv
        rw [hmk]
        exact congrArg (fun l => l (Representation.IndV.mk H.subtype τ 1 w)) (f.isIntertwining' h.1) }
  invFun φ :=
    let L : Representation.IndV H.subtype τ →ₗ[ℂ] V :=
      Representation.Coinvariants.lift _
        (TensorProduct.lift
          { toFun := fun x =>
              { toFun := fun w => ∑ g : G, x.coeff g • ρ g⁻¹ (φ w)
                map_add' := fun w₁ w₂ => by
                  simp only [map_add, smul_add, Finset.sum_add_distrib]
                map_smul' := fun c w => by
                  change ∑ g : G, x.coeff g • ρ g⁻¹ (φ (c • w)) =
                    c • ∑ g : G, x.coeff g • ρ g⁻¹ (φ w)
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl (fun g _ => ?_)
                  rw [map_smul, map_smul, smul_comm] }
            map_add' := fun x₁ x₂ => by
              apply LinearMap.ext; intro w
              change ∑ g : G, (x₁.coeff g + x₂.coeff g) • ρ g⁻¹ (φ w) =
                (∑ g : G, x₁.coeff g • ρ g⁻¹ (φ w)) + ∑ g : G, x₂.coeff g • ρ g⁻¹ (φ w)
              simp_rw [add_smul]
              exact Finset.sum_add_distrib
            map_smul' := fun c x => by
              apply LinearMap.ext; intro w
              change ∑ g : G, (c * x.coeff g) • ρ g⁻¹ (φ w) =
                c • ∑ g : G, x.coeff g • ρ g⁻¹ (φ w)
              simp_rw [mul_smul]
              exact Finset.smul_sum.symm })
        (fun h => by
          apply TensorProduct.ext'
          intro x w
          change ∑ g : G, (Representation.leftRegular ℂ G h.1 x).coeff g • ρ g⁻¹ (φ (τ h w)) =
            ∑ g : G, x.coeff g • ρ g⁻¹ (φ w)
          simp_rw [leftRegular_coeff]
          refine Fintype.sum_equiv (Equiv.mulLeft h.1).symm _ _ (fun g => ?_)
          change x.coeff (h.1⁻¹ * g) • ρ g⁻¹ (φ (τ h w)) =
            x.coeff (h.1⁻¹ * g) • ρ (h.1⁻¹ * g)⁻¹ (φ w)
          have hφ : φ (τ h w) = ρ h.1 (φ w) :=
            congrArg (fun l => l w) (φ.isIntertwining' h)
          rw [hφ, mul_inv_rev, inv_inv, map_mul ρ]
          rfl)
    { toLinearMap := L
      isIntertwining' := fun g => by
        classical
        apply Representation.IndV.hom_ext
        intro x; apply LinearMap.ext; intro w
        change L (Representation.ind H.subtype τ g (Representation.IndV.mk H.subtype τ x w)) =
          ρ g (L (Representation.IndV.mk H.subtype τ x w))
        rw [Representation.ind_mk]
        change ∑ y : G, (MonoidAlgebra.single (x * g⁻¹) (1 : ℂ)).coeff y • ρ y⁻¹ (φ w) =
          ρ g (∑ y : G, (MonoidAlgebra.single x (1 : ℂ)).coeff y • ρ y⁻¹ (φ w))
        rw [Finset.sum_eq_single (x * g⁻¹), Finset.sum_eq_single x]
        · rw [coeff_single_self, coeff_single_self, one_smul, one_smul, mul_inv_rev, inv_inv, map_mul ρ]
          rfl
        · intro y _ hy
          rw [coeff_single_ne (Ne.symm hy), zero_smul]
        · intro habs; exact absurd (Finset.mem_univ _) habs
        · intro y _ hy
          rw [coeff_single_ne (Ne.symm hy), zero_smul]
        · intro habs; exact absurd (Finset.mem_univ _) habs }
  map_add' _ _ := by
    apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro w; rfl
  map_smul' _ _ := by
    apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro w; rfl
  left_inv f := by
    classical
    apply Representation.IntertwiningMap.ext
    apply Representation.IndV.hom_ext
    intro x; apply LinearMap.ext; intro w
    change ∑ y : G, (MonoidAlgebra.single x (1 : ℂ)).coeff y •
        ρ y⁻¹ (f (Representation.IndV.mk H.subtype τ 1 w)) =
      f (Representation.IndV.mk H.subtype τ x w)
    rw [Finset.sum_eq_single x]
    · rw [coeff_single_self, one_smul]
      have hf : f (Representation.ind H.subtype τ x⁻¹ (Representation.IndV.mk H.subtype τ 1 w)) =
          ρ x⁻¹ (f (Representation.IndV.mk H.subtype τ 1 w)) :=
        congrArg (fun l => l (Representation.IndV.mk H.subtype τ 1 w)) (f.isIntertwining' x⁻¹)
      rw [← hf, Representation.ind_mk, one_mul, inv_inv]
    · intro y _ hy
      rw [coeff_single_ne (Ne.symm hy), zero_smul]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  right_inv φ := by
    classical
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext; intro w
    change ∑ y : G, (MonoidAlgebra.single (1 : G) (1 : ℂ)).coeff y • ρ y⁻¹ (φ w) = φ w
    rw [Finset.sum_eq_single (1 : G)]
    · rw [coeff_single_self, one_smul, inv_one, map_one]; rfl
    · intro y _ hy
      rw [coeff_single_ne (Ne.symm hy), zero_smul]
    · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Equivariant maps from a sign character `signRep η` into `V|_J` correspond to the
`η`-eigenspace `signEigenspace V J η`. -/
noncomputable def intertwiningSignRepEquiv {G V : Type} [Group G]
    [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (J : Subgroup G) (η : J →* ℤˣ) :
    Representation.IntertwiningMap (signRep η) (ρ.comp J.subtype) ≃ₗ[ℂ]
      signEigenspace ρ J η where
  toFun f :=
    ⟨f 1, fun j => by
      have h : f (signRep η j 1) = ρ j.1 (f 1) :=
        congrArg (fun l => l 1) (f.isIntertwining' j)
      change f (((η j : ℤ) : ℂ) • (1 : ℂ)) = ρ j.1 (f 1) at h
      rw [map_smul] at h
      exact h.symm⟩
  invFun v :=
    { toLinearMap :=
        { toFun := fun z => z • v.1
          map_add' := fun z₁ z₂ => add_smul z₁ z₂ v.1
          map_smul' := fun c z => mul_smul c z v.1 }
      isIntertwining' := fun j => by
        apply LinearMap.ext; intro z
        change (((η j : ℤ) : ℂ) * z) • v.1 = ρ j.1 (z • v.1)
        rw [map_smul, v.2 j, smul_smul, mul_comm] }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext; intro z
    change z • f 1 = f z
    rw [← map_smul, smul_eq_mul, mul_one]
  right_inv v := by ext; simp

/-- Combined Frobenius reciprocity + `signEigenspace` dimension identity (`eq:signalgebraic`). -/
theorem finrank_intertwining_ind_sign {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (J : Subgroup G) (η : J →* ℤˣ) :
    Module.finrank ℂ (Representation.IntertwiningMap (Representation.ind J.subtype (signRep η)) ρ) =
      Module.finrank ℂ (signEigenspace ρ J η) :=
  ((frobeniusReciprocityEquiv J (signRep η) ρ).trans
    (intertwiningSignRepEquiv ρ J η)).finrank_eq

/-- `ofMulAction ℂ G (G ⧸ H)` is `G`-equivariantly isomorphic to `ind H.subtype (signRep 1)`. -/
noncomputable def ofMulActionEquivIndTrivial {G : Type} [Group G] [Fintype G] (H : Subgroup G) :
    (Representation.ofMulAction ℂ G (G ⧸ H)).Equiv
      (Representation.ind H.subtype (signRep (1 : H →* ℤˣ))) := by
  classical
  let toInd : MonoidAlgebra ℂ (G ⧸ H) →ₗ[ℂ]
      Representation.IndV H.subtype (signRep (1 : H →* ℤˣ)) :=
    { toFun := fun x =>
        ∑ q : G ⧸ H, x.coeff q •
          Representation.IndV.mk H.subtype (signRep (1 : H →* ℤˣ)) (Quotient.out q)⁻¹ 1
      map_add' := fun x₁ x₂ => by
        simp only [coeff_add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [coeff_smul_apply, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  let fromInd : Representation.IndV H.subtype (signRep (1 : H →* ℤˣ)) →ₗ[ℂ]
      MonoidAlgebra ℂ (G ⧸ H) :=
    Representation.Coinvariants.lift _
      (TensorProduct.lift
        { toFun := fun x =>
            { toFun := fun c =>
                ∑ g : G, MonoidAlgebra.single ((g⁻¹ : G) : G ⧸ H) (x.coeff g * c)
              map_add' := fun c₁ c₂ => by
                simp only [mul_add, MonoidAlgebra.single_add, Finset.sum_add_distrib]
              map_smul' := fun r c => by
                simp only [RingHom.id_apply, smul_eq_mul, Finset.smul_sum,
                  MonoidAlgebra.smul_single]
                refine Finset.sum_congr rfl (fun g _ => by congr 1; ring) }
          map_add' := fun x₁ x₂ => by
            apply LinearMap.ext; intro c
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
              coeff_add_apply, add_mul, MonoidAlgebra.single_add,
              Finset.sum_add_distrib]
          map_smul' := fun r x => by
            apply LinearMap.ext; intro c
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
              coeff_smul_apply, RingHom.id_apply,
              smul_eq_mul, Finset.smul_sum, MonoidAlgebra.smul_single]
            refine Finset.sum_congr rfl (fun g _ => by congr 1; ring) })
      (fun h => by
        apply TensorProduct.ext'
        intro x c
        change ∑ g : G, MonoidAlgebra.single ((g⁻¹ : G) : G ⧸ H)
            ((Representation.leftRegular ℂ G h.1 x).coeff g * (((1 : ℤˣ) : ℤ) : ℂ) • c) =
          ∑ g : G, MonoidAlgebra.single ((g⁻¹ : G) : G ⧸ H) (x.coeff g * c)
        simp only [Units.val_one, Int.cast_one, one_smul]
        simp_rw [leftRegular_coeff]
        refine Fintype.sum_equiv (Equiv.mulLeft h.1).symm _ _ (fun g => ?_)
        change MonoidAlgebra.single ((g⁻¹ : G) : G ⧸ H) (x.coeff (h.1⁻¹ * g) * c) =
          MonoidAlgebra.single (((h.1⁻¹ * g)⁻¹ : G) : G ⧸ H) (x.coeff (h.1⁻¹ * g) * c)
        congr 1
        rw [mul_inv_rev, inv_inv, QuotientGroup.eq]
        change (g⁻¹)⁻¹ * (g⁻¹ * h.1) ∈ H
        rw [inv_inv, mul_inv_cancel_left]
        exact h.2)
  have hleft : fromInd.comp toInd = LinearMap.id := by
    apply LinearMap.ext; intro x
    change fromInd (∑ q : G ⧸ H, x.coeff q •
        Representation.IndV.mk H.subtype (signRep 1) (Quotient.out q)⁻¹ 1) = x
    conv_rhs => rw [monoidAlgebra_eq_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [map_smul]
    change x.coeff q • ∑ g : G, MonoidAlgebra.single ((g⁻¹ : G) : G ⧸ H)
        ((MonoidAlgebra.single (Quotient.out q)⁻¹ (1 : ℂ)).coeff g * 1) =
      MonoidAlgebra.single q (x.coeff q)
    rw [Finset.sum_eq_single (Quotient.out q)⁻¹]
    · rw [coeff_single_self, one_mul, inv_inv]
      have hq : ((Quotient.out q : G) : G ⧸ H) = q := Quotient.out_eq q
      rw [hq, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    · intro g _ hg
      rw [coeff_single_ne (Ne.symm hg), zero_mul, MonoidAlgebra.single_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hright : toInd.comp fromInd = LinearMap.id := by
    apply LinearMap.ext; intro v
    change toInd (fromInd v) = v
    induction v using Representation.Coinvariants.induction_on with
    | h t =>
      induction t using TensorProduct.inductionOn with
      | tmul x c =>
        rw [monoidAlgebra_eq_sum_single x, TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        have hsum_y : fromInd (Representation.Coinvariants.mk _ (MonoidAlgebra.single g (x.coeff g) ⊗ₜ[ℂ] c)) =
            MonoidAlgebra.single ((g⁻¹ : G) : G ⧸ H) (x.coeff g * c) := by
          change ∑ y : G, MonoidAlgebra.single ((y⁻¹ : G) : G ⧸ H)
              ((MonoidAlgebra.single g (x.coeff g)).coeff y * c) = _
          rw [Finset.sum_eq_single g]
          · rw [coeff_single_self]
          · intro y _ hy
            rw [coeff_single_ne (Ne.symm hy), zero_mul, MonoidAlgebra.single_zero]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        rw [hsum_y]
        change ∑ q : G ⧸ H, (MonoidAlgebra.single ((g⁻¹ : G) : G ⧸ H) (x.coeff g * c)).coeff q •
            Representation.IndV.mk H.subtype (signRep 1) (Quotient.out q)⁻¹ 1 = _
        rw [Finset.sum_eq_single ((g⁻¹ : G) : G ⧸ H)]
        · rw [coeff_single_self]
          have hrel : (Quotient.out ((g⁻¹ : G) : G ⧸ H))⁻¹ * g⁻¹ ∈ H := by
            have hq : ((Quotient.out ((g⁻¹ : G) : G ⧸ H) : G) : G ⧸ H) =
                ((g⁻¹ : G) : G ⧸ H) := Quotient.out_eq _
            exact QuotientGroup.eq.mp hq
          let h : H := ⟨(Quotient.out ((g⁻¹ : G) : G ⧸ H))⁻¹ * g⁻¹, hrel⟩
          have hmul : h.1 * g = (Quotient.out ((g⁻¹ : G) : G ⧸ H))⁻¹ := by
            change (Quotient.out ((g⁻¹ : G) : G ⧸ H))⁻¹ * g⁻¹ * g = _; group
          have hcoinv := Representation.Coinvariants.mk_self_apply
            (Representation.tprod ((Representation.leftRegular ℂ G).comp H.subtype)
              (signRep (1 : H →* ℤˣ)))
            h (MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))
          have hact : Representation.tprod
              ((Representation.leftRegular ℂ G).comp H.subtype)
              (signRep (1 : H →* ℤˣ)) h (MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) =
              MonoidAlgebra.single (Quotient.out ((g⁻¹ : G) : G ⧸ H))⁻¹ (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) := by
            change (Representation.leftRegular ℂ G h.1 (MonoidAlgebra.single g (1 : ℂ))) ⊗ₜ[ℂ]
              (signRep (1 : H →* ℤˣ) h (1 : ℂ)) = _
            rw [leftRegular_single_apply, hmul]
            simp [signRep]
          rw [hact] at hcoinv
          have hs1 : MonoidAlgebra.single g (x.coeff g) ⊗ₜ[ℂ] c =
              (x.coeff g * c) • (MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by
            have ha : MonoidAlgebra.single g (x.coeff g) = x.coeff g • MonoidAlgebra.single g (1 : ℂ) := by
              rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
            have hc : c = c • (1 : ℂ) := by simp
            calc MonoidAlgebra.single g (x.coeff g) ⊗ₜ[ℂ] c
                = (x.coeff g • MonoidAlgebra.single g (1 : ℂ)) ⊗ₜ[ℂ] (c • (1 : ℂ)) :=
                    congrArg₂ (· ⊗ₜ[ℂ] ·) ha hc
              _ = x.coeff g • (MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] (c • (1 : ℂ))) :=
                  TensorProduct.smul_tmul' _ _ _
              _ = x.coeff g • (c • (MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) := by
                  rw [TensorProduct.tmul_smul]
              _ = (x.coeff g * c) • (MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by
                  rw [smul_smul]
          rw [hs1, map_smul]
          exact congrArg ((x.coeff g * c) • ·) hcoinv
        · intro q _ hq
          rw [coeff_single_ne (Ne.symm hq), zero_smul]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  refine
    { toLinearEquiv := LinearEquiv.ofLinearMap toInd fromInd hright hleft
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro x
        conv_lhs => rw [monoidAlgebra_eq_sum_single x]
        conv_rhs => rw [monoidAlgebra_eq_sum_single x]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        change ∑ q' : G ⧸ H, (Representation.ofMulAction ℂ G (G ⧸ H) g
            (MonoidAlgebra.single q (x.coeff q))).coeff q' •
              Representation.IndV.mk H.subtype (signRep 1) (Quotient.out q')⁻¹ 1 =
          Representation.ind H.subtype (signRep 1) g
            (∑ q' : G ⧸ H, (MonoidAlgebra.single q (x.coeff q)).coeff q' •
              Representation.IndV.mk H.subtype (signRep 1) (Quotient.out q')⁻¹ 1)
        have hact_single : Representation.ofMulAction ℂ G (G ⧸ H) g
            (MonoidAlgebra.single q (x.coeff q)) =
            MonoidAlgebra.single (g • q) (x.coeff q) := by
          simp [Representation.ofMulAction_single]
        rw [hact_single, Finset.sum_eq_single (g • q), Finset.sum_eq_single q]
        · rw [coeff_single_self, coeff_single_self, map_smul, Representation.ind_mk]
          congr 1
          have hq1 : ((g * Quotient.out q : G) : G ⧸ H) = g • q := by
            change g • ((Quotient.out q : G) : G ⧸ H) = g • q
            congr 1
            exact Quotient.out_eq q
          have hq2 : ((Quotient.out (g • q) : G) : G ⧸ H) = ((g * Quotient.out q : G) : G ⧸ H) :=
            (Quotient.out_eq (g • q)).trans hq1.symm
          have hmem : (Quotient.out (g • q))⁻¹ * (g * Quotient.out q) ∈ H := QuotientGroup.eq.mp hq2
          let h : H := ⟨(Quotient.out (g • q))⁻¹ * (g * Quotient.out q), hmem⟩
          have hmul : h.1 * ((Quotient.out q)⁻¹ * g⁻¹) = (Quotient.out (g • q))⁻¹ := by
            change (Quotient.out (g • q))⁻¹ * (g * Quotient.out q) * ((Quotient.out q)⁻¹ * g⁻¹) = _
            group
          have hcoinv := Representation.Coinvariants.mk_self_apply
            (Representation.tprod ((Representation.leftRegular ℂ G).comp H.subtype)
              (signRep (1 : H →* ℤˣ)))
            h (MonoidAlgebra.single ((Quotient.out q)⁻¹ * g⁻¹) (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))
          have hact : Representation.tprod
              ((Representation.leftRegular ℂ G).comp H.subtype)
              (signRep (1 : H →* ℤˣ)) h
              (MonoidAlgebra.single ((Quotient.out q)⁻¹ * g⁻¹) (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) =
              MonoidAlgebra.single (Quotient.out (g • q))⁻¹ (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) := by
            change (Representation.leftRegular ℂ G h.1
                (MonoidAlgebra.single ((Quotient.out q)⁻¹ * g⁻¹) (1 : ℂ))) ⊗ₜ[ℂ]
              (signRep (1 : H →* ℤˣ) h (1 : ℂ)) = _
            rw [leftRegular_single_apply, hmul]
            simp [signRep]
          rw [hact] at hcoinv
          exact hcoinv
        · intro q' _ hq'
          rw [coeff_single_ne (Ne.symm hq'), zero_smul]
        · intro habs; exact absurd (Finset.mem_univ _) habs
        · intro q' _ hq'
          rw [coeff_single_ne (Ne.symm hq'), zero_smul]
        · intro habs; exact absurd (Finset.mem_univ _) habs }

open scoped Classical in
/-- Induced character formula on `Representation.ind H.subtype τ`:
`(ind H.subtype τ).character x = ∑_{q : G ⧸ H, rep q⁻¹ * x * rep q ∈ H} τ.character (rep q⁻¹ * x * rep q)`. -/
theorem ind_character_eq_sum {G W : Type} [Group G] [Fintype G]
    (H : Subgroup G)
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W) (x : G) :
    let rep : G ⧸ H → G := fun q => Quotient.out q
    (Representation.ind H.subtype τ).character x =
      ∑ q : G ⧸ H,
        if h : (rep q)⁻¹ * x * rep q ∈ H then τ.character ⟨(rep q)⁻¹ * x * rep q, h⟩ else 0 := by
  intro rep
  let toInd : (G ⧸ H → W) →ₗ[ℂ] Representation.IndV H.subtype τ :=
    { toFun := fun f => ∑ q : G ⧸ H, Representation.IndV.mk H.subtype τ (rep q)⁻¹ (f q)
      map_add' := fun f₁ f₂ => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
  let fromInd : Representation.IndV H.subtype τ →ₗ[ℂ] (G ⧸ H → W) :=
    Representation.Coinvariants.lift _
      (TensorProduct.lift
        { toFun := fun a =>
            { toFun := fun w => fun q =>
                ∑ g : G,
                  if hg : g * rep q ∈ H then a.coeff g • τ ⟨g * rep q, hg⟩⁻¹ w else 0
              map_add' := fun w₁ w₂ => by
                ext q
                simp only [Pi.add_apply, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl (fun g _ => by
                  split_ifs <;> simp only [map_add, smul_add, add_zero])
              map_smul' := fun r w => by
                ext q
                change ∑ g : G, (if hg : g * rep q ∈ H then a.coeff g • τ ⟨g * rep q, hg⟩⁻¹ (r • w) else 0) =
                  r • ∑ g : G, (if hg : g * rep q ∈ H then a.coeff g • τ ⟨g * rep q, hg⟩⁻¹ w else 0)
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl (fun g _ => ?_)
                split_ifs with hg
                · rw [map_smul, smul_comm]
                · rw [smul_zero] }
          map_add' := fun a₁ a₂ => by
            apply LinearMap.ext; intro w; ext q
            change ∑ g : G, (if hg : g * rep q ∈ H then (a₁.coeff g + a₂.coeff g) • τ ⟨g * rep q, hg⟩⁻¹ w else 0) =
              (∑ g : G, if hg : g * rep q ∈ H then a₁.coeff g • τ ⟨g * rep q, hg⟩⁻¹ w else 0) +
              (∑ g : G, if hg : g * rep q ∈ H then a₂.coeff g • τ ⟨g * rep q, hg⟩⁻¹ w else 0)
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun g _ => by split_ifs <;> simp [add_smul])
          map_smul' := fun r a => by
            apply LinearMap.ext; intro w; ext q
            change ∑ g : G, (if hg : g * rep q ∈ H then (r * a.coeff g) • τ ⟨g * rep q, hg⟩⁻¹ w else 0) =
              r • ∑ g : G, (if hg : g * rep q ∈ H then a.coeff g • τ ⟨g * rep q, hg⟩⁻¹ w else 0)
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl (fun g _ => by split_ifs <;> simp [mul_smul]) })
      (fun h => by
        apply TensorProduct.ext'
        intro a w; ext q
        change ∑ g : G, (if hg : g * rep q ∈ H then
            (Representation.leftRegular ℂ G h.1 a).coeff g • τ ⟨g * rep q, hg⟩⁻¹ (τ h w) else 0) =
          ∑ g : G, (if hg : g * rep q ∈ H then a.coeff g • τ ⟨g * rep q, hg⟩⁻¹ w else 0)
        simp_rw [leftRegular_coeff]
        refine Fintype.sum_equiv (Equiv.mulLeft h.1).symm _ _ (fun g => ?_)
        change (if hg : g * rep q ∈ H then
            a.coeff (h.1⁻¹ * g) • τ ⟨g * rep q, hg⟩⁻¹ (τ h w) else 0) =
          (if hy : (h.1⁻¹ * g) * rep q ∈ H then
            a.coeff (h.1⁻¹ * g) • τ ⟨(h.1⁻¹ * g) * rep q, hy⟩⁻¹ w else 0)
        have hiff : (h.1⁻¹ * g) * rep q ∈ H ↔ g * rep q ∈ H := by
          rw [mul_assoc]; exact H.mul_mem_cancel_left (H.inv_mem h.2)
        by_cases hg : g * rep q ∈ H
        · have hy : (h.1⁻¹ * g) * rep q ∈ H := hiff.mpr hg
          simp only [hg, hy, ↓reduceDIte]
          congr 1
          have heq : (⟨(h.1⁻¹ * g) * rep q, hy⟩ : H)⁻¹ = ⟨g * rep q, hg⟩⁻¹ * h := by
            ext; simp [mul_assoc]
          rw [heq, map_mul]
          rfl
        · have hy : ¬ (h.1⁻¹ * g) * rep q ∈ H := fun h1 => hg (hiff.mp h1)
          simp only [hg, hy, ↓reduceDIte])
  have hleft : ∀ f : G ⧸ H → W, fromInd (toInd f) = f := by
    intro f; ext q₀
    simp only [toInd, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single q₀]
    · change ∑ g : G, (if hg : g * rep q₀ ∈ H then
          (MonoidAlgebra.single (rep q₀)⁻¹ (1 : ℂ)).coeff g • τ ⟨g * rep q₀, hg⟩⁻¹ (f q₀) else 0) = f q₀
      rw [Finset.sum_eq_single (rep q₀)⁻¹]
      · have h1 : (rep q₀)⁻¹ * rep q₀ ∈ H := by simp
        simp only [h1, ↓reduceDIte, coeff_single_self, one_smul]
        have h1' : (⟨(rep q₀)⁻¹ * rep q₀, h1⟩ : H) = 1 := by ext; simp
        rw [h1', inv_one, map_one]; rfl
      · intro g _ hg
        rw [coeff_single_ne (Ne.symm hg)]
        split_ifs <;> simp
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · intro q _ hqq₀
      change ∑ g : G, (if hg : g * rep q₀ ∈ H then
          (MonoidAlgebra.single (rep q)⁻¹ (1 : ℂ)).coeff g • τ ⟨g * rep q₀, hg⟩⁻¹ (f q) else 0) = 0
      rw [Finset.sum_eq_single (rep q)⁻¹]
      · have hnot : ¬ (rep q)⁻¹ * rep q₀ ∈ H := by
          intro hmem
          have hqeq : ((rep q : G) : G ⧸ H) = ((rep q₀ : G) : G ⧸ H) := QuotientGroup.eq.mpr hmem
          simp only [rep, Quotient.out_eq] at hqeq
          exact hqq₀ hqeq
        simp only [hnot, ↓reduceDIte]
      · intro g _ hg
        rw [coeff_single_ne (Ne.symm hg)]
        split_ifs <;> simp
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · intro h; exact absurd (Finset.mem_univ q₀) h
  have hright : ∀ v : Representation.IndV H.subtype τ, toInd (fromInd v) = v := by
    intro v
    induction v using Representation.Coinvariants.induction_on with
    | h t =>
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul a w =>
        rw [monoidAlgebra_eq_sum_single a, TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        let q₀ : G ⧸ H := ((g⁻¹ : G) : G ⧸ H)
        have hgq₀ : g * rep q₀ ∈ H := by
          have hq : ((g⁻¹ : G) : G ⧸ H) = ((rep q₀ : G) : G ⧸ H) := by simp [q₀, rep]
          have hmem := QuotientGroup.eq.mp hq
          simpa using hmem
        change ∑ q : G ⧸ H, Representation.IndV.mk H.subtype τ (rep q)⁻¹
            (∑ y : G, if hy : y * rep q ∈ H then
              (MonoidAlgebra.single g (a.coeff g)).coeff y • τ ⟨y * rep q, hy⟩⁻¹ w else 0) =
          Representation.Coinvariants.mk _ (MonoidAlgebra.single g (a.coeff g) ⊗ₜ[ℂ] w)
        rw [Finset.sum_eq_single q₀]
        · rw [Finset.sum_eq_single g]
          · simp only [hgq₀, ↓reduceDIte, coeff_single_self, map_smul]
            let h : H := ⟨g * rep q₀, hgq₀⟩
            have hmul : h.1 * (rep q₀)⁻¹ = g := by change g * rep q₀ * (rep q₀)⁻¹ = g; group
            have hcoinv := Representation.Coinvariants.mk_self_apply
              (Representation.tprod ((Representation.leftRegular ℂ G).comp H.subtype) τ)
              h (MonoidAlgebra.single (rep q₀)⁻¹ (1 : ℂ) ⊗ₜ[ℂ] (τ h⁻¹ w))
            have htau : τ h (τ h⁻¹ w) = w := by
              have h1 : τ h * τ h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
              exact congrArg (fun l : W →ₗ[ℂ] W => l w) h1
            have hact : Representation.tprod ((Representation.leftRegular ℂ G).comp H.subtype) τ h
                (MonoidAlgebra.single (rep q₀)⁻¹ (1 : ℂ) ⊗ₜ[ℂ] (τ h⁻¹ w)) =
                MonoidAlgebra.single g (1 : ℂ) ⊗ₜ[ℂ] w := by
              change (Representation.leftRegular ℂ G h.1 (MonoidAlgebra.single (rep q₀)⁻¹ (1 : ℂ))) ⊗ₜ[ℂ]
                (τ h (τ h⁻¹ w)) = _
              rw [leftRegular_single_apply, hmul, htau]
            rw [hact] at hcoinv
            have hsingle : MonoidAlgebra.single g (a.coeff g) =
                a.coeff g • MonoidAlgebra.single g (1 : ℂ) := by
              rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
            rw [hsingle, ← TensorProduct.smul_tmul', map_smul]
            congr 1
            exact hcoinv.symm
          · intro y _ hy
            rw [coeff_single_ne (Ne.symm hy)]
            split_ifs <;> simp
          · intro habs; exact absurd (Finset.mem_univ _) habs
        · intro q _ hqq₀
          rw [Finset.sum_eq_single g]
          · have hnot : ¬ g * rep q ∈ H := by
              intro hmem
              have hmem' : (g⁻¹)⁻¹ * rep q ∈ H := by simpa using hmem
              have hq : ((g⁻¹ : G) : G ⧸ H) = ((rep q : G) : G ⧸ H) := QuotientGroup.eq.mpr hmem'
              simp only [rep, Quotient.out_eq] at hq
              exact hqq₀ hq.symm
            simp only [hnot, ↓reduceDIte, map_zero]
          · intro y _ hy
            rw [coeff_single_ne (Ne.symm hy)]
            split_ifs <;> simp
          · intro habs; exact absurd (Finset.mem_univ _) habs
        · intro h; exact absurd (Finset.mem_univ q₀) h
  let e : (G ⧸ H → W) ≃ₗ[ℂ] Representation.IndV H.subtype τ :=
    LinearEquiv.ofLinearMap toInd fromInd (LinearMap.ext hright) (LinearMap.ext hleft)
  change LinearMap.trace ℂ (Representation.IndV H.subtype τ) (Representation.ind H.subtype τ x) = _
  rw [← LinearMap.trace_conj' (Representation.ind H.subtype τ x) e.symm]
  let bW := Module.finBasis ℂ W
  let bPi : Module.Basis (Σ _ : G ⧸ H, Fin (Module.finrank ℂ W)) ℂ (G ⧸ H → W) :=
    Pi.basis (fun _ => bW)
  rw [LinearMap.trace_eq_matrix_trace ℂ bPi, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have hblock : ∀ w : W,
      (e.symm (Representation.ind H.subtype τ x (e (Pi.single q w)))) q =
        if h : (rep q)⁻¹ * x * rep q ∈ H then τ ⟨(rep q)⁻¹ * x * rep q, h⟩ w else 0 := by
    intro w
    have heq : e (Pi.single q w) = Representation.IndV.mk H.subtype τ (rep q)⁻¹ w := by
      change ∑ q' : G ⧸ H, Representation.IndV.mk H.subtype τ (rep q')⁻¹ ((Pi.single q w : G ⧸ H → W) q') = _
      rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hq'; simp [Pi.single_eq_of_ne hq']
      · intro h; exact absurd (Finset.mem_univ q) h
    rw [heq, Representation.ind_mk]
    change ∑ g : G, (if hg : g * rep q ∈ H then
        (MonoidAlgebra.single ((rep q)⁻¹ * x⁻¹) (1 : ℂ)).coeff g • τ ⟨g * rep q, hg⟩⁻¹ w else 0) = _
    rw [Finset.sum_eq_single ((rep q)⁻¹ * x⁻¹)]
    · have hiff : (rep q)⁻¹ * x⁻¹ * rep q ∈ H ↔ (rep q)⁻¹ * x * rep q ∈ H := by
        have hinv : ((rep q)⁻¹ * x⁻¹ * rep q)⁻¹ = (rep q)⁻¹ * x * rep q := by group
        rw [← hinv, Subgroup.inv_mem_iff]
      by_cases h : (rep q)⁻¹ * x * rep q ∈ H
      · have h' : (rep q)⁻¹ * x⁻¹ * rep q ∈ H := hiff.mpr h
        simp only [h, h', ↓reduceDIte, coeff_single_self, one_smul]
        congr 2
        apply Subtype.ext
        change ((rep q)⁻¹ * x⁻¹ * rep q)⁻¹ = (rep q)⁻¹ * x * rep q
        group
      · have h' : ¬ (rep q)⁻¹ * x⁻¹ * rep q ∈ H := fun h1 => h (hiff.mp h1)
        simp only [h, h', ↓reduceDIte]
    · intro g _ hg
      rw [coeff_single_ne (Ne.symm hg)]
      split_ifs <;> simp
    · intro habs; exact absurd (Finset.mem_univ _) habs
  split_ifs with h
  · rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ bW, Matrix.trace]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, bPi, Pi.basis_apply,
      Pi.basis_repr, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_symm]
    rw [hblock (bW j)]
    simp only [h, ↓reduceDIte]
  · refine Finset.sum_eq_zero (fun j _ => ?_)
    simp only [LinearMap.toMatrix_apply, bPi, Pi.basis_apply,
      Pi.basis_repr, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_symm]
    rw [hblock (bW j)]
    simp only [h, ↓reduceDIte, map_zero, Finsupp.zero_apply]

/-- Induced character formula (real part / rational real part): if `τ` has rational real-part
character on `H`, then `Ind_H^G τ` has rational real-part character on `G`. -/
theorem ind_hasRationalRealPartChar {G W : Type} [Group G] [Fintype G]
    (H : Subgroup G)
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W)
    (hτ : HasRationalRealPartChar τ) :
    HasRationalRealPartChar (Representation.ind H.subtype τ) := by
  classical
  intro x
  let rep : G ⧸ H → G := fun q => Quotient.out q
  refine ⟨∑ q : G ⧸ H,
    if h : (rep q)⁻¹ * x * rep q ∈ H then Classical.choose (hτ ⟨(rep q)⁻¹ * x * rep q, h⟩) else 0, ?_⟩
  rw [ind_character_eq_sum H τ x, Complex.re_sum, Rat.cast_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  split_ifs with h
  · exact Classical.choose_spec (hτ ⟨(rep q)⁻¹ * x * rep q, h⟩)
  · simp

end BSDRankTotallyReal
