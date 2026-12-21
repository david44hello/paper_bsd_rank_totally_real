-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankTotallyReal.Defs.SignOrbits
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace BSDRankTotallyReal

open scoped BigOperators MonoidAlgebra

/-! ### Helper lemmas for `Representation.IndV`, `MonoidAlgebra`, and `ℤˣ` -/

private lemma units_int_sq (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma units_int_inv (u : ℤˣ) : u⁻¹ = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

private noncomputable def maLinearLift {α M : Type} [AddCommGroup M] [Module ℂ M]
    (f : α → M) : MonoidAlgebra ℂ α →ₗ[ℂ] M :=
  (Finsupp.linearCombination ℂ f).comp (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

private lemma maLinearLift_single {α M : Type} [AddCommGroup M] [Module ℂ M]
    (f : α → M) (a : α) (r : ℂ) :
    maLinearLift f (MonoidAlgebra.single a r) = r • f a := by
  change Finsupp.linearCombination ℂ f (Finsupp.single a r) = r • f a
  exact Finsupp.linearCombination_single ℂ r a

private lemma indV_mk_mul_left {G : Type} [Group G] {J : Subgroup G}
    (η : J →* ℤˣ) (j : J) (x : G) (z : ℂ) :
    Representation.IndV.mk J.subtype (signRep η) (j.1 * x) z =
      ((η j : ℤ) : ℂ) • Representation.IndV.mk J.subtype (signRep η) x z := by
  have hrel :=
    Representation.Coinvariants.mk_self_apply
      (Representation.tprod ((Representation.leftRegular ℂ G).comp J.subtype) (signRep η))
      j (MonoidAlgebra.single x (1 : ℂ) ⊗ₜ[ℂ] (((η j : ℤ) : ℂ) • z))
  have h1 :
      Representation.tprod ((Representation.leftRegular ℂ G).comp J.subtype) (signRep η) j
        (MonoidAlgebra.single x (1 : ℂ) ⊗ₜ[ℂ] (((η j : ℤ) : ℂ) • z)) =
      MonoidAlgebra.single (j.1 * x) (1 : ℂ) ⊗ₜ[ℂ] z := by
    simp only [Representation.tprod_apply, TensorProduct.map_tmul, MonoidHom.comp_apply,
      Subgroup.coe_subtype, Representation.leftRegular, Representation.ofMulAction_single,
      smul_eq_mul, signRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply,
      LinearMap.id_apply]
    congr 1
    rw [← mul_assoc, units_int_sq, one_mul]
  rw [h1] at hrel
  change Representation.Coinvariants.mk _ (MonoidAlgebra.single (j.1 * x) (1 : ℂ) ⊗ₜ[ℂ] z) =
    ((η j : ℤ) : ℂ) •
      Representation.Coinvariants.mk _ (MonoidAlgebra.single x (1 : ℂ) ⊗ₜ[ℂ] z)
  rw [hrel, TensorProduct.tmul_smul, map_smul]

/-! ### Elementary abelian `2`-group duality on `A / (A ∩ H)` -/

section ElemAbelianDuality

open scoped Classical

variable {G : Type} [Group G] [Fintype G]

private def zmod2ToUnits (c : ZMod 2) : ℤˣ :=
  if c = 0 then 1 else -1

private def unitsToZMod2 (u : ℤˣ) : ZMod 2 :=
  if u = 1 then 0 else 1

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

private lemma zmod2ToUnits_add (a b : ZMod 2) :
    zmod2ToUnits (a + b) = zmod2ToUnits a * zmod2ToUnits b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma unitsToZMod2_mul (u v : ℤˣ) :
    unitsToZMod2 (u * v) = unitsToZMod2 u + unitsToZMod2 v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> decide

private lemma unitsToZMod2_zmod2ToUnits (c : ZMod 2) :
    unitsToZMod2 (zmod2ToUnits c) = c := by
  fin_cases c <;> rfl

private lemma zmod2ToUnits_unitsToZMod2 (u : ℤˣ) :
    zmod2ToUnits (unitsToZMod2 u) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

/-- Character duality for `SignChar A H` when `A` is elementary abelian of exponent dividing `2`:
1. `|SignChar A H| * |H.subgroupOf A| = |A|`;
2. Every `a ∈ A \ H` is separated from `1` by some `χ ∈ SignChar A H`. -/
private lemma signChar_duality (A H : Subgroup G) (hA : IsElemAbelianTwo A) :
    Fintype.card (SignChar A H) * Fintype.card (H.subgroupOf A) = Fintype.card A ∧
    ∀ a : A, a.1 ∉ H → ∃ χ : SignChar A H, χ.toMonoidHom a = -1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : CommGroup A :=
    { (inferInstance : Group A) with
      mul_comm := fun a b => Subtype.ext (hA.mul_comm a.2 b.2) }
  let S : Subgroup A := H.subgroupOf A
  let Q := Additive (A ⧸ S)
  have hQ_add_self : ∀ q : Q, q + q = 0 := by
    intro q
    change Additive.ofMul ((Additive.toMul q) * (Additive.toMul q)) = Additive.ofMul 1
    congr 1
    refine QuotientGroup.induction_on (Additive.toMul q) (fun a => ?_)
    change ((a * a : A) : A ⧸ S) = 1
    have haa : a * a = 1 := Subtype.ext (hA a.1 a.2)
    rw [haa]; rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  let _ : Module (ZMod 2) Q :=
    { smul := fun c q => if c = 0 then 0 else q
      one_smul := fun q => by
        change (if (1 : ZMod 2) = 0 then 0 else q) = q
        simp [h10]
      mul_smul := fun c₁ c₂ q => by
        change (if c₁ * c₂ = 0 then 0 else q) =
          (if c₁ = 0 then 0 else if c₂ = 0 then 0 else q)
        rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one c₂ with rfl | rfl <;> simp [h10]
      smul_zero := fun c => by
        change (if c = 0 then (0 : Q) else 0) = 0
        split_ifs <;> rfl
      smul_add := fun c q₁ q₂ => by
        change (if c = 0 then (0 : Q) else q₁ + q₂) =
          (if c = 0 then 0 else q₁) + (if c = 0 then 0 else q₂)
        rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [h10]
      add_smul := fun c₁ c₂ q => by
        change (if c₁ + c₂ = 0 then (0 : Q) else q) =
          (if c₁ = 0 then 0 else q) + (if c₂ = 0 then 0 else q)
        rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one c₂ with rfl | rfl <;> simp [h10, h11, hQ_add_self]
      zero_smul := fun q => by
        change (if (0 : ZMod 2) = 0 then (0 : Q) else q) = 0
        simp }
  let eDual : SignChar A H ≃ (Q →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun χ =>
        let qhom : A ⧸ S →* ℤˣ :=
          QuotientGroup.lift S χ.toMonoidHom (fun a ha => χ.map_mem_H a ha)
        { toFun := fun q => unitsToZMod2 (qhom (Additive.toMul q))
          map_add' := fun q₁ q₂ => by
            change unitsToZMod2 (qhom (Additive.toMul q₁ * Additive.toMul q₂)) =
              unitsToZMod2 (qhom (Additive.toMul q₁)) + unitsToZMod2 (qhom (Additive.toMul q₂))
            rw [map_mul, unitsToZMod2_mul]
          map_smul' := fun c q => by
            rcases zmod2_eq_zero_or_one c with rfl | rfl
            · change unitsToZMod2 (qhom 1) = 0 * _
              simp [unitsToZMod2]
            · change unitsToZMod2 (qhom (Additive.toMul q)) = 1 * _
              simp }
      invFun := fun f =>
        { toMonoidHom :=
            { toFun := fun a => zmod2ToUnits (f (Additive.ofMul (a : A ⧸ S)))
              map_one' := by
                have h0 : (Additive.ofMul ((1 : A) : A ⧸ S) : Q) = 0 := rfl
                rw [h0, map_zero]; rfl
              map_mul' := fun a b => by
                have hm : (Additive.ofMul ((a * b : A) : A ⧸ S) : Q) =
                    Additive.ofMul (a : A ⧸ S) + Additive.ofMul (b : A ⧸ S) := rfl
                rw [hm, map_add, zmod2ToUnits_add] }
          map_mem_H := fun a ha => by
            have h1 : (a : A ⧸ S) = 1 := (QuotientGroup.eq_one_iff a).mpr ha
            have h0 : (Additive.ofMul (a : A ⧸ S) : Q) = 0 := by rw [h1]; rfl
            change zmod2ToUnits (f (Additive.ofMul (a : A ⧸ S))) = 1
            rw [h0, map_zero]; rfl }
      left_inv := fun χ => by
        apply SignChar.ext; apply MonoidHom.ext; intro a
        change zmod2ToUnits (unitsToZMod2 (χ.toMonoidHom a)) = χ.toMonoidHom a
        exact zmod2ToUnits_unitsToZMod2 _
      right_inv := fun f => by
        apply LinearMap.ext; intro q
        have hq : q = Additive.ofMul (Additive.toMul q) := rfl
        rw [hq]
        refine QuotientGroup.induction_on (Additive.toMul q) (fun a => ?_)
        change unitsToZMod2 (zmod2ToUnits (f (Additive.ofMul (a : A ⧸ S)))) =
          f (Additive.ofMul (a : A ⧸ S))
        exact unitsToZMod2_zmod2ToUnits _ }
  let b := Module.Basis.ofVectorSpace (ZMod 2) Q
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod 2) Q) := Fintype.ofFinite _
  let _ : Fintype (Q →ₗ[ZMod 2] ZMod 2) := Fintype.ofEquiv (SignChar A H) eDual
  let eQ : Q ≃ (Module.Basis.ofVectorSpaceIndex (ZMod 2) Q → ZMod 2) :=
    b.equivFun.toEquiv
  let eDualFun : (Q →ₗ[ZMod 2] ZMod 2) ≃ (Module.Basis.ofVectorSpaceIndex (ZMod 2) Q → ZMod 2) :=
    (b.constr (ZMod 2)).symm.toEquiv
  have hcard_dual : Fintype.card (SignChar A H) = Fintype.card (A ⧸ S) := by
    calc Fintype.card (SignChar A H)
        = Fintype.card (Q →ₗ[ZMod 2] ZMod 2) := Fintype.card_congr eDual
      _ = Fintype.card (Module.Basis.ofVectorSpaceIndex (ZMod 2) Q → ZMod 2) :=
          Fintype.card_congr eDualFun
      _ = Fintype.card Q := (Fintype.card_congr eQ).symm
      _ = Fintype.card (A ⧸ S) := Fintype.card_congr Additive.toMul
  have hlagrange : Fintype.card A = Fintype.card (A ⧸ S) * Fintype.card S := by
    simpa only [Nat.card_eq_fintype_card] using Subgroup.card_eq_card_quotient_mul_card_subgroup S
  refine ⟨by rw [hcard_dual, ← hlagrange], fun a ha => ?_⟩
  let q : Q := Additive.ofMul (a : A ⧸ S)
  have hq_ne : q ≠ 0 := by
    intro h0
    have h1 : (a : A ⧸ S) = 1 := congrArg Additive.toMul h0
    exact ha ((QuotientGroup.eq_one_iff a).mp h1)
  have hrepr_ne : b.repr q ≠ 0 := fun h => hq_ne (b.repr.injective (by simpa using h))
  have hex : ∃ i, b.repr q i ≠ 0 := by
    by_contra h
    push Not at h
    exact hrepr_ne (Finsupp.ext h)
  rcases hex with ⟨i, hi⟩
  have hi1 : b.repr q i = 1 := by
    rcases zmod2_eq_zero_or_one (b.repr q i) with h0 | h1
    · exact absurd h0 hi
    · exact h1
  refine ⟨eDual.symm (b.coord i), ?_⟩
  change zmod2ToUnits ((b.coord i) q) = -1
  change zmod2ToUnits (b.repr q i) = -1
  rw [hi1]; rfl

private lemma sum_signChar_eval {A H : Subgroup G} (hA : IsElemAbelianTwo A) (a : A) :
    (∑ χ : SignChar A H, ((χ.toMonoidHom a : ℤ) : ℂ)) =
      if a.1 ∈ H then (Fintype.card (SignChar A H) : ℂ) else 0 := by
  split_ifs with ha
  · have h1 : ∀ χ : SignChar A H, ((χ.toMonoidHom a : ℤ) : ℂ) = 1 := fun χ => by
      rw [χ.map_mem_H a ha]; norm_num
    simp [h1]
  · rcases (signChar_duality A H hA).2 a ha with ⟨χ₀, hχ₀⟩
    let eMul : SignChar A H ≃ SignChar A H :=
      { toFun := fun χ =>
          { toMonoidHom :=
              { toFun := fun x => χ₀.toMonoidHom x * χ.toMonoidHom x
                map_one' := by simp
                map_mul' := fun x y => by simp only [map_mul]; ac_rfl }
            map_mem_H := fun x hx => by
              simp [χ₀.map_mem_H x hx, χ.map_mem_H x hx] }
        invFun := fun χ =>
          { toMonoidHom :=
              { toFun := fun x => χ₀.toMonoidHom x * χ.toMonoidHom x
                map_one' := by simp
                map_mul' := fun x y => by simp only [map_mul]; ac_rfl }
            map_mem_H := fun x hx => by
              simp [χ₀.map_mem_H x hx, χ.map_mem_H x hx] }
        left_inv := fun χ => by
          apply SignChar.ext; apply MonoidHom.ext; intro x
          change χ₀.toMonoidHom x * (χ₀.toMonoidHom x * χ.toMonoidHom x) = χ.toMonoidHom x
          rw [← mul_assoc]
          have hsq : χ₀.toMonoidHom x * χ₀.toMonoidHom x = 1 := by
            rcases Int.units_eq_one_or (χ₀.toMonoidHom x) with h | h <;> rw [h] <;> decide
          rw [hsq, one_mul]
        right_inv := fun χ => by
          apply SignChar.ext; apply MonoidHom.ext; intro x
          change χ₀.toMonoidHom x * (χ₀.toMonoidHom x * χ.toMonoidHom x) = χ.toMonoidHom x
          rw [← mul_assoc]
          have hsq : χ₀.toMonoidHom x * χ₀.toMonoidHom x = 1 := by
            rcases Int.units_eq_one_or (χ₀.toMonoidHom x) with h | h <;> rw [h] <;> decide
          rw [hsq, one_mul] }
    set S := ∑ χ : SignChar A H, ((χ.toMonoidHom a : ℤ) : ℂ)
    have hneg : S = -S := by
      calc S = ∑ χ : SignChar A H, (((eMul χ).toMonoidHom a : ℤ) : ℂ) :=
            (Equiv.sum_comp eMul _).symm
        _ = ∑ χ : SignChar A H, (-((χ.toMonoidHom a : ℤ) : ℂ)) := by
            refine Finset.sum_congr rfl (fun χ _ => ?_)
            change (((χ₀.toMonoidHom a * χ.toMonoidHom a : ℤˣ) : ℤ) : ℂ) =
              -((χ.toMonoidHom a : ℤ) : ℂ)
            rw [hχ₀]; simp
        _ = -S := by simp [S]
    have h2 : (2 : ℂ) * S = 0 := by
      calc (2 : ℂ) * S = S + S := two_mul S
        _ = S + (-S) := by nth_rw 2 [hneg]
        _ = 0 := add_neg_cancel S
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma sum_signChar_orthog {A H : Subgroup G} (χ₁ χ₂ : SignChar A H) :
    (∑ a : A, ((χ₁.toMonoidHom a : ℤ) : ℂ) * ((χ₂.toMonoidHom a : ℤ) : ℂ)) =
      if χ₁ = χ₂ then (Fintype.card A : ℂ) else 0 := by
  split_ifs with heq
  · subst heq
    have h1 : ∀ a : A, ((χ₁.toMonoidHom a : ℤ) : ℂ) * ((χ₁.toMonoidHom a : ℤ) : ℂ) = 1 :=
      fun a => units_int_sq _
    simp [h1]
  · have hne : ∃ a₀ : A, χ₁.toMonoidHom a₀ ≠ χ₂.toMonoidHom a₀ := by
      by_contra h
      push Not at h
      exact heq (SignChar.ext (MonoidHom.ext h))
    rcases hne with ⟨a₀, ha₀⟩
    have hprod_neg : ((χ₁.toMonoidHom a₀ : ℤ) : ℂ) * ((χ₂.toMonoidHom a₀ : ℤ) : ℂ) = -1 := by
      rcases Int.units_eq_one_or (χ₁.toMonoidHom a₀) with h1 | h1 <;>
        rcases Int.units_eq_one_or (χ₂.toMonoidHom a₀) with h2 | h2
      · exact absurd (h1.trans h2.symm) ha₀
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num
      · exact absurd (h1.trans h2.symm) ha₀
    set S := ∑ a : A, ((χ₁.toMonoidHom a : ℤ) : ℂ) * ((χ₂.toMonoidHom a : ℤ) : ℂ)
    have hneg : S = -S := by
      calc S = ∑ a : A, ((χ₁.toMonoidHom (a₀ * a) : ℤ) : ℂ) *
            ((χ₂.toMonoidHom (a₀ * a) : ℤ) : ℂ) :=
            (Equiv.sum_comp (Equiv.mulLeft a₀) _).symm
        _ = ∑ a : A, -(((χ₁.toMonoidHom a : ℤ) : ℂ) * ((χ₂.toMonoidHom a : ℤ) : ℂ)) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            simp only [map_mul, Units.val_mul, Int.cast_mul]
            calc ((χ₁.toMonoidHom a₀ : ℤ) : ℂ) * ((χ₁.toMonoidHom a : ℤ) : ℂ) *
                  (((χ₂.toMonoidHom a₀ : ℤ) : ℂ) * ((χ₂.toMonoidHom a : ℤ) : ℂ))
                = (((χ₁.toMonoidHom a₀ : ℤ) : ℂ) * ((χ₂.toMonoidHom a₀ : ℤ) : ℂ)) *
                  (((χ₁.toMonoidHom a : ℤ) : ℂ) * ((χ₂.toMonoidHom a : ℤ) : ℂ)) := by ring
              _ = -(((χ₁.toMonoidHom a : ℤ) : ℂ) * ((χ₂.toMonoidHom a : ℤ) : ℂ)) := by
                  rw [hprod_neg]; ring
        _ = -S := by simp [S]
    have h2 : (2 : ℂ) * S = 0 := by
      calc (2 : ℂ) * S = S + S := two_mul S
        _ = S + (-S) := by nth_rw 2 [hneg]
        _ = 0 := add_neg_cancel S
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end ElemAbelianDuality

/-! ### Fourier eigenvectors and explicit `G`-equivariant isomorphism (Lemma 3.1) -/

section Lemma31Proof

open scoped Classical

variable {G : Type} [Group G] [Fintype G]

/-- Fourier vector `e_χ = ∑_{a ∈ A} χ(a) · [a H]` in `ℂ[G / H]`. -/
private noncomputable def fourierVec (A H : Subgroup G) (χ : SignChar A H) :
    MonoidAlgebra ℂ (G ⧸ H) :=
  ∑ a : A, MonoidAlgebra.single ((a.1 : G) : G ⧸ H) ((χ.toMonoidHom a : ℤ) : ℂ)

private lemma mulAction_A_fourierVec (A H : Subgroup G) (hA : IsElemAbelianTwo A)
    (χ : SignChar A H) (b : A) :
    Representation.ofMulAction ℂ G (G ⧸ H) b.1 (fourierVec A H χ) =
      ((χ.toMonoidHom b : ℤ) : ℂ) • fourierVec A H χ := by
  unfold fourierVec
  rw [map_sum, Finset.smul_sum]
  have h1 :
      ∑ a : A, Representation.ofMulAction ℂ G (G ⧸ H) b.1
        (MonoidAlgebra.single ((a.1 : G) : G ⧸ H) ((χ.toMonoidHom a : ℤ) : ℂ)) =
      ∑ a : A, MonoidAlgebra.single (((b * a).1 : G) : G ⧸ H) ((χ.toMonoidHom a : ℤ) : ℂ) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Representation.ofMulAction_single]
    rfl
  rw [h1]
  refine (Equiv.sum_comp (Equiv.mulLeft b⁻¹) _).symm.trans ?_
  refine Finset.sum_congr rfl (fun a _ => ?_)
  change MonoidAlgebra.single (((b * (b⁻¹ * a)).1 : G) : G ⧸ H)
      ((χ.toMonoidHom (b⁻¹ * a) : ℤ) : ℂ) = _
  have hba : b * (b⁻¹ * a) = a := mul_inv_cancel_left b a
  have hbinv : b⁻¹ = b := Subtype.ext (inv_eq_of_mul_eq_one_right (hA b.1 b.2))
  rw [hba, hbinv, map_mul, Units.val_mul, Int.cast_mul, MonoidAlgebra.smul_single, smul_eq_mul]

private lemma mulAction_H_fourierVec (A H : Subgroup G) [A.Normal]
    (χ : SignChar A H) (h : H) :
    Representation.ofMulAction ℂ G (G ⧸ H) h.1 (fourierVec A H χ) =
      fourierVec A H (h • χ) := by
  unfold fourierVec
  rw [map_sum]
  let conjH : A ≃ A :=
    { toFun := fun a => ⟨h.1 * a.1 * h.1⁻¹, Subgroup.Normal.conj_mem ‹A.Normal› a.1 a.2 h.1⟩
      invFun := fun a => ⟨h.1⁻¹ * a.1 * h.1, Subgroup.Normal.conj_mem' ‹A.Normal› a.1 a.2 h.1⟩
      left_inv := fun a => by ext; dsimp; group
      right_inv := fun a => by ext; dsimp; group }
  refine (Equiv.sum_comp conjH.symm _).symm.trans ?_
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Representation.ofMulAction_single]
  have hcoset : h.1 • (((conjH.symm a).1 : G) : G ⧸ H) = ((a.1 : G) : G ⧸ H) := by
    change ((h.1 * (h.1⁻¹ * a.1 * h.1) : G) : G ⧸ H) = ((a.1 : G) : G ⧸ H)
    have hsimp : h.1 * (h.1⁻¹ * a.1 * h.1) = a.1 * h.1 := by group
    rw [hsimp, QuotientGroup.eq]
    have hmem : (a.1 * h.1)⁻¹ * a.1 = h.1⁻¹ := by group
    rw [hmem]
    exact H.inv_mem h.2
  rw [hcoset]
  rfl

private lemma mulAction_J_fourierVec (A H : Subgroup G) [A.Normal] (hA : IsElemAbelianTwo A)
    (χ : SignChar A H) (j : signOrbitSubgroup A H χ) :
    Representation.ofMulAction ℂ G (G ⧸ H) j.1 (fourierVec A H χ) =
      ((signCharExt A H χ j : ℤ) : ℂ) • fourierVec A H χ := by
  rcases mem_signOrbitSubgroup_iff.mp j.2 with ⟨a, ha, h, hh, hj⟩
  have hj_eq : j = ⟨a * h, mem_signOrbitSubgroup_iff.mpr ⟨a, ha, h, hh, rfl⟩⟩ :=
    Subtype.ext hj
  rw [hj_eq, signCharExt_apply_mul χ ha hh]
  change Representation.ofMulAction ℂ G (G ⧸ H) (a * h) (fourierVec A H χ) =
    ((χ.toMonoidHom ⟨a, ha⟩ : ℤ) : ℂ) • fourierVec A H χ
  rw [map_mul, Module.End.mul_apply]
  rcases Subgroup.mem_map.mp hh with ⟨h', hh'stab, hh'eq⟩
  rw [Subgroup.coe_subtype] at hh'eq
  have hh_act :
      Representation.ofMulAction ℂ G (G ⧸ H) h (fourierVec A H χ) = fourierVec A H χ := by
    rw [← hh'eq, mulAction_H_fourierVec A H χ h', hh'stab]
  rw [hh_act]
  exact mulAction_A_fourierVec A H hA χ ⟨a, ha⟩

/-- `G`-equivariant linear map `Ind_{J_χ}^G χ̃ →ₗ[ℂ] ℂ[G / H]` sending `IndV.mk x z ↦ z • (x⁻¹ • e_χ)`. -/
private noncomputable def orbitToPerm (A H : Subgroup G) [A.Normal] (hA : IsElemAbelianTwo A)
    (χ : SignChar A H) :
    Representation.IndV (signOrbitSubgroup A H χ).subtype (signRep (signCharExt A H χ)) →ₗ[ℂ]
      MonoidAlgebra ℂ (G ⧸ H) :=
  Representation.Coinvariants.lift _
    (TensorProduct.lift
      (maLinearLift (fun x : G =>
        LinearMap.toSpanSingleton ℂ (MonoidAlgebra ℂ (G ⧸ H))
          (Representation.ofMulAction ℂ G (G ⧸ H) x⁻¹ (fourierVec A H χ)))))
    (fun j => by
      apply TensorProduct.ext
      apply MonoidAlgebra.lhom_ext'
      intro x
      apply LinearMap.ext_ring
      apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply,
        TensorProduct.lift.tmul, MonoidAlgebra.lsingle_apply, Representation.tprod_apply,
        TensorProduct.map_tmul, MonoidHom.comp_apply, Subgroup.coe_subtype,
        Representation.leftRegular, Representation.ofMulAction_single, smul_eq_mul,
        signRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply,
        maLinearLift_single, one_smul, LinearMap.toSpanSingleton_apply]
      rw [mul_one, mul_inv_rev, map_mul, Module.End.mul_apply]
      have hjinv :
          Representation.ofMulAction ℂ G (G ⧸ H) j.1⁻¹ (fourierVec A H χ) =
            ((signCharExt A H χ j : ℤ) : ℂ) • fourierVec A H χ := by
        have h := mulAction_J_fourierVec A H hA χ j⁻¹
        simpa only [Subgroup.coe_inv, map_inv, units_int_inv] using h
      rw [hjinv, map_smul, smul_smul, units_int_sq, one_smul])

private lemma orbitToPerm_mk (A H : Subgroup G) [A.Normal] (hA : IsElemAbelianTwo A)
    (χ : SignChar A H) (x : G) (z : ℂ) :
    orbitToPerm A H hA χ
      (Representation.IndV.mk (signOrbitSubgroup A H χ).subtype (signRep (signCharExt A H χ)) x z) =
    z • Representation.ofMulAction ℂ G (G ⧸ H) x⁻¹ (fourierVec A H χ) := by
  simp only [orbitToPerm, Representation.IndV.mk, LinearMap.comp_apply, TensorProduct.mk_apply,
    Representation.Coinvariants.lift_mk, TensorProduct.lift.tmul, maLinearLift_single, one_smul,
    LinearMap.toSpanSingleton_apply]

private lemma orbitToPerm_equivariant (A H : Subgroup G) [A.Normal] (hA : IsElemAbelianTwo A)
    (χ : SignChar A H) (g : G) :
    orbitToPerm A H hA χ ∘ₗ
      Representation.ind (signOrbitSubgroup A H χ).subtype (signRep (signCharExt A H χ)) g =
    Representation.ofMulAction ℂ G (G ⧸ H) g ∘ₗ orbitToPerm A H hA χ := by
  apply Representation.IndV.hom_ext
  intro x
  apply LinearMap.ext_ring
  change orbitToPerm A H hA χ
      (Representation.ind (signOrbitSubgroup A H χ).subtype (signRep (signCharExt A H χ)) g
        (Representation.IndV.mk (signOrbitSubgroup A H χ).subtype (signRep (signCharExt A H χ)) x 1)) =
    Representation.ofMulAction ℂ G (G ⧸ H) g
      (orbitToPerm A H hA χ
        (Representation.IndV.mk (signOrbitSubgroup A H χ).subtype (signRep (signCharExt A H χ)) x 1))
  rw [Representation.ind_mk, orbitToPerm_mk, orbitToPerm_mk, one_smul, one_smul,
    mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]

/-- Combined `G`-equivariant linear map `signOrbitIndSum A H →ₗ[ℂ] ℂ[G / H]`. -/
private noncomputable def signOrbitToPermMap (A H : Subgroup G) [A.Normal]
    (hA : IsElemAbelianTwo A) :
    (∀ o : SignOrbitClass A H,
      Representation.IndV
        (signOrbitSubgroup A H (signOrbitRep o)).subtype
        (signRep (signCharExt A H (signOrbitRep o)))) →ₗ[ℂ]
      MonoidAlgebra ℂ (G ⧸ H) :=
  ∑ o : SignOrbitClass A H,
    orbitToPerm A H hA (signOrbitRep o) ∘ₗ LinearMap.proj o

/-- Component `Ψ_o : ℂ[G / H] →ₗ[ℂ] Ind_{J_o}^G χ̃_o` sending
`[g H] ↦ (|A| · |H_{χ_o}|)⁻¹ • ∑_{h : H} IndV.mk (g * h)⁻¹ 1`. -/
private noncomputable def permToOrbitComp (A H : Subgroup G) [A.Normal]
    (o : SignOrbitClass A H) :
    MonoidAlgebra ℂ (G ⧸ H) →ₗ[ℂ]
      Representation.IndV
        (signOrbitSubgroup A H (signOrbitRep o)).subtype
        (signRep (signCharExt A H (signOrbitRep o))) :=
  let χ := signOrbitRep o
  let c : ℂ := ((Fintype.card A : ℂ) * (Fintype.card (MulAction.stabilizer H χ) : ℂ))⁻¹
  let onCoset : G ⧸ H → Representation.IndV (signOrbitSubgroup A H χ).subtype
      (signRep (signCharExt A H χ)) :=
    Quotient.lift
      (fun g : G =>
        c • ∑ h : H, Representation.IndV.mk (signOrbitSubgroup A H χ).subtype
          (signRep (signCharExt A H χ)) (g * h.1)⁻¹ 1)
      (fun g₁ g₂ hrel => by
        have hmem : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
        let h₀ : H := ⟨g₁⁻¹ * g₂, hmem⟩
        congr 1
        refine (Equiv.sum_comp (Equiv.mulLeft h₀) _).symm.trans ?_
        refine Finset.sum_congr rfl (fun h _ => ?_)
        change Representation.IndV.mk (signOrbitSubgroup A H χ).subtype
            (signRep (signCharExt A H χ)) (g₁ * (h₀ * h).1)⁻¹ 1 = _
        have heq : g₁ * (h₀ * h).1 = g₂ * h.1 := by
          change g₁ * ((g₁⁻¹ * g₂) * h.1) = g₂ * h.1
          group
        rw [heq])
  maLinearLift onCoset

private lemma permToOrbitComp_single (A H : Subgroup G) [A.Normal]
    (o : SignOrbitClass A H) (g : G) :
    permToOrbitComp A H o (MonoidAlgebra.single ((g : G) : G ⧸ H) 1) =
      ((Fintype.card A : ℂ) * (Fintype.card (MulAction.stabilizer H (signOrbitRep o)) : ℂ))⁻¹ •
        ∑ h : H, Representation.IndV.mk (signOrbitSubgroup A H (signOrbitRep o)).subtype
          (signRep (signCharExt A H (signOrbitRep o))) (g * h.1)⁻¹ 1 := by
  simp only [permToOrbitComp, maLinearLift_single, one_smul]
  rfl

private lemma permToOrbitComp_equivariant (A H : Subgroup G) [A.Normal]
    (o : SignOrbitClass A H) (g : G) :
    permToOrbitComp A H o ∘ₗ Representation.ofMulAction ℂ G (G ⧸ H) g =
      Representation.ind (signOrbitSubgroup A H (signOrbitRep o)).subtype
        (signRep (signCharExt A H (signOrbitRep o))) g ∘ₗ permToOrbitComp A H o := by
  apply MonoidAlgebra.lhom_ext'
  intro q
  refine QuotientGroup.induction_on q (fun x => ?_)
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, Representation.ofMulAction_single]
  change permToOrbitComp A H o (MonoidAlgebra.single (((g * x : G) : G ⧸ H)) 1) =
    Representation.ind _ _ g (permToOrbitComp A H o (MonoidAlgebra.single ((x : G) : G ⧸ H) 1))
  rw [permToOrbitComp_single, permToOrbitComp_single, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [Representation.ind_mk]
  have heq : (g * x * h.1)⁻¹ = (x * h.1)⁻¹ * g⁻¹ := by group
  rw [heq]

/-- Combined `G`-equivariant linear map `ℂ[G / H] →ₗ[ℂ] signOrbitIndSum A H`. -/
private noncomputable def permToSignOrbitMap (A H : Subgroup G) [A.Normal] :
    MonoidAlgebra ℂ (G ⧸ H) →ₗ[ℂ]
      (∀ o : SignOrbitClass A H,
        Representation.IndV
          (signOrbitSubgroup A H (signOrbitRep o)).subtype
          (signRep (signCharExt A H (signOrbitRep o)))) :=
  LinearMap.pi (fun o => permToOrbitComp A H o)

private lemma signOrbit_left_inv (A H : Subgroup G) [A.Normal] (hA : IsElemAbelianTwo A) :
    (signOrbitToPermMap A H hA).comp (permToSignOrbitMap A H) = LinearMap.id := by
  have h1 :
      signOrbitToPermMap A H hA (permToSignOrbitMap A H (MonoidAlgebra.single ((1 : G) : G ⧸ H) 1)) =
        MonoidAlgebra.single ((1 : G) : G ⧸ H) 1 := by
    have hcardA_ne : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hstep1 :
        signOrbitToPermMap A H hA
          (permToSignOrbitMap A H (MonoidAlgebra.single ((1 : G) : G ⧸ H) 1)) =
        (Fintype.card A : ℂ)⁻¹ •
          ∑ o : SignOrbitClass A H,
            (Fintype.card (MulAction.stabilizer H (signOrbitRep o)) : ℂ)⁻¹ •
              ∑ h : H, fourierVec A H (h • signOrbitRep o) := by
      simp only [signOrbitToPermMap, permToSignOrbitMap, LinearMap.sum_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.pi_apply, permToOrbitComp_single,
        one_mul, map_smul, map_sum]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun o _ => ?_)
      rw [smul_smul, ← mul_inv]
      congr 1
      refine Finset.sum_congr rfl (fun h _ => ?_)
      change orbitToPerm A H hA (signOrbitRep o)
        (Representation.IndV.mk (signOrbitSubgroup A H (signOrbitRep o)).subtype
          (signRep (signCharExt A H (signOrbitRep o))) h.1⁻¹ 1) = _
      rw [orbitToPerm_mk, inv_inv, one_smul]
      exact mulAction_H_fourierVec A H (signOrbitRep o) h
    have horbit_sum :
        ∀ o : SignOrbitClass A H,
          (Fintype.card (MulAction.stabilizer H (signOrbitRep o)) : ℂ)⁻¹ •
            ∑ h : H, fourierVec A H (h • signOrbitRep o) =
          ∑ χ : SignChar A H,
            if (Quotient.mk (MulAction.orbitRel H (SignChar A H)) χ) = o then
              fourierVec A H χ
            else 0 := by
      intro o
      set χ₀ := signOrbitRep o
      have hstab_ne : (Fintype.card (MulAction.stabilizer H χ₀) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hfiber :
          ∑ h : H, fourierVec A H (h • χ₀) =
          ∑ χ : SignChar A H,
            (Finset.card (Finset.univ.filter (fun h : H => h • χ₀ = χ)) : ℂ) •
              fourierVec A H χ := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun h : H => h • χ₀)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        have hcongr :
            ∑ h ∈ Finset.univ.filter (fun h : H => h • χ₀ = χ), fourierVec A H (h • χ₀) =
            ∑ _h ∈ Finset.univ.filter (fun h : H => h • χ₀ = χ), fourierVec A H χ :=
          Finset.sum_congr rfl (fun h hh => by rw [(Finset.mem_filter.mp hh).2])
        rw [hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
      rw [hfiber, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun χ _ => ?_)
      split_ifs with hq
      · have hrel : MulAction.orbitRel H (SignChar A H) χ χ₀ := by
          have ho : Quotient.mk (MulAction.orbitRel H (SignChar A H)) χ₀ = o := Quotient.out_eq o
          exact Quotient.exact (hq.trans ho.symm)
        rcases hrel with ⟨h₀, hh₀⟩
        have hh₀' : h₀ • χ₀ = χ := hh₀
        let eFib : { h : H // h • χ₀ = χ } ≃ MulAction.stabilizer H χ₀ :=
          { toFun := fun ⟨h, hh⟩ => ⟨h₀⁻¹ * h, by
              change (h₀⁻¹ * h) • χ₀ = χ₀
              rw [mul_smul, hh, ← hh₀', inv_smul_smul]⟩
            invFun := fun ⟨s, hs⟩ => ⟨h₀ * s, by
              rw [mul_smul, hs, hh₀']⟩
            left_inv := fun ⟨h, _⟩ => by ext; simp
            right_inv := fun ⟨s, _⟩ => by ext; simp }
        have hcard_eq :
            (Finset.univ.filter (fun h : H => h • χ₀ = χ)).card =
              Fintype.card (MulAction.stabilizer H χ₀) := by
          rw [← Fintype.card_subtype]
          exact Fintype.card_congr eFib
        rw [hcard_eq, smul_smul, inv_mul_cancel₀ hstab_ne, one_smul]
      · have hempty : Finset.univ.filter (fun h : H => h • χ₀ = χ) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro h _ hh
          apply hq
          have ho : Quotient.mk (MulAction.orbitRel H (SignChar A H)) χ₀ = o := Quotient.out_eq o
          rw [← ho]
          exact Quotient.sound ⟨h, hh⟩
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_smul, smul_zero]
    rw [hstep1]
    simp_rw [horbit_sum]
    rw [Finset.sum_comm]
    have hcollapse :
        ∑ χ : SignChar A H,
          ∑ o : SignOrbitClass A H,
            (if Quotient.mk (MulAction.orbitRel H (SignChar A H)) χ = o then
              fourierVec A H χ else 0) =
        ∑ χ : SignChar A H, fourierVec A H χ := by
      refine Finset.sum_congr rfl (fun χ _ => by simp)
    rw [hcollapse]
    unfold fourierVec
    rw [Finset.sum_comm]
    have hsum_single :
        ∀ a : A,
          ∑ χ : SignChar A H,
            MonoidAlgebra.single ((a.1 : G) : G ⧸ H) ((χ.toMonoidHom a : ℤ) : ℂ) =
          MonoidAlgebra.single ((a.1 : G) : G ⧸ H)
            (∑ χ : SignChar A H, ((χ.toMonoidHom a : ℤ) : ℂ)) := fun a => by
      apply (MonoidAlgebra.coeffAddEquiv (R := ℂ) (M := G ⧸ H)).injective
      rw [map_sum]
      ext q
      change (∑ χ : SignChar A H,
          Finsupp.single ((a.1 : G) : G ⧸ H) ((χ.toMonoidHom a : ℤ) : ℂ)) q =
        Finsupp.single ((a.1 : G) : G ⧸ H) (∑ χ : SignChar A H, ((χ.toMonoidHom a : ℤ) : ℂ)) q
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
      split_ifs <;> simp
    simp_rw [hsum_single, sum_signChar_eval hA]
    have hfilter_eq :
        ∑ a : A, MonoidAlgebra.single ((a.1 : G) : G ⧸ H)
            (if a.1 ∈ H then (Fintype.card (SignChar A H) : ℂ) else 0) =
        ((Fintype.card (H.subgroupOf A) : ℂ) * (Fintype.card (SignChar A H) : ℂ)) •
          MonoidAlgebra.single ((1 : G) : G ⧸ H) 1 := by
      have hterm :
          ∀ a : A,
            MonoidAlgebra.single ((a.1 : G) : G ⧸ H)
              (if a.1 ∈ H then (Fintype.card (SignChar A H) : ℂ) else 0) =
            if a.1 ∈ H then
              MonoidAlgebra.single ((1 : G) : G ⧸ H) (Fintype.card (SignChar A H) : ℂ)
            else 0 := fun a => by
        split_ifs with ha
        · have hq1 : ((a.1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
            rw [QuotientGroup.eq]; simpa using H.inv_mem ha
          rw [hq1]
        · exact MonoidAlgebra.single_zero _
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
      have hcardS :
          (Finset.univ.filter (fun a : A => a.1 ∈ H)).card =
            Fintype.card (H.subgroupOf A) := by
        rw [← Fintype.card_subtype]
        rfl
      rw [hcardS, MonoidAlgebra.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul,
        mul_one]
    rw [hfilter_eq, smul_smul]
    have hcard_prod :
        (Fintype.card (H.subgroupOf A) : ℂ) * (Fintype.card (SignChar A H) : ℂ) =
          (Fintype.card A : ℂ) := by
      have h := (signChar_duality A H hA).1
      exact_mod_cast (mul_comm _ _).trans h
    rw [hcard_prod, inv_mul_cancel₀ hcardA_ne, one_smul]
  apply MonoidAlgebra.lhom_ext'
  intro q
  refine QuotientGroup.induction_on q (fun g => ?_)
  apply LinearMap.ext_ring
  have hsingle : MonoidAlgebra.single ((g : G) : G ⧸ H) (1 : ℂ) =
      Representation.ofMulAction ℂ G (G ⧸ H) g (MonoidAlgebra.single ((1 : G) : G ⧸ H) 1) := by
    rw [Representation.ofMulAction_single]; change _ = MonoidAlgebra.single ((g * 1 : G) : G ⧸ H) 1
    rw [mul_one]
  have heq_toPerm :
      signOrbitToPermMap A H hA ∘ₗ signOrbitIndSum A H g =
        Representation.ofMulAction ℂ G (G ⧸ H) g ∘ₗ signOrbitToPermMap A H hA := by
    apply LinearMap.ext; intro v
    simp only [signOrbitToPermMap, signOrbitIndSum, directSumRep, LinearMap.comp_apply,
      LinearMap.sum_apply, LinearMap.proj_apply, map_sum]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    exact LinearMap.ext_iff.mp (orbitToPerm_equivariant A H hA (signOrbitRep o) g) (v o)
  have heq_fromPerm :
      permToSignOrbitMap A H ∘ₗ Representation.ofMulAction ℂ G (G ⧸ H) g =
        signOrbitIndSum A H g ∘ₗ permToSignOrbitMap A H := by
    apply LinearMap.ext; intro v
    ext o
    exact LinearMap.ext_iff.mp (permToOrbitComp_equivariant A H o g) v
  simp only [LinearMap.comp_apply, LinearMap.id_apply, MonoidAlgebra.lsingle_apply]
  rw [hsingle]
  have h2 := LinearMap.ext_iff.mp heq_fromPerm (MonoidAlgebra.single ((1 : G) : G ⧸ H) 1)
  have h3 := LinearMap.ext_iff.mp heq_toPerm
    (permToSignOrbitMap A H (MonoidAlgebra.single ((1 : G) : G ⧸ H) 1))
  simp only [LinearMap.comp_apply] at h2 h3
  rw [h2, h3, h1]

private lemma signOrbit_right_inv (A H : Subgroup G) [A.Normal] (hA : IsElemAbelianTwo A) :
    (permToSignOrbitMap A H).comp (signOrbitToPermMap A H hA) = LinearMap.id := by
  have hcomp :
      ∀ (o o' : SignOrbitClass A H),
        permToOrbitComp A H o' (fourierVec A H (signOrbitRep o)) =
          if o' = o then
            Representation.IndV.mk (signOrbitSubgroup A H (signOrbitRep o')).subtype
              (signRep (signCharExt A H (signOrbitRep o'))) 1 1
          else 0 := by
    intro o o'
    set χ := signOrbitRep o
    set χ' := signOrbitRep o'
    unfold fourierVec
    rw [map_sum]
    have hterm :
        ∀ a : A,
          permToOrbitComp A H o'
            (MonoidAlgebra.single ((a.1 : G) : G ⧸ H) ((χ.toMonoidHom a : ℤ) : ℂ)) =
          ((Fintype.card A : ℂ) * (Fintype.card (MulAction.stabilizer H χ') : ℂ))⁻¹ •
            ∑ h : H,
              (((χ.toMonoidHom a : ℤ) : ℂ) * (((h • χ').toMonoidHom a : ℤ) : ℂ)) •
                Representation.IndV.mk (signOrbitSubgroup A H χ').subtype
                  (signRep (signCharExt A H χ')) h.1⁻¹ 1 := fun a => by
      have hs :
          MonoidAlgebra.single ((a.1 : G) : G ⧸ H) ((χ.toMonoidHom a : ℤ) : ℂ) =
          ((χ.toMonoidHom a : ℤ) : ℂ) • MonoidAlgebra.single ((a.1 : G) : G ⧸ H) 1 := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_smul, permToOrbitComp_single, smul_comm, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun h _ => ?_)
      have hainv : a.1⁻¹ = a.1 := inv_eq_of_mul_eq_one_right (hA a.1 a.2)
      have hconjA : h.1⁻¹ * a.1 * h.1 ∈ A :=
        Subgroup.Normal.conj_mem' ‹A.Normal› a.1 a.2 h.1
      have hfact : (a.1 * h.1)⁻¹ = (h.1⁻¹ * a.1 * h.1) * h.1⁻¹ := by
        rw [mul_inv_rev, hainv]; group
      rw [hfact]
      let j : signOrbitSubgroup A H χ' :=
        ⟨h.1⁻¹ * a.1 * h.1, Subgroup.mem_sup_left hconjA⟩
      have hj_eval : signCharExt A H χ' j = (h • χ').toMonoidHom a := by
        have h1 := signCharExt_apply_mul χ' hconjA (signStabilizer A H χ').one_mem
        have hj_eq :
            (⟨(h.1⁻¹ * a.1 * h.1) * 1,
              mem_signOrbitSubgroup_iff.mpr
                ⟨h.1⁻¹ * a.1 * h.1, hconjA, 1, (signStabilizer A H χ').one_mem, rfl⟩⟩ :
              signOrbitSubgroup A H χ') = j := by
          ext; simp [j]
        rw [hj_eq] at h1
        exact h1
      change ((χ.toMonoidHom a : ℤ) : ℂ) •
        Representation.IndV.mk (signOrbitSubgroup A H χ').subtype
          (signRep (signCharExt A H χ')) (j.1 * h.1⁻¹) 1 = _
      rw [indV_mk_mul_left, hj_eval, smul_smul]
    simp_rw [hterm]
    rw [← Finset.smul_sum, Finset.sum_comm]
    have hinner :
        ∀ h : H,
          ∑ a : A,
            (((χ.toMonoidHom a : ℤ) : ℂ) * (((h • χ').toMonoidHom a : ℤ) : ℂ)) •
              Representation.IndV.mk (signOrbitSubgroup A H χ').subtype
                (signRep (signCharExt A H χ')) h.1⁻¹ 1 =
          (if χ = h • χ' then (Fintype.card A : ℂ) else 0) •
            Representation.IndV.mk (signOrbitSubgroup A H χ').subtype
              (signRep (signCharExt A H χ')) h.1⁻¹ 1 := fun h => by
      rw [← Finset.sum_smul, sum_signChar_orthog]
    simp_rw [hinner]
    split_ifs with hoo'
    · subst hoo'
      have hcardA_ne : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hstab_ne : (Fintype.card (MulAction.stabilizer H χ') : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hsum_stab :
          ∑ h : H,
            (if χ' = h • χ' then (Fintype.card A : ℂ) else 0) •
              Representation.IndV.mk (signOrbitSubgroup A H χ').subtype
                (signRep (signCharExt A H χ')) h.1⁻¹ 1 =
          ((Fintype.card (MulAction.stabilizer H χ') : ℂ) * (Fintype.card A : ℂ)) •
            Representation.IndV.mk (signOrbitSubgroup A H χ').subtype
              (signRep (signCharExt A H χ')) 1 1 := by
        have hterm2 :
            ∀ h : H,
              (if χ' = h • χ' then (Fintype.card A : ℂ) else 0) •
                Representation.IndV.mk (signOrbitSubgroup A H χ').subtype
                  (signRep (signCharExt A H χ')) h.1⁻¹ 1 =
              if h ∈ MulAction.stabilizer H χ' then
                (Fintype.card A : ℂ) •
                  Representation.IndV.mk (signOrbitSubgroup A H χ').subtype
                    (signRep (signCharExt A H χ')) 1 1
              else 0 := fun h => by
          by_cases hs : h ∈ MulAction.stabilizer H χ'
          · have hst : χ' = h • χ' := hs.symm
            split_ifs
            have hinv_stab : h.1⁻¹ ∈ signStabilizer A H χ' :=
              Subgroup.mem_map.mpr ⟨h⁻¹, (MulAction.stabilizer H χ').inv_mem hs, rfl⟩
            let j : signOrbitSubgroup A H χ' :=
              ⟨h.1⁻¹, Subgroup.mem_sup_right hinv_stab⟩
            have hj_eval : signCharExt A H χ' j = 1 := by
              have h1 := signCharExt_apply_mul χ' A.one_mem hinv_stab
              have hj_eq :
                  (⟨1 * h.1⁻¹,
                    mem_signOrbitSubgroup_iff.mpr
                      ⟨1, A.one_mem, h.1⁻¹, hinv_stab, rfl⟩⟩ :
                    signOrbitSubgroup A H χ') = j := by
                ext; simp [j]
              rw [hj_eq] at h1
              exact h1.trans (map_one χ'.toMonoidHom)
            have hmk :
                Representation.IndV.mk (signOrbitSubgroup A H χ').subtype
                  (signRep (signCharExt A H χ')) h.1⁻¹ 1 =
                Representation.IndV.mk (signOrbitSubgroup A H χ').subtype
                  (signRep (signCharExt A H χ')) 1 1 := by
              have hm := indV_mk_mul_left (signCharExt A H χ') j 1 1
              simpa only [j, mul_one, hj_eval, Units.val_one, Int.cast_one, one_smul] using hm
            rw [hmk]
          · have hst : χ' ≠ h • χ' := fun h1 => hs h1.symm
            simp only [hst, hs, ↓reduceIte, zero_smul]
        simp_rw [hterm2, ← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
          smul_smul]
        have hcard_f :
            (Finset.univ.filter (fun h : H => h ∈ MulAction.stabilizer H χ')).card =
              Fintype.card (MulAction.stabilizer H χ') := by
          rw [← Fintype.card_subtype]
        rw [hcard_f]
      rw [hsum_stab, smul_smul, mul_comm (Fintype.card (MulAction.stabilizer H χ') : ℂ),
        inv_mul_cancel₀ (mul_ne_zero hcardA_ne hstab_ne), one_smul]
    · have hzero :
          ∀ h : H,
            (if χ = h • χ' then (Fintype.card A : ℂ) else 0) •
              Representation.IndV.mk (signOrbitSubgroup A H χ').subtype
                (signRep (signCharExt A H χ')) h.1⁻¹ 1 = 0 := fun h => by
        have hne : χ ≠ h • χ' := by
          intro heq
          apply hoo'
          have h1 : Quotient.mk (MulAction.orbitRel H (SignChar A H)) χ = o := Quotient.out_eq o
          have h2 : Quotient.mk (MulAction.orbitRel H (SignChar A H)) χ' = o' := Quotient.out_eq o'
          rw [← h1, ← h2]
          have hrel : MulAction.orbitRel H (SignChar A H) χ χ' := ⟨h, heq.symm⟩
          exact (Quotient.sound hrel).symm
        simp only [hne, ↓reduceIte, zero_smul]
      rw [Finset.sum_eq_zero (fun h _ => hzero h), smul_zero]
  apply LinearMap.ext; intro v
  ext o'
  simp only [LinearMap.comp_apply, LinearMap.id_apply, permToSignOrbitMap, LinearMap.pi_apply,
    signOrbitToPermMap, LinearMap.sum_apply, LinearMap.proj_apply, map_sum]
  have hsingle :
      ∀ o : SignOrbitClass A H,
        permToOrbitComp A H o' (orbitToPerm A H hA (signOrbitRep o) (v o)) =
          if h : o' = o then h ▸ v o else 0 := by
    intro o
    by_cases h : o' = o
    · subst h
      simp only [↓reduceDIte]
      have hmap :
          permToOrbitComp A H o' ∘ₗ orbitToPerm A H hA (signOrbitRep o') = LinearMap.id := by
        apply Representation.IndV.hom_ext
        intro x
        apply LinearMap.ext_ring
        change permToOrbitComp A H o'
            (orbitToPerm A H hA (signOrbitRep o')
              (Representation.IndV.mk (signOrbitSubgroup A H (signOrbitRep o')).subtype
                (signRep (signCharExt A H (signOrbitRep o'))) x 1)) =
          Representation.IndV.mk (signOrbitSubgroup A H (signOrbitRep o')).subtype
            (signRep (signCharExt A H (signOrbitRep o'))) x 1
        rw [orbitToPerm_mk, one_smul]
        have heq := LinearMap.ext_iff.mp (permToOrbitComp_equivariant A H o' x⁻¹)
          (fourierVec A H (signOrbitRep o'))
        simp only [LinearMap.comp_apply] at heq
        rw [heq, hcomp o' o']
        simp only [↓reduceIte, Representation.ind_mk, one_mul, inv_inv]
      exact LinearMap.ext_iff.mp hmap (v o')
    · simp only [h, ↓reduceDIte]
      have hmap :
          permToOrbitComp A H o' ∘ₗ orbitToPerm A H hA (signOrbitRep o) = 0 := by
        apply Representation.IndV.hom_ext
        intro x
        apply LinearMap.ext_ring
        change permToOrbitComp A H o'
            (orbitToPerm A H hA (signOrbitRep o)
              (Representation.IndV.mk (signOrbitSubgroup A H (signOrbitRep o)).subtype
                (signRep (signCharExt A H (signOrbitRep o))) x 1)) = 0
        rw [orbitToPerm_mk, one_smul]
        have heq := LinearMap.ext_iff.mp (permToOrbitComp_equivariant A H o' x⁻¹)
          (fourierVec A H (signOrbitRep o))
        simp only [LinearMap.comp_apply] at heq
        rw [heq, hcomp o o', ite_eq_right (fun h1 => absurd h1 h), map_zero]
      exact LinearMap.ext_iff.mp hmap (v o)
  simp_rw [hsingle]
  rw [Finset.sum_eq_single o']
  · simp
  · intro o _ hne
    rw [dite_eq_right (fun h => absurd h.symm hne)]
  · intro h; exact absurd (Finset.mem_univ o') h

/-- Lemma 3.1 (`lem:signorbits`): `ℂ[G/H] ≃_G ⨁_{χ ∈ H \ \widehat{A/S}} Ind_{J_χ}^G χ̃`. -/
theorem sign_orbit_perm_iso_proof {G : Type} [Group G] [Fintype G]
    (A H : Subgroup G) [A.Normal] (hA : IsElemAbelianTwo A) :
    Nonempty ((Representation.ofMulAction ℂ G (G ⧸ H)).Equiv (signOrbitIndSum A H)) := by
  let e : MonoidAlgebra ℂ (G ⧸ H) ≃ₗ[ℂ]
      (∀ o : SignOrbitClass A H,
        Representation.IndV
          (signOrbitSubgroup A H (signOrbitRep o)).subtype
          (signRep (signCharExt A H (signOrbitRep o)))) :=
    { toFun := permToSignOrbitMap A H
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := signOrbitToPermMap A H hA
      left_inv := fun v => LinearMap.ext_iff.mp (signOrbit_left_inv A H hA) v
      right_inv := fun v => LinearMap.ext_iff.mp (signOrbit_right_inv A H hA) v }
  refine ⟨Representation.Equiv.mk e (fun g => ?_)⟩
  apply LinearMap.ext; intro v
  ext o
  exact LinearMap.ext_iff.mp (permToOrbitComp_equivariant A H o g) v

end Lemma31Proof

/-! ### Character identity for Lemma 3.1 -/

/-- Lemma 3.1 (Character Identity): For any finite group `G`, normal elementary abelian
`2`-subgroup `A ⊴ G`, and subgroup `H ≤ G`, the character of `ℂ[G/H]` equals the sum over
`H`-orbits on `\widehat{A/S}` of the characters of `Ind_{J_χ}^G χ̃`. -/
theorem sign_orbit_char_eq_proof {G : Type} [Group G] [Fintype G]
    (A H : Subgroup G) [A.Normal] (hA : IsElemAbelianTwo A) (g : G) :
    (Representation.ofMulAction ℂ G (G ⧸ H)).character g =
      ∑ o : SignOrbitClass A H,
        (Representation.ind
          (signOrbitSubgroup A H (signOrbitRep o)).subtype
          (signRep (signCharExt A H (signOrbitRep o)))).character g := by
  classical
  let e : MonoidAlgebra ℂ (G ⧸ H) ≃ₗ[ℂ]
      (∀ o : SignOrbitClass A H,
        Representation.IndV
          (signOrbitSubgroup A H (signOrbitRep o)).subtype
          (signRep (signCharExt A H (signOrbitRep o)))) :=
    { toFun := permToSignOrbitMap A H
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := signOrbitToPermMap A H hA
      left_inv := fun v => LinearMap.ext_iff.mp (signOrbit_left_inv A H hA) v
      right_inv := fun v => LinearMap.ext_iff.mp (signOrbit_right_inv A H hA) v }
  have hi : ∀ v, e (Representation.ofMulAction ℂ G (G ⧸ H) g v) = signOrbitIndSum A H g (e v) := by
    intro v; ext o
    exact LinearMap.ext_iff.mp (permToOrbitComp_equivariant A H o g) v
  let V := fun o : SignOrbitClass A H =>
    Representation.IndV
      (signOrbitSubgroup A H (signOrbitRep o)).subtype
      (signRep (signCharExt A H (signOrbitRep o)))
  let b : ∀ o : SignOrbitClass A H, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (V o)) ℂ (V o) :=
    fun o => Module.Basis.ofVectorSpace ℂ (V o)
  let _ : ∀ o : SignOrbitClass A H, Fintype (Module.Basis.ofVectorSpaceIndex ℂ (V o)) :=
    fun o => Fintype.ofFinite _
  let B := Pi.basis b
  let B' := B.map e.symm
  change LinearMap.trace ℂ (MonoidAlgebra ℂ (G ⧸ H)) (Representation.ofMulAction ℂ G (G ⧸ H) g) =
    ∑ o : SignOrbitClass A H, LinearMap.trace ℂ (V o) _
  rw [LinearMap.trace_eq_matrix_trace ℂ B']
  simp_rw [fun o => LinearMap.trace_eq_matrix_trace ℂ (b o)]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun o _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [LinearMap.toMatrix_apply, B', Module.Basis.map_apply, Module.Basis.map_repr,
    LinearEquiv.trans_apply, LinearEquiv.symm_symm, hi, e.apply_symm_apply]
  simp only [B, Pi.basis_apply, Pi.basis_repr, signOrbitIndSum, directSumRep, MonoidHom.coe_mk,
    OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  simp

/-! ### Non-split central extension verification (`Q_8`) -/

private lemma mem_q8_center_iff (x : QuaternionGroup 2) :
    x ∈ Subgroup.zpowers (QuaternionGroup.a (2 : ZMod (2 * 2))) ↔
      x = QuaternionGroup.a (0 : ZMod (2 * 2)) ∨ x = QuaternionGroup.a (2 : ZMod (2 * 2)) := by
  constructor
  · intro hx
    rcases Subgroup.mem_zpowers_iff.mp hx with ⟨k, rfl⟩
    have hpow : ∀ n : ℕ,
        (QuaternionGroup.a (2 : ZMod (2 * 2))) ^ n = QuaternionGroup.a (0 : ZMod (2 * 2)) ∨
        (QuaternionGroup.a (2 : ZMod (2 * 2))) ^ n = QuaternionGroup.a (2 : ZMod (2 * 2)) := by
      intro n
      induction n with
      | zero => left; rfl
      | succ n ih =>
        rw [pow_succ]
        rcases ih with h | h <;> rw [h]
        · right; decide
        · left; decide
    have hinv : (QuaternionGroup.a (2 : ZMod (2 * 2)))⁻¹ =
        QuaternionGroup.a (2 : ZMod (2 * 2)) := by decide
    cases k with
    | ofNat n => simpa using hpow n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, hinv]
      exact hpow (n + 1)
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

/-- Section 3.1 Non-Split Verification (`Q_8`): Lemma 3.1 holds on the non-split central
extension `1 → Z(Q_8) → Q_8 → C_2 × C_2 → 1`. -/
theorem non_split_q8_sign_orbits_proof :
    let A : Subgroup (QuaternionGroup 2) := Subgroup.zpowers (QuaternionGroup.a 2)
    let H : Subgroup (QuaternionGroup 2) := Subgroup.zpowers (QuaternionGroup.a 1)
    ∃ (hANorm : A.Normal),
      IsElemAbelianTwo A ∧
      (∀ K : Subgroup (QuaternionGroup 2), K ⊓ A = ⊥ → K ⊔ A = ⊤ → False) ∧
      Nonempty ((Representation.ofMulAction ℂ (QuaternionGroup 2) (QuaternionGroup 2 ⧸ H)).Equiv
        (@signOrbitIndSum (QuaternionGroup 2) _ A H hANorm)) := by
  dsimp only
  set A : Subgroup (QuaternionGroup 2) := Subgroup.zpowers (QuaternionGroup.a 2)
  set H : Subgroup (QuaternionGroup 2) := Subgroup.zpowers (QuaternionGroup.a 1)
  have hANorm : A.Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [mem_q8_center_iff] at hn ⊢
    rcases hn with rfl | rfl
    · left; revert g; decide
    · right; revert g; decide
  have hA : IsElemAbelianTwo A := by
    intro a ha
    rw [mem_q8_center_iff] at ha
    rcases ha with rfl | rfl <;> decide
  have hq8_sq : ∀ x : QuaternionGroup 2, x ≠ 1 →
      x = QuaternionGroup.a (2 : ZMod (2 * 2)) ∨ x * x = QuaternionGroup.a (2 : ZMod (2 * 2)) := by
    decide
  have ha2_ne1 : (QuaternionGroup.a (2 : ZMod (2 * 2)) : QuaternionGroup 2) ≠ 1 := by decide
  have hno_comp : ∀ K : Subgroup (QuaternionGroup 2), K ⊓ A = ⊥ → K ⊔ A = ⊤ → False := by
    intro K hinf hsup
    have hKbot : K = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Subgroup.mem_bot]
      by_contra hx1
      rcases hq8_sq x hx1 with rfl | hsq
      · have hmem : QuaternionGroup.a (2 : ZMod (2 * 2)) ∈ K ⊓ A :=
          ⟨hx, Subgroup.mem_zpowers _⟩
        rw [hinf, Subgroup.mem_bot] at hmem
        exact hx1 hmem
      · have hmem : QuaternionGroup.a (2 : ZMod (2 * 2)) ∈ K ⊓ A :=
          ⟨hsq ▸ K.mul_mem hx hx, Subgroup.mem_zpowers _⟩
        rw [hinf, Subgroup.mem_bot] at hmem
        exact ha2_ne1 hmem
    rw [hKbot, bot_sup_eq] at hsup
    have ha1 : QuaternionGroup.a (1 : ZMod (2 * 2)) ∈ A := hsup.symm ▸ Subgroup.mem_top _
    rw [mem_q8_center_iff] at ha1
    rcases ha1 with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  exact ⟨hANorm, hA, hno_comp, sign_orbit_perm_iso_proof A H hA⟩

end BSDRankTotallyReal
