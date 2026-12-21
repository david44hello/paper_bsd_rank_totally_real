-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankTotallyReal.Defs.CyclicPermBasis
public import Mathlib.RepresentationTheory.Induced
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

namespace BSDRankTotallyReal

/-- A subgroup `A ≤ G` is elementary abelian of exponent dividing `2`. -/
def IsElemAbelianTwo {G : Type} [Group G] (A : Subgroup G) : Prop :=
  ∀ a ∈ A, a * a = 1

/-- An elementary abelian `2`-subgroup is abelian. -/
theorem IsElemAbelianTwo.mul_comm {G : Type} [Group G] {A : Subgroup G}
    (hA : IsElemAbelianTwo A) {a b : G} (ha : a ∈ A) (hb : b ∈ A) : a * b = b * a := by
  have h1 : (a * b) * (a * b) = 1 := hA _ (A.mul_mem ha hb)
  have hinv : a⁻¹ = a := inv_eq_of_mul_eq_one_right (hA a ha)
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right (hA b hb)
  have hba : (a * b)⁻¹ = a * b := inv_eq_of_mul_eq_one_right h1
  have hmul : (a * b)⁻¹ = b⁻¹ * a⁻¹ := mul_inv_rev a b
  rw [hinv, hbinv] at hmul
  rw [← hba, hmul]

/-- A sign character of `A / (A ∩ H)` represented as a homomorphism `A →* ℤˣ` vanishing
(equal to `1`) on `A ∩ H`. -/
@[ext]
structure SignChar {G : Type} [Group G] (A H : Subgroup G) where
  toMonoidHom : A →* ℤˣ
  map_mem_H : ∀ a : A, a.1 ∈ H → toMonoidHom a = 1

/-- Left conjugation action of `H` on `SignChar A H` when `A` is normal in `G`:
`(h • χ)(a) = χ(h⁻¹ a h)`. -/
instance instMulActionSignChar {G : Type} [Group G] (A H : Subgroup G) [A.Normal] :
    MulAction H (SignChar A H) where
  smul h χ :=
    { toMonoidHom :=
        { toFun := fun a =>
            χ.toMonoidHom ⟨h.1⁻¹ * a.1 * h.1, Subgroup.Normal.conj_mem' ‹A.Normal› a.1 a.2 h.1⟩
          map_one' := by
            have h1 : (⟨h.1⁻¹ * (1 : A).1 * h.1,
                Subgroup.Normal.conj_mem' ‹A.Normal› (1 : A).1 (1 : A).2 h.1⟩ : A) = 1 := by
              ext; simp
            rw [h1, map_one]
          map_mul' := fun a b => by
            have hm : (⟨h.1⁻¹ * (a * b).1 * h.1,
                Subgroup.Normal.conj_mem' ‹A.Normal› (a * b).1 (a * b).2 h.1⟩ : A) =
                ⟨h.1⁻¹ * a.1 * h.1, Subgroup.Normal.conj_mem' ‹A.Normal› a.1 a.2 h.1⟩ *
                ⟨h.1⁻¹ * b.1 * h.1, Subgroup.Normal.conj_mem' ‹A.Normal› b.1 b.2 h.1⟩ := by
              ext; simp; group
            rw [hm, map_mul] }
      map_mem_H := fun a ha => by
        apply χ.map_mem_H
        exact H.mul_mem (H.mul_mem (H.inv_mem h.2) ha) h.2 }
  one_smul χ := by
    apply SignChar.ext; apply MonoidHom.ext; intro a
    change χ.toMonoidHom ⟨(1 : H).1⁻¹ * a.1 * (1 : H).1, _⟩ = χ.toMonoidHom a
    congr 1; ext; simp
  mul_smul h₁ h₂ χ := by
    apply SignChar.ext; apply MonoidHom.ext; intro a
    change χ.toMonoidHom ⟨(h₁ * h₂).1⁻¹ * a.1 * (h₁ * h₂).1, _⟩ =
      χ.toMonoidHom ⟨h₂.1⁻¹ * (h₁.1⁻¹ * a.1 * h₁.1) * h₂.1, _⟩
    congr 1; ext; simp; group

/-- The stabilizer `H_χ ≤ H` of `χ ∈ \widehat{A/S}` under conjugation, viewed as a subgroup of `G`. -/
def signStabilizer {G : Type} [Group G] (A H : Subgroup G) [A.Normal]
    (χ : SignChar A H) : Subgroup G :=
  Subgroup.map H.subtype (MulAction.stabilizer H χ)

/-- The subgroup `J_χ = A H_χ = A ⊔ H_χ ≤ G` of Section 3.1. -/
def signOrbitSubgroup {G : Type} [Group G] (A H : Subgroup G) [A.Normal]
    (χ : SignChar A H) : Subgroup G :=
  A ⊔ signStabilizer A H χ

/-- Every element of `J_χ = A ⊔ H_χ` factors as `a * h` with `a ∈ A` and `h ∈ H_χ`
(since `A` is normal in `G`). -/
theorem mem_signOrbitSubgroup_iff {G : Type} [Group G] {A H : Subgroup G} [A.Normal]
    {χ : SignChar A H} {x : G} :
    x ∈ signOrbitSubgroup A H χ ↔ ∃ a ∈ A, ∃ h ∈ signStabilizer A H χ, x = a * h := by
  unfold signOrbitSubgroup
  rw [← SetLike.mem_coe, Subgroup.normal_mul A (signStabilizer A H χ), Set.mem_mul]
  constructor
  · rintro ⟨a, ha, h, hh, rfl⟩; exact ⟨a, ha, h, hh, rfl⟩
  · rintro ⟨a, ha, h, hh, rfl⟩; exact ⟨a, ha, h, hh, rfl⟩

/-- The extended sign character `χ̃ : J_χ →* ℤˣ` defined by `χ̃(a * h) = χ(a)` for
`a ∈ A` and `h ∈ H_χ` (well-defined because `A ∩ H_χ = A ∩ H = S`, and a homomorphism
because `H_χ` fixes `χ`). -/
noncomputable def signCharExt {G : Type} [Group G] (A H : Subgroup G) [A.Normal]
    (χ : SignChar A H) : signOrbitSubgroup A H χ →* ℤˣ where
  toFun x :=
    let h := mem_signOrbitSubgroup_iff.mp x.2
    χ.toMonoidHom ⟨h.choose, h.choose_spec.1⟩
  map_one' := by
    have h := mem_signOrbitSubgroup_iff.mp (signOrbitSubgroup A H χ).one_mem
    set a := h.choose
    have ha : a ∈ A := h.choose_spec.1
    set b := h.choose_spec.2.choose
    have hb : b ∈ signStabilizer A H χ := h.choose_spec.2.choose_spec.1
    have hab : (1 : G) = a * b := h.choose_spec.2.choose_spec.2
    have ha_in_H : a ∈ H := by
      rcases Subgroup.mem_map.mp hb with ⟨b', _, hb'eq⟩
      have hab1 : a * (b' : G) = 1 := by rw [show (b' : G) = b from hb'eq, ← hab]
      have hab' : a = (b' : G)⁻¹ := eq_inv_of_mul_eq_one_left hab1
      rw [hab']; exact H.inv_mem b'.2
    exact χ.map_mem_H ⟨a, ha⟩ ha_in_H
  map_mul' x y := by
    have hx := mem_signOrbitSubgroup_iff.mp x.2
    have hy := mem_signOrbitSubgroup_iff.mp y.2
    have hxy := mem_signOrbitSubgroup_iff.mp ((signOrbitSubgroup A H χ).mul_mem x.2 y.2)
    set ax := hx.choose; have hax : ax ∈ A := hx.choose_spec.1
    set bx := hx.choose_spec.2.choose
    have hbx : bx ∈ signStabilizer A H χ := hx.choose_spec.2.choose_spec.1
    have hxeq : x.1 = ax * bx := hx.choose_spec.2.choose_spec.2
    set ay := hy.choose; have hay : ay ∈ A := hy.choose_spec.1
    set by_ := hy.choose_spec.2.choose
    have hby : by_ ∈ signStabilizer A H χ := hy.choose_spec.2.choose_spec.1
    have hyeq : y.1 = ay * by_ := hy.choose_spec.2.choose_spec.2
    set az := hxy.choose; have haz : az ∈ A := hxy.choose_spec.1
    set bz := hxy.choose_spec.2.choose
    have hbz : bz ∈ signStabilizer A H χ := hxy.choose_spec.2.choose_spec.1
    have hzeq : x.1 * y.1 = az * bz := hxy.choose_spec.2.choose_spec.2
    have hconjA : bx * ay * bx⁻¹ ∈ A := Subgroup.Normal.conj_mem ‹A.Normal› ay hay bx
    have hprod_eq : az * bz = (ax * (bx * ay * bx⁻¹)) * (bx * by_) := by
      rw [← hzeq, hxeq, hyeq]; group
    have hdiffA : (ax * (bx * ay * bx⁻¹))⁻¹ * az ∈ A :=
      A.mul_mem (A.inv_mem (A.mul_mem hax hconjA)) haz
    have hdiff_eq : (ax * (bx * ay * bx⁻¹))⁻¹ * az = (bx * by_) * bz⁻¹ := by
      calc (ax * (bx * ay * bx⁻¹))⁻¹ * az
          = (ax * (bx * ay * bx⁻¹))⁻¹ * (az * bz) * bz⁻¹ := by group
        _ = (ax * (bx * ay * bx⁻¹))⁻¹ * ((ax * (bx * ay * bx⁻¹)) * (bx * by_)) * bz⁻¹ := by
            rw [hprod_eq]
        _ = (bx * by_) * bz⁻¹ := by group
    have hdiffH : (ax * (bx * ay * bx⁻¹))⁻¹ * az ∈ H := by
      rw [hdiff_eq]
      rcases Subgroup.mem_map.mp hbx with ⟨bx', _, hbx'eq⟩
      rcases Subgroup.mem_map.mp hby with ⟨by', _, hby'eq⟩
      rcases Subgroup.mem_map.mp hbz with ⟨bz', _, hbz'eq⟩
      rw [← hbx'eq, ← hby'eq, ← hbz'eq]
      exact H.mul_mem (H.mul_mem bx'.2 by'.2) (H.inv_mem bz'.2)
    have hchi_diff : χ.toMonoidHom ⟨(ax * (bx * ay * bx⁻¹))⁻¹ * az, hdiffA⟩ = 1 :=
      χ.map_mem_H _ hdiffH
    have hchi_az : χ.toMonoidHom ⟨az, haz⟩ =
        χ.toMonoidHom ⟨ax, hax⟩ * χ.toMonoidHom ⟨bx * ay * bx⁻¹, hconjA⟩ := by
      have hdecomp : (⟨az, haz⟩ : A) =
          (⟨ax, hax⟩ * ⟨bx * ay * bx⁻¹, hconjA⟩) *
          ⟨(ax * (bx * ay * bx⁻¹))⁻¹ * az, hdiffA⟩ := by
        ext; simp; group
      rw [hdecomp, map_mul, map_mul, hchi_diff, mul_one]
    have hchi_conj : χ.toMonoidHom ⟨bx * ay * bx⁻¹, hconjA⟩ = χ.toMonoidHom ⟨ay, hay⟩ := by
      rcases Subgroup.mem_map.mp hbx with ⟨bx', hstab, hbx'eq⟩
      have hstab' : bx'⁻¹ • χ = χ := by
        rw [inv_smul_eq_iff]; exact hstab.symm
      have hact := congrArg (fun (c : SignChar A H) => c.toMonoidHom ⟨ay, hay⟩) hstab'
      have hsub : (⟨bx * ay * bx⁻¹, hconjA⟩ : A) =
          ⟨(bx'⁻¹ : H).1⁻¹ * ay * (bx'⁻¹ : H).1,
            Subgroup.Normal.conj_mem' ‹A.Normal› ay hay (bx'⁻¹ : H).1⟩ := by
        ext; simp [← hbx'eq]
      rw [hsub]
      exact hact
    rw [hchi_az, hchi_conj]

/-- Evaluation of `signCharExt` on a product `a * h` (`a ∈ A`, `h ∈ H_χ`). -/
theorem signCharExt_apply_mul {G : Type} [Group G] {A H : Subgroup G} [A.Normal]
    (χ : SignChar A H) {a h : G} (ha : a ∈ A) (hh : h ∈ signStabilizer A H χ) :
    signCharExt A H χ ⟨a * h, mem_signOrbitSubgroup_iff.mpr ⟨a, ha, h, hh, rfl⟩⟩ =
      χ.toMonoidHom ⟨a, ha⟩ := by
  have hx := mem_signOrbitSubgroup_iff.mp (mem_signOrbitSubgroup_iff.mpr ⟨a, ha, h, hh, rfl⟩)
  set a' := hx.choose; have ha' : a' ∈ A := hx.choose_spec.1
  set h' := hx.choose_spec.2.choose
  have hh' : h' ∈ signStabilizer A H χ := hx.choose_spec.2.choose_spec.1
  have heq : a * h = a' * h' := hx.choose_spec.2.choose_spec.2
  have hdiffA : a⁻¹ * a' ∈ A := A.mul_mem (A.inv_mem ha) ha'
  have hdiff_eq : a⁻¹ * a' = h * h'⁻¹ := by
    calc a⁻¹ * a' = a⁻¹ * (a' * h') * h'⁻¹ := by group
      _ = a⁻¹ * (a * h) * h'⁻¹ := by rw [← heq]
      _ = h * h'⁻¹ := by group
  have hdiffH : a⁻¹ * a' ∈ H := by
    rw [hdiff_eq]
    rcases Subgroup.mem_map.mp hh with ⟨h1, _, hh1eq⟩
    rcases Subgroup.mem_map.mp hh' with ⟨h2, _, hh2eq⟩
    rw [← hh1eq, ← hh2eq]
    exact H.mul_mem h1.2 (H.inv_mem h2.2)
  have h1 : χ.toMonoidHom ⟨a⁻¹ * a', hdiffA⟩ = 1 := χ.map_mem_H _ hdiffH
  have ha'_eq : (⟨a', ha'⟩ : A) = ⟨a, ha⟩ * ⟨a⁻¹ * a', hdiffA⟩ := by ext; simp
  change χ.toMonoidHom ⟨a', ha'⟩ = χ.toMonoidHom ⟨a, ha⟩
  rw [ha'_eq, map_mul, h1, mul_one]

/-- One-dimensional complex representation afforded by a sign character `η : J →* ℤˣ`. -/
def signRep {G : Type} [Group G] {J : Subgroup G} (η : J →* ℤˣ) :
    Representation ℂ J ℂ where
  toFun j := ((η j : ℤ) : ℂ) • LinearMap.id
  map_one' := by apply LinearMap.ext; intro z; simp
  map_mul' j₁ j₂ := by
    apply LinearMap.ext; intro z
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, map_mul,
      Units.val_mul, Int.cast_mul, smul_eq_mul]
    ring

/-- The set of `H`-orbits on `SignChar A H` (corresponding to `H \ \widehat{A/S}`). -/
abbrev SignOrbitClass {G : Type} [Group G] (A H : Subgroup G) [A.Normal] :=
  MulAction.orbitRel.Quotient H (SignChar A H)

/-- Finiteness of `SignChar A H` and `SignOrbitClass A H` when `G` is finite. -/
noncomputable instance instFintypeSignChar {G : Type} [Group G] [Fintype G] (A H : Subgroup G) :
    Fintype (SignChar A H) := by
  classical
  have : Finite (SignChar A H) :=
    Finite.of_injective (fun χ : SignChar A H => (fun a : A => χ.toMonoidHom a))
      (fun χ₁ χ₂ h => by
        apply SignChar.ext; apply MonoidHom.ext; intro a
        exact congrFun h a)
  exact Fintype.ofFinite (SignChar A H)

noncomputable instance instFintypeSignOrbitClass {G : Type} [Group G] [Fintype G]
    (A H : Subgroup G) [A.Normal] : Fintype (SignOrbitClass A H) := by
  classical
  have : Finite (SignOrbitClass A H) := Quotient.finite _
  exact Fintype.ofFinite (SignOrbitClass A H)

/-- Chosen representative for each `H`-orbit on `SignChar A H`. -/
noncomputable def signOrbitRep {G : Type} [Group G] {A H : Subgroup G} [A.Normal]
    (o : SignOrbitClass A H) : SignChar A H :=
  Quotient.out o

/-- The induced sign-orbit direct sum `⨁_{χ ∈ H \ \widehat{A/S}} Ind_{J_χ}^G χ̃` of Lemma 3.1. -/
noncomputable def signOrbitIndSum {G : Type} [Group G] (A H : Subgroup G) [A.Normal] :
    Representation ℂ G
      (∀ o : SignOrbitClass A H,
        Representation.IndV
          (signOrbitSubgroup A H (signOrbitRep o)).subtype
          (signRep (signCharExt A H (signOrbitRep o)))) :=
  directSumRep
    (fun o : SignOrbitClass A H =>
      Representation.IndV
        (signOrbitSubgroup A H (signOrbitRep o)).subtype
        (signRep (signCharExt A H (signOrbitRep o))))
    (fun o =>
      Representation.ind
        (signOrbitSubgroup A H (signOrbitRep o)).subtype
        (signRep (signCharExt A H (signOrbitRep o))))

/-- Finite-dimensionality of `MonoidAlgebra ℂ α` for any finite type `α`. -/
instance instFiniteDimensionalMonoidAlgebra {α : Type} [Fintype α] :
    FiniteDimensional ℂ (MonoidAlgebra ℂ α) := by
  classical
  let f : (α → ℂ) →ₗ[ℂ] MonoidAlgebra ℂ α :=
    { toFun := fun v => ∑ a : α, MonoidAlgebra.single a (v a)
      map_add' := fun v w => by
        simp only [Pi.add_apply, MonoidAlgebra.single_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
          MonoidAlgebra.smul_single] }
  refine Module.Finite.of_surjective f (fun x => ⟨fun a => x.coeff a, ?_⟩)
  change ∑ a : α, MonoidAlgebra.single a (x.coeff a) = x
  ext b
  simp

/-- Finite-dimensionality of `Representation.IndV φ ρ` when the target group `G` is finite
and `W` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalIndV {H G W : Type} [Group H] [Group G] [Fintype G]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (φ : H →* G) (ρ : Representation ℂ H W) :
    FiniteDimensional ℂ (Representation.IndV φ ρ) := by
  have : FiniteDimensional ℂ (TensorProduct ℂ (MonoidAlgebra ℂ G) W) := inferInstance
  exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)

end BSDRankTotallyReal
