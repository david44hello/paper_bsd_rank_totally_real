-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankTotallyReal.Defs.QuarticD8

@[expose] public section

namespace BSDRankTotallyReal

open scoped BigOperators MonoidAlgebra

private lemma zmod4_cases (k : ZMod 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

open scoped Classical

/-! ### Helper lemmas for `D_8` subgroups, `MonoidAlgebra`, and `IndV` -/

private lemma units_int_sq_d8 (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma units_int_inv_d8 (u : ℤˣ) : u⁻¹ = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

private noncomputable def d8MaLift {α M : Type} [AddCommGroup M] [Module ℂ M]
    (f : α → M) : MonoidAlgebra ℂ α →ₗ[ℂ] M :=
  (Finsupp.linearCombination ℂ f).comp (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

private lemma d8MaLift_single {α M : Type} [AddCommGroup M] [Module ℂ M]
    (f : α → M) (a : α) (r : ℂ) :
    d8MaLift f (MonoidAlgebra.single a r) = r • f a := by
  change Finsupp.linearCombination ℂ f (Finsupp.single a r) = r • f a
  exact Finsupp.linearCombination_single ℂ r a

private lemma mem_d8SubA_iff (z : D8) :
    z ∈ d8SubA ↔
      z ∈ ({DihedralGroup.r 0, DihedralGroup.r 2,
        DihedralGroup.sr 0, DihedralGroup.sr 2} : Finset D8) := by
  refine ⟨mem_d8SubA_finset, fun hz => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact d8SubA.one_mem
  · have hr2 : DihedralGroup.r (2 : ZMod 4) = d8Rot ^ 2 := by decide
    rw [hr2]; exact Subgroup.subset_closure (by simp)
  · exact Subgroup.subset_closure (by simp [d8Conj])
  · have hsr2 : DihedralGroup.sr (2 : ZMod 4) = (d8Rot ^ 2) * d8Conj := by decide
    rw [hsr2]
    exact d8SubA.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

private lemma mem_d8SubH_mixed_iff (z : D8) :
    z ∈ d8SubH_mixed ↔ z = DihedralGroup.r 0 ∨ z = DihedralGroup.sr 0 := by
  constructor
  · intro hz
    rcases Subgroup.mem_zpowers_iff.mp hz with ⟨k, rfl⟩
    have hpow : ∀ n : ℕ, d8Conj ^ n = DihedralGroup.r 0 ∨ d8Conj ^ n = DihedralGroup.sr 0 := by
      intro n
      induction n with
      | zero => left; rfl
      | succ n ih =>
        rw [pow_succ]
        rcases ih with h | h <;> rw [h]
        · right; decide
        · left; decide
    have hinv : d8Conj⁻¹ = d8Conj := by decide
    cases k with
    | ofNat n => simpa using hpow n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, hinv]
      exact hpow (n + 1)
  · rintro (rfl | rfl)
    · exact d8SubH_mixed.one_mem
    · exact Subgroup.mem_zpowers d8Conj

private lemma mem_d8SubH_totImag_iff (z : D8) :
    z ∈ d8SubH_totImag ↔ z = DihedralGroup.r 0 ∨ z = DihedralGroup.sr 1 := by
  have hgen : d8Rot⁻¹ * d8Conj = DihedralGroup.sr 1 := by decide
  constructor
  · intro hz
    rcases Subgroup.mem_zpowers_iff.mp hz with ⟨k, rfl⟩
    rw [hgen]
    have hpow : ∀ n : ℕ, (DihedralGroup.sr (1 : ZMod 4)) ^ n = DihedralGroup.r 0 ∨
        (DihedralGroup.sr (1 : ZMod 4)) ^ n = DihedralGroup.sr 1 := by
      intro n
      induction n with
      | zero => left; rfl
      | succ n ih =>
        rw [pow_succ]
        rcases ih with h | h <;> rw [h]
        · right; decide
        · left; decide
    have hinv : (DihedralGroup.sr (1 : ZMod 4))⁻¹ = DihedralGroup.sr 1 := by decide
    cases k with
    | ofNat n => simpa using hpow n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, hinv]
      exact hpow (n + 1)
  · rintro (rfl | rfl)
    · exact d8SubH_totImag.one_mem
    · rw [← hgen]; exact Subgroup.mem_zpowers _

private lemma d8_indV_mk_mul_left {J : Subgroup D8} (η : J →* ℤˣ) (j : J) (x : D8) (z : ℂ) :
    Representation.IndV.mk J.subtype (signRep η) (j.1 * x) z =
      ((η j : ℤ) : ℂ) • Representation.IndV.mk J.subtype (signRep η) x z := by
  have hrel :=
    Representation.Coinvariants.mk_self_apply
      (Representation.tprod ((Representation.leftRegular ℂ D8).comp J.subtype) (signRep η))
      j (MonoidAlgebra.single x (1 : ℂ) ⊗ₜ[ℂ] (((η j : ℤ) : ℂ) • z))
  have h1 :
      Representation.tprod ((Representation.leftRegular ℂ D8).comp J.subtype) (signRep η) j
        (MonoidAlgebra.single x (1 : ℂ) ⊗ₜ[ℂ] (((η j : ℤ) : ℂ) • z)) =
      MonoidAlgebra.single (j.1 * x) (1 : ℂ) ⊗ₜ[ℂ] z := by
    simp only [Representation.tprod_apply, TensorProduct.map_tmul, MonoidHom.comp_apply,
      Subgroup.coe_subtype, Representation.leftRegular, Representation.ofMulAction_single,
      smul_eq_mul, signRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply,
      LinearMap.id_apply]
    congr 1
    rw [← mul_assoc, units_int_sq_d8, one_mul]
  rw [h1] at hrel
  change Representation.Coinvariants.mk _ (MonoidAlgebra.single (j.1 * x) (1 : ℂ) ⊗ₜ[ℂ] z) =
    ((η j : ℤ) : ℂ) •
      Representation.Coinvariants.mk _ (MonoidAlgebra.single x (1 : ℂ) ⊗ₜ[ℂ] z)
  rw [hrel, TensorProduct.tmul_smul, map_smul]

/-- Generic `D_8`-equivariant linear map `Ind_J^{D_8} η →ₗ[ℂ] ℂ[D_8 / H]` from a `J`-eigenvector
`v` of weight `η`. -/
private noncomputable def d8EigenToPerm (H J : Subgroup D8) (η : J →* ℤˣ)
    (v : MonoidAlgebra ℂ (D8 ⧸ H))
    (hv : ∀ j : J, Representation.ofMulAction ℂ D8 (D8 ⧸ H) j.1 v = ((η j : ℤ) : ℂ) • v) :
    Representation.IndV J.subtype (signRep η) →ₗ[ℂ] MonoidAlgebra ℂ (D8 ⧸ H) :=
  Representation.Coinvariants.lift _
    (TensorProduct.lift
      (d8MaLift (fun x : D8 =>
        LinearMap.toSpanSingleton ℂ (MonoidAlgebra ℂ (D8 ⧸ H))
          (Representation.ofMulAction ℂ D8 (D8 ⧸ H) x⁻¹ v))))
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
        d8MaLift_single, one_smul, LinearMap.toSpanSingleton_apply]
      rw [mul_one, mul_inv_rev, map_mul, Module.End.mul_apply]
      have hjinv :
          Representation.ofMulAction ℂ D8 (D8 ⧸ H) j.1⁻¹ v = ((η j : ℤ) : ℂ) • v := by
        simpa only [Subgroup.coe_inv, map_inv, units_int_inv_d8] using hv j⁻¹
      rw [hjinv, map_smul, smul_smul, units_int_sq_d8, one_smul])

private lemma d8EigenToPerm_mk (H J : Subgroup D8) (η : J →* ℤˣ)
    (v : MonoidAlgebra ℂ (D8 ⧸ H))
    (hv : ∀ j : J, Representation.ofMulAction ℂ D8 (D8 ⧸ H) j.1 v = ((η j : ℤ) : ℂ) • v)
    (x : D8) (z : ℂ) :
    d8EigenToPerm H J η v hv (Representation.IndV.mk J.subtype (signRep η) x z) =
      z • Representation.ofMulAction ℂ D8 (D8 ⧸ H) x⁻¹ v := by
  simp only [d8EigenToPerm, Representation.IndV.mk, LinearMap.comp_apply, TensorProduct.mk_apply,
    Representation.Coinvariants.lift_mk, TensorProduct.lift.tmul, d8MaLift_single, one_smul,
    LinearMap.toSpanSingleton_apply]

private lemma d8EigenToPerm_equivariant (H J : Subgroup D8) (η : J →* ℤˣ)
    (v : MonoidAlgebra ℂ (D8 ⧸ H))
    (hv : ∀ j : J, Representation.ofMulAction ℂ D8 (D8 ⧸ H) j.1 v = ((η j : ℤ) : ℂ) • v)
    (g : D8) :
    d8EigenToPerm H J η v hv ∘ₗ Representation.ind J.subtype (signRep η) g =
      Representation.ofMulAction ℂ D8 (D8 ⧸ H) g ∘ₗ d8EigenToPerm H J η v hv := by
  apply Representation.IndV.hom_ext
  intro x
  apply LinearMap.ext_ring
  change d8EigenToPerm H J η v hv
      (Representation.ind J.subtype (signRep η) g
        (Representation.IndV.mk J.subtype (signRep η) x 1)) =
    Representation.ofMulAction ℂ D8 (D8 ⧸ H) g
      (d8EigenToPerm H J η v hv (Representation.IndV.mk J.subtype (signRep η) x 1))
  rw [Representation.ind_mk, d8EigenToPerm_mk, d8EigenToPerm_mk, one_smul, one_smul,
    mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]

/-- Generic `D_8`-equivariant linear map `ℂ[D_8 / H] →ₗ[ℂ] Ind_J^{D_8} η` sending
`[g H] ↦ c • ∑_{h : H} IndV.mk (g * h)⁻¹ 1`. -/
private noncomputable def d8PermToInd (H J : Subgroup D8) (η : J →* ℤˣ) (c : ℂ) :
    MonoidAlgebra ℂ (D8 ⧸ H) →ₗ[ℂ] Representation.IndV J.subtype (signRep η) :=
  let onCoset : D8 ⧸ H → Representation.IndV J.subtype (signRep η) :=
    Quotient.lift
      (fun g : D8 =>
        c • ∑ h : H, Representation.IndV.mk J.subtype (signRep η) (g * h.1)⁻¹ 1)
      (fun g₁ g₂ hrel => by
        have hmem : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
        let h₀ : H := ⟨g₁⁻¹ * g₂, hmem⟩
        congr 1
        refine (Equiv.sum_comp (Equiv.mulLeft h₀) _).symm.trans ?_
        refine Finset.sum_congr rfl (fun h _ => ?_)
        change Representation.IndV.mk J.subtype (signRep η) (g₁ * (h₀ * h).1)⁻¹ 1 = _
        have heq : g₁ * (h₀ * h).1 = g₂ * h.1 := by
          change g₁ * ((g₁⁻¹ * g₂) * h.1) = g₂ * h.1
          group
        rw [heq])
  d8MaLift onCoset

private lemma d8PermToInd_single (H J : Subgroup D8) (η : J →* ℤˣ) (c : ℂ) (g : D8) :
    d8PermToInd H J η c (MonoidAlgebra.single ((g : D8) : D8 ⧸ H) 1) =
      c • ∑ h : H, Representation.IndV.mk J.subtype (signRep η) (g * h.1)⁻¹ 1 := by
  simp only [d8PermToInd, d8MaLift_single, one_smul]
  rfl

private lemma d8PermToInd_equivariant (H J : Subgroup D8) (η : J →* ℤˣ) (c : ℂ) (g : D8) :
    d8PermToInd H J η c ∘ₗ Representation.ofMulAction ℂ D8 (D8 ⧸ H) g =
      Representation.ind J.subtype (signRep η) g ∘ₗ d8PermToInd H J η c := by
  apply MonoidAlgebra.lhom_ext'
  intro q
  refine QuotientGroup.induction_on q (fun x => ?_)
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, Representation.ofMulAction_single]
  change d8PermToInd H J η c (MonoidAlgebra.single (((g * x : D8) : D8 ⧸ H)) 1) =
    Representation.ind _ _ g (d8PermToInd H J η c (MonoidAlgebra.single ((x : D8) : D8 ⧸ H) 1))
  rw [d8PermToInd_single, d8PermToInd_single, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [Representation.ind_mk]
  have heq : (g * x * h.1)⁻¹ = (x * h.1)⁻¹ * g⁻¹ := by group
  rw [heq]

/-- Helper: build a `D_8`-representation equivalence `ℂ[D_8 / H] ≃ (Ind_J1 η1 × Ind_J2 η2) × Ind_J3 η3`
from three eigenvectors and three scalars checked only at the identity generator `1`. -/
private noncomputable def d8ThreeSumEquiv (H J₁ J₂ J₃ : Subgroup D8)
    (η₁ : J₁ →* ℤˣ) (η₂ : J₂ →* ℤˣ) (η₃ : J₃ →* ℤˣ)
    (v₁ v₂ v₃ : MonoidAlgebra ℂ (D8 ⧸ H))
    (hv₁ : ∀ j : J₁, Representation.ofMulAction ℂ D8 (D8 ⧸ H) j.1 v₁ = ((η₁ j : ℤ) : ℂ) • v₁)
    (hv₂ : ∀ j : J₂, Representation.ofMulAction ℂ D8 (D8 ⧸ H) j.1 v₂ = ((η₂ j : ℤ) : ℂ) • v₂)
    (hv₃ : ∀ j : J₃, Representation.ofMulAction ℂ D8 (D8 ⧸ H) j.1 v₃ = ((η₃ j : ℤ) : ℂ) • v₃)
    (c₁ c₂ c₃ : ℂ)
    (hleft :
      d8EigenToPerm H J₁ η₁ v₁ hv₁ (d8PermToInd H J₁ η₁ c₁ (MonoidAlgebra.single ((1 : D8) : D8 ⧸ H) 1)) +
      d8EigenToPerm H J₂ η₂ v₂ hv₂ (d8PermToInd H J₂ η₂ c₂ (MonoidAlgebra.single ((1 : D8) : D8 ⧸ H) 1)) +
      d8EigenToPerm H J₃ η₃ v₃ hv₃ (d8PermToInd H J₃ η₃ c₃ (MonoidAlgebra.single ((1 : D8) : D8 ⧸ H) 1)) =
      MonoidAlgebra.single ((1 : D8) : D8 ⧸ H) 1)
    (h11 : d8PermToInd H J₁ η₁ c₁ v₁ = Representation.IndV.mk J₁.subtype (signRep η₁) 1 1)
    (h12 : d8PermToInd H J₁ η₁ c₁ v₂ = 0)
    (h13 : d8PermToInd H J₁ η₁ c₁ v₃ = 0)
    (h21 : d8PermToInd H J₂ η₂ c₂ v₁ = 0)
    (h22 : d8PermToInd H J₂ η₂ c₂ v₂ = Representation.IndV.mk J₂.subtype (signRep η₂) 1 1)
    (h23 : d8PermToInd H J₂ η₂ c₂ v₃ = 0)
    (h31 : d8PermToInd H J₃ η₃ c₃ v₁ = 0)
    (h32 : d8PermToInd H J₃ η₃ c₃ v₂ = 0)
    (h33 : d8PermToInd H J₃ η₃ c₃ v₃ = Representation.IndV.mk J₃.subtype (signRep η₃) 1 1) :
    (Representation.ofMulAction ℂ D8 (D8 ⧸ H)).Equiv
      (prodRep
        (prodRep
          (Representation.ind J₁.subtype (signRep η₁))
          (Representation.ind J₂.subtype (signRep η₂)))
        (Representation.ind J₃.subtype (signRep η₃))) := by
  let f₁ := d8EigenToPerm H J₁ η₁ v₁ hv₁
  let f₂ := d8EigenToPerm H J₂ η₂ v₂ hv₂
  let f₃ := d8EigenToPerm H J₃ η₃ v₃ hv₃
  let g₁ := d8PermToInd H J₁ η₁ c₁
  let g₂ := d8PermToInd H J₂ η₂ c₂
  let g₃ := d8PermToInd H J₃ η₃ c₃
  let toFun : MonoidAlgebra ℂ (D8 ⧸ H) →ₗ[ℂ]
      (Representation.IndV J₁.subtype (signRep η₁) ×
        Representation.IndV J₂.subtype (signRep η₂)) ×
      Representation.IndV J₃.subtype (signRep η₃) :=
    (g₁.prod g₂).prod g₃
  let invFun :
      ((Representation.IndV J₁.subtype (signRep η₁) ×
        Representation.IndV J₂.subtype (signRep η₂)) ×
      Representation.IndV J₃.subtype (signRep η₃)) →ₗ[ℂ]
      MonoidAlgebra ℂ (D8 ⧸ H) :=
    (f₁.comp (LinearMap.fst _ _ _) + f₂.comp (LinearMap.snd _ _ _)).comp
      (LinearMap.fst _ _ _) +
    f₃.comp (LinearMap.snd _ _ _)
  have hcomp_diag :
      ∀ {Ja Jb : Subgroup D8} {ηa : Ja →* ℤˣ} {ηb : Jb →* ℤˣ}
        {va : MonoidAlgebra ℂ (D8 ⧸ H)}
        (hva : ∀ j : Ja, Representation.ofMulAction ℂ D8 (D8 ⧸ H) j.1 va = ((ηa j : ℤ) : ℂ) • va)
        {cb : ℂ},
        d8PermToInd H Jb ηb cb va = 0 →
        (d8PermToInd H Jb ηb cb).comp (d8EigenToPerm H Ja ηa va hva) = 0 := by
    intro Ja Jb ηa ηb va hva cb h0
    apply Representation.IndV.hom_ext
    intro x
    apply LinearMap.ext_ring
    change d8PermToInd H Jb ηb cb
      (d8EigenToPerm H Ja ηa va hva (Representation.IndV.mk Ja.subtype (signRep ηa) x 1)) = 0
    rw [d8EigenToPerm_mk, one_smul]
    have heq := LinearMap.ext_iff.mp (d8PermToInd_equivariant H Jb ηb cb x⁻¹) va
    simp only [LinearMap.comp_apply] at heq
    rw [heq, h0, map_zero]
  have hcomp_id :
      ∀ {Ja : Subgroup D8} {ηa : Ja →* ℤˣ}
        {va : MonoidAlgebra ℂ (D8 ⧸ H)}
        (hva : ∀ j : Ja, Representation.ofMulAction ℂ D8 (D8 ⧸ H) j.1 va = ((ηa j : ℤ) : ℂ) • va)
        {ca : ℂ},
        d8PermToInd H Ja ηa ca va = Representation.IndV.mk Ja.subtype (signRep ηa) 1 1 →
        (d8PermToInd H Ja ηa ca).comp (d8EigenToPerm H Ja ηa va hva) = LinearMap.id := by
    intro Ja ηa va hva ca hid
    apply Representation.IndV.hom_ext
    intro x
    apply LinearMap.ext_ring
    change d8PermToInd H Ja ηa ca
      (d8EigenToPerm H Ja ηa va hva (Representation.IndV.mk Ja.subtype (signRep ηa) x 1)) =
      Representation.IndV.mk Ja.subtype (signRep ηa) x 1
    rw [d8EigenToPerm_mk, one_smul]
    have heq := LinearMap.ext_iff.mp (d8PermToInd_equivariant H Ja ηa ca x⁻¹) va
    simp only [LinearMap.comp_apply] at heq
    rw [heq, hid, Representation.ind_mk, one_mul, inv_inv]
  have hL : invFun.comp toFun = LinearMap.id := by
    apply MonoidAlgebra.lhom_ext'
    intro q
    refine QuotientGroup.induction_on q (fun x => ?_)
    apply LinearMap.ext_ring
    have hsingle : MonoidAlgebra.single ((x : D8) : D8 ⧸ H) (1 : ℂ) =
        Representation.ofMulAction ℂ D8 (D8 ⧸ H) x (MonoidAlgebra.single ((1 : D8) : D8 ⧸ H) 1) := by
      rw [Representation.ofMulAction_single]
      change _ = MonoidAlgebra.single ((x * 1 : D8) : D8 ⧸ H) 1
      rw [mul_one]
    simp only [LinearMap.comp_apply, LinearMap.id_apply, MonoidAlgebra.lsingle_apply, toFun,
      invFun, LinearMap.add_apply, LinearMap.prod_apply, LinearMap.fst_apply, LinearMap.snd_apply]
    rw [hsingle]
    have e1 := LinearMap.ext_iff.mp (d8PermToInd_equivariant H J₁ η₁ c₁ x)
      (MonoidAlgebra.single ((1 : D8) : D8 ⧸ H) 1)
    have e2 := LinearMap.ext_iff.mp (d8PermToInd_equivariant H J₂ η₂ c₂ x)
      (MonoidAlgebra.single ((1 : D8) : D8 ⧸ H) 1)
    have e3 := LinearMap.ext_iff.mp (d8PermToInd_equivariant H J₃ η₃ c₃ x)
      (MonoidAlgebra.single ((1 : D8) : D8 ⧸ H) 1)
    have ef1 := LinearMap.ext_iff.mp (d8EigenToPerm_equivariant H J₁ η₁ v₁ hv₁ x)
      (g₁ (MonoidAlgebra.single ((1 : D8) : D8 ⧸ H) 1))
    have ef2 := LinearMap.ext_iff.mp (d8EigenToPerm_equivariant H J₂ η₂ v₂ hv₂ x)
      (g₂ (MonoidAlgebra.single ((1 : D8) : D8 ⧸ H) 1))
    have ef3 := LinearMap.ext_iff.mp (d8EigenToPerm_equivariant H J₃ η₃ v₃ hv₃ x)
      (g₃ (MonoidAlgebra.single ((1 : D8) : D8 ⧸ H) 1))
    simp only [LinearMap.comp_apply] at e1 e2 e3 ef1 ef2 ef3
    change f₁ (g₁ _) + f₂ (g₂ _) + f₃ (g₃ _) = _
    rw [e1, e2, e3, ef1, ef2, ef3, ← map_add, ← map_add, hleft]
  have hR : toFun.comp invFun = LinearMap.id := by
    have c11 := hcomp_id hv₁ h11
    have c12 := hcomp_diag hv₂ h12
    have c13 := hcomp_diag hv₃ h13
    have c21 := hcomp_diag hv₁ h21
    have c22 := hcomp_id hv₂ h22
    have c23 := hcomp_diag hv₃ h23
    have c31 := hcomp_diag hv₁ h31
    have c32 := hcomp_diag hv₂ h32
    have c33 := hcomp_id hv₃ h33
    apply LinearMap.ext
    rintro ⟨⟨x₁, x₂⟩, x₃⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toFun, invFun, LinearMap.add_apply,
      LinearMap.prod_apply, LinearMap.fst_apply, LinearMap.snd_apply, map_add]
    have r1 : g₁ (f₁ x₁) + g₁ (f₂ x₂) + g₁ (f₃ x₃) = x₁ := by
      have a1 := LinearMap.ext_iff.mp c11 x₁
      have a2 := LinearMap.ext_iff.mp c12 x₂
      have a3 := LinearMap.ext_iff.mp c13 x₃
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at a1 a2 a3
      rw [a1, a2, a3, add_zero, add_zero]
    have r2 : g₂ (f₁ x₁) + g₂ (f₂ x₂) + g₂ (f₃ x₃) = x₂ := by
      have a1 := LinearMap.ext_iff.mp c21 x₁
      have a2 := LinearMap.ext_iff.mp c22 x₂
      have a3 := LinearMap.ext_iff.mp c23 x₃
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at a1 a2 a3
      rw [a1, a2, a3, zero_add, add_zero]
    have r3 : g₃ (f₁ x₁) + g₃ (f₂ x₂) + g₃ (f₃ x₃) = x₃ := by
      have a1 := LinearMap.ext_iff.mp c31 x₁
      have a2 := LinearMap.ext_iff.mp c32 x₂
      have a3 := LinearMap.ext_iff.mp c33 x₃
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at a1 a2 a3
      rw [a1, a2, a3, zero_add, zero_add]
    exact Prod.ext (Prod.ext r1 r2) r3
  let e : MonoidAlgebra ℂ (D8 ⧸ H) ≃ₗ[ℂ]
      (Representation.IndV J₁.subtype (signRep η₁) ×
        Representation.IndV J₂.subtype (signRep η₂)) ×
      Representation.IndV J₃.subtype (signRep η₃) :=
    { toFun := toFun
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := invFun
      left_inv := fun v => LinearMap.ext_iff.mp hL v
      right_inv := fun v => LinearMap.ext_iff.mp hR v }
  refine Representation.Equiv.mk e (fun g => ?_)
  apply LinearMap.ext; intro v
  have e1 := LinearMap.ext_iff.mp (d8PermToInd_equivariant H J₁ η₁ c₁ g) v
  have e2 := LinearMap.ext_iff.mp (d8PermToInd_equivariant H J₂ η₂ c₂ g) v
  have e3 := LinearMap.ext_iff.mp (d8PermToInd_equivariant H J₃ η₃ c₃ g) v
  simp only [LinearMap.comp_apply] at e1 e2 e3
  exact Prod.ext (Prod.ext e1 e2) e3

/-! ### Explicit coset-sum calculations for `H = ⟨c⟩` and `H' = ⟨r⁻¹ c⟩` -/

private lemma coset_eq_mixed (x y : D8)
    (h : x⁻¹ * y = DihedralGroup.r 0 ∨ x⁻¹ * y = DihedralGroup.sr 0) :
    ((x : D8) : D8 ⧸ d8SubH_mixed) = ((y : D8) : D8 ⧸ d8SubH_mixed) := by
  rw [QuotientGroup.eq, mem_d8SubH_mixed_iff]
  exact h

private lemma sum_H_mixed {M : Type} [AddCommMonoid M] (f : d8SubH_mixed → M) :
    (∑ h : d8SubH_mixed, f h) =
      f ⟨DihedralGroup.r 0, d8SubH_mixed.one_mem⟩ +
      f ⟨DihedralGroup.sr 0, Subgroup.mem_zpowers d8Conj⟩ := by
  have huniv :
      (Finset.univ : Finset d8SubH_mixed) =
        {⟨DihedralGroup.r 0, d8SubH_mixed.one_mem⟩,
         ⟨DihedralGroup.sr 0, Subgroup.mem_zpowers d8Conj⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (mem_d8SubH_mixed_iff x).mp hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [huniv, Finset.sum_pair]
  intro h
  exact (by decide : DihedralGroup.r (0 : ZMod 4) ≠ DihedralGroup.sr 0) (congrArg Subtype.val h)

private lemma sum_H_totImag {M : Type} [AddCommMonoid M] (f : d8SubH_totImag → M) :
    (∑ h : d8SubH_totImag, f h) =
      f ⟨DihedralGroup.r 0, d8SubH_totImag.one_mem⟩ +
      f ⟨DihedralGroup.sr 1, (mem_d8SubH_totImag_iff _).mpr (Or.inr rfl)⟩ := by
  have huniv :
      (Finset.univ : Finset d8SubH_totImag) =
        {⟨DihedralGroup.r 0, d8SubH_totImag.one_mem⟩,
         ⟨DihedralGroup.sr 1, (mem_d8SubH_totImag_iff _).mpr (Or.inr rfl)⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (mem_d8SubH_totImag_iff x).mp hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [huniv, Finset.sum_pair]
  intro h
  exact (by decide : DihedralGroup.r (0 : ZMod 4) ≠ DihedralGroup.sr 1) (congrArg Subtype.val h)

private lemma coset_eq_totImag (x y : D8)
    (h : x⁻¹ * y = DihedralGroup.r 0 ∨ x⁻¹ * y = DihedralGroup.sr 1) :
    ((x : D8) : D8 ⧸ d8SubH_totImag) = ((y : D8) : D8 ⧸ d8SubH_totImag) := by
  rw [QuotientGroup.eq, mem_d8SubH_totImag_iff]
  exact h

/-- Section 3.4 (`ℚ(⁴√2)` Pure `D_8` Core): Inside `D_8 = Gal(ℚ(⁴√2, i) / ℚ)`, the subgroup
`H = ⟨c⟩` is not normal, `A = ⟨r^2, c⟩` is normal and elementary abelian of order `4`, and
`ℂ[D_8 / ⟨c⟩] ≃ 1 ⊕ ε_2 ⊕ Ind_A^{D_8} χ_{√2}`. -/
theorem d8_quartic_mixed_orbit_decomp_proof :
    ¬ d8SubH_mixed.Normal ∧
    d8SubA.Normal ∧
    IsElemAbelianTwo d8SubA ∧
    Nonempty ((Representation.ofMulAction ℂ D8 (D8 ⧸ d8SubH_mixed)).Equiv
      (prodRep
        (prodRep
          (Representation.ind (⊤ : Subgroup D8).subtype (signRep (1 : (⊤ : Subgroup D8) →* ℤˣ)))
          (Representation.ind (⊤ : Subgroup D8).subtype (signRep d8Eps2)))
        (Representation.ind d8SubA.subtype (signRep d8ChiSqrt2)))) := by
  have hHnotNorm : ¬ d8SubH_mixed.Normal := by
    intro hN
    have hc : d8Conj ∈ d8SubH_mixed := Subgroup.mem_zpowers d8Conj
    have hconj := Subgroup.Normal.conj_mem hN d8Conj hc d8Rot
    have heq : d8Rot * d8Conj * d8Rot⁻¹ = DihedralGroup.sr 2 := by decide
    rw [heq, mem_d8SubH_mixed_iff] at hconj
    rcases hconj with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have hANorm : d8SubA.Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [mem_d8SubA_iff] at hn ⊢
    revert n g hn; decide
  have hAelem : IsElemAbelianTwo d8SubA := by
    intro a ha
    rw [mem_d8SubA_iff] at ha
    revert a ha; decide
  let s : ZMod 4 → MonoidAlgebra ℂ (D8 ⧸ d8SubH_mixed) :=
    fun k => MonoidAlgebra.single ((DihedralGroup.r k : D8) : D8 ⧸ d8SubH_mixed) 1
  have hact_r : ∀ (j k : ZMod 4),
      Representation.ofMulAction ℂ D8 (D8 ⧸ d8SubH_mixed) (DihedralGroup.r j) (s k) =
        s (j + k) := fun j k => by
    simp only [s, Representation.ofMulAction_single]
    change MonoidAlgebra.single (((DihedralGroup.r j * DihedralGroup.r k : D8) : D8 ⧸ d8SubH_mixed)) 1 = _
    rw [DihedralGroup.r_mul_r]
  have hact_sr : ∀ (j k : ZMod 4),
      Representation.ofMulAction ℂ D8 (D8 ⧸ d8SubH_mixed) (DihedralGroup.sr j) (s k) =
        s (-j - k) := fun j k => by
    simp only [s, Representation.ofMulAction_single]
    congr 1
    change (((DihedralGroup.sr j * DihedralGroup.r k : D8) : D8 ⧸ d8SubH_mixed)) = _
    apply coset_eq_mixed
    right
    revert j k; decide
  let v₁ : MonoidAlgebra ℂ (D8 ⧸ d8SubH_mixed) := s 0 + s 1 + s 2 + s 3
  let v₂ : MonoidAlgebra ℂ (D8 ⧸ d8SubH_mixed) := s 0 - s 1 + s 2 - s 3
  let v₃ : MonoidAlgebra ℂ (D8 ⧸ d8SubH_mixed) := s 0 - s 2
  have hv₁ : ∀ j : (⊤ : Subgroup D8),
      Representation.ofMulAction ℂ D8 (D8 ⧸ d8SubH_mixed) j.1 v₁ =
        (((1 : (⊤ : Subgroup D8) →* ℤˣ) j : ℤ) : ℂ) • v₁ := by
    rintro ⟨g, _⟩
    simp only [MonoidHom.one_apply, Units.val_one, Int.cast_one, one_smul, v₁, map_add]
    cases g with
    | r j =>
      simp only [hact_r]
      fin_cases j
      · change s 0 + s 1 + s 2 + s 3 = s 0 + s 1 + s 2 + s 3; rfl
      · change s 1 + s 2 + s 3 + s 0 = s 0 + s 1 + s 2 + s 3; abel
      · change s 2 + s 3 + s 0 + s 1 = s 0 + s 1 + s 2 + s 3; abel
      · change s 3 + s 0 + s 1 + s 2 = s 0 + s 1 + s 2 + s 3; abel
    | sr j =>
      simp only [hact_sr]
      fin_cases j
      · change s 0 + s 3 + s 2 + s 1 = s 0 + s 1 + s 2 + s 3; abel
      · change s 3 + s 2 + s 1 + s 0 = s 0 + s 1 + s 2 + s 3; abel
      · change s 2 + s 1 + s 0 + s 3 = s 0 + s 1 + s 2 + s 3; abel
      · change s 1 + s 0 + s 3 + s 2 = s 0 + s 1 + s 2 + s 3; abel
  have hv₂ : ∀ j : (⊤ : Subgroup D8),
      Representation.ofMulAction ℂ D8 (D8 ⧸ d8SubH_mixed) j.1 v₂ =
        ((d8Eps2 j : ℤ) : ℂ) • v₂ := by
    rintro ⟨g, _⟩
    simp only [v₂, map_add, map_sub]
    cases g with
    | r j =>
      simp only [hact_r, d8Eps2, MonoidHom.coe_mk, OneHom.coe_mk]
      fin_cases j
      · change s 0 - s 1 + s 2 - s 3 = ((1 : ℤ) : ℂ) • (s 0 - s 1 + s 2 - s 3); simp
      · change s 1 - s 2 + s 3 - s 0 = ((-1 : ℤ) : ℂ) • (s 0 - s 1 + s 2 - s 3); simp; abel
      · change s 2 - s 3 + s 0 - s 1 = ((1 : ℤ) : ℂ) • (s 0 - s 1 + s 2 - s 3); simp; abel
      · change s 3 - s 0 + s 1 - s 2 = ((-1 : ℤ) : ℂ) • (s 0 - s 1 + s 2 - s 3); simp; abel
    | sr j =>
      simp only [hact_sr, d8Eps2, MonoidHom.coe_mk, OneHom.coe_mk]
      fin_cases j
      · change s 0 - s 3 + s 2 - s 1 = ((1 : ℤ) : ℂ) • (s 0 - s 1 + s 2 - s 3); simp; abel
      · change s 3 - s 2 + s 1 - s 0 = ((-1 : ℤ) : ℂ) • (s 0 - s 1 + s 2 - s 3); simp; abel
      · change s 2 - s 1 + s 0 - s 3 = ((1 : ℤ) : ℂ) • (s 0 - s 1 + s 2 - s 3); simp; abel
      · change s 1 - s 0 + s 3 - s 2 = ((-1 : ℤ) : ℂ) • (s 0 - s 1 + s 2 - s 3); simp; abel
  have hv₃ : ∀ j : d8SubA,
      Representation.ofMulAction ℂ D8 (D8 ⧸ d8SubH_mixed) j.1 v₃ =
        ((d8ChiSqrt2 j : ℤ) : ℂ) • v₃ := by
    rintro ⟨g, hg⟩
    have hg' := (mem_d8SubA_iff g).mp hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg'
    simp only [v₃, map_sub]
    rcases hg' with rfl | rfl | rfl | rfl
    · simp only [hact_r, d8ChiSqrt2, MonoidHom.coe_mk, OneHom.coe_mk]
      change s 0 - s 2 = ((1 : ℤ) : ℂ) • (s 0 - s 2); simp
    · simp only [hact_r, d8ChiSqrt2, MonoidHom.coe_mk, OneHom.coe_mk]
      change s 2 - s 0 = ((-1 : ℤ) : ℂ) • (s 0 - s 2); simp
    · simp only [hact_sr, d8ChiSqrt2, MonoidHom.coe_mk, OneHom.coe_mk]
      change s 0 - s 2 = ((1 : ℤ) : ℂ) • (s 0 - s 2); simp
    · simp only [hact_sr, d8ChiSqrt2, MonoidHom.coe_mk, OneHom.coe_mk]
      change s 2 - s 0 = ((-1 : ℤ) : ℂ) • (s 0 - s 2); simp
  have hg1_s : ∀ k : ZMod 4,
      d8PermToInd d8SubH_mixed (⊤ : Subgroup D8) (1 : (⊤ : Subgroup D8) →* ℤˣ) (1 / 8 : ℂ) (s k) =
        (1 / 4 : ℂ) • Representation.IndV.mk (⊤ : Subgroup D8).subtype
          (signRep (1 : (⊤ : Subgroup D8) →* ℤˣ)) 1 1 := fun k => by
    rw [d8PermToInd_single, sum_H_mixed]
    have h1 := d8_indV_mk_mul_left (1 : (⊤ : Subgroup D8) →* ℤˣ)
      ⟨(DihedralGroup.r k * DihedralGroup.r 0)⁻¹, Subgroup.mem_top _⟩ 1 1
    have h2 := d8_indV_mk_mul_left (1 : (⊤ : Subgroup D8) →* ℤˣ)
      ⟨(DihedralGroup.r k * DihedralGroup.sr 0)⁻¹, Subgroup.mem_top _⟩ 1 1
    simp only [mul_one, MonoidHom.one_apply, Units.val_one, Int.cast_one, one_smul] at h1 h2
    rw [h1, h2, ← two_smul ℂ, smul_smul]; norm_num
  have hg2_s : ∀ k : ZMod 4,
      d8PermToInd d8SubH_mixed (⊤ : Subgroup D8) d8Eps2 (1 / 8 : ℂ) (s k) =
        (if k.val % 2 = 0 then (1 / 4 : ℂ) else (-1 / 4 : ℂ)) •
          Representation.IndV.mk (⊤ : Subgroup D8).subtype (signRep d8Eps2) 1 1 := fun k => by
    rw [d8PermToInd_single, sum_H_mixed]
    have hm1 := d8_indV_mk_mul_left d8Eps2
      ⟨(DihedralGroup.r k * DihedralGroup.r 0)⁻¹, Subgroup.mem_top _⟩ 1 1
    have hm2 := d8_indV_mk_mul_left d8Eps2
      ⟨(DihedralGroup.r k * DihedralGroup.sr 0)⁻¹, Subgroup.mem_top _⟩ 1 1
    simp only [mul_one] at hm1 hm2
    rw [hm1, hm2, ← add_smul, smul_smul]
    congr 1
    rcases zmod4_cases k with rfl | rfl | rfl | rfl
    · have a : d8Eps2 ⟨(DihedralGroup.r 0 * DihedralGroup.r 0)⁻¹, Subgroup.mem_top _⟩ = 1 := by decide
      have b : d8Eps2 ⟨(DihedralGroup.r 0 * DihedralGroup.sr 0)⁻¹, Subgroup.mem_top _⟩ = 1 := by decide
      have c : (0 : ZMod 4).val % 2 = 0 := by decide
      rw [a, b, c]; norm_num
    · have a : d8Eps2 ⟨(DihedralGroup.r 1 * DihedralGroup.r 0)⁻¹, Subgroup.mem_top _⟩ = -1 := by decide
      have b : d8Eps2 ⟨(DihedralGroup.r 1 * DihedralGroup.sr 0)⁻¹, Subgroup.mem_top _⟩ = -1 := by decide
      have c : (1 : ZMod 4).val % 2 ≠ 0 := by decide
      rw [a, b, ite_eq_right (fun h => absurd h c)]; norm_num
    · have a : d8Eps2 ⟨(DihedralGroup.r 2 * DihedralGroup.r 0)⁻¹, Subgroup.mem_top _⟩ = 1 := by decide
      have b : d8Eps2 ⟨(DihedralGroup.r 2 * DihedralGroup.sr 0)⁻¹, Subgroup.mem_top _⟩ = 1 := by decide
      have c : (2 : ZMod 4).val % 2 = 0 := by decide
      rw [a, b, c]; norm_num
    · have a : d8Eps2 ⟨(DihedralGroup.r 3 * DihedralGroup.r 0)⁻¹, Subgroup.mem_top _⟩ = -1 := by decide
      have b : d8Eps2 ⟨(DihedralGroup.r 3 * DihedralGroup.sr 0)⁻¹, Subgroup.mem_top _⟩ = -1 := by decide
      have c : (3 : ZMod 4).val % 2 ≠ 0 := by decide
      rw [a, b, ite_eq_right (fun h => absurd h c)]; norm_num
  have hchi_r2 : d8ChiSqrt2 ⟨DihedralGroup.r 2, (mem_d8SubA_iff _).mpr (by decide)⟩ = -1 := by decide
  have hchi_sr0 : d8ChiSqrt2 ⟨DihedralGroup.sr 0, (mem_d8SubA_iff _).mpr (by decide)⟩ = 1 := by decide
  have hchi_sr2 : d8ChiSqrt2 ⟨DihedralGroup.sr 2, (mem_d8SubA_iff _).mpr (by decide)⟩ = -1 := by decide
  have hg3_s0 :
      d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 0) =
        (1 / 2 : ℂ) • Representation.IndV.mk d8SubA.subtype (signRep d8ChiSqrt2) 1 1 := by
    rw [d8PermToInd_single, sum_H_mixed]
    have hr0 : (DihedralGroup.r (0 : ZMod 4) * DihedralGroup.r 0)⁻¹ = 1 := by decide
    have hsr0 : (DihedralGroup.r (0 : ZMod 4) * DihedralGroup.sr 0)⁻¹ = DihedralGroup.sr 0 := by decide
    rw [hr0, hsr0]
    have hm := d8_indV_mk_mul_left d8ChiSqrt2
      ⟨DihedralGroup.sr 0, (mem_d8SubA_iff _).mpr (by decide)⟩ 1 1
    simp only [mul_one] at hm
    rw [hm, hchi_sr0, Units.val_one, Int.cast_one, one_smul, ← two_smul ℂ, smul_smul]; norm_num
  have hg3_s2 :
      d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 2) =
        (-1 / 2 : ℂ) • Representation.IndV.mk d8SubA.subtype (signRep d8ChiSqrt2) 1 1 := by
    rw [d8PermToInd_single, sum_H_mixed]
    have hr2 : (DihedralGroup.r (2 : ZMod 4) * DihedralGroup.r 0)⁻¹ = DihedralGroup.r 2 := by decide
    have hsr2 : (DihedralGroup.r (2 : ZMod 4) * DihedralGroup.sr 0)⁻¹ = DihedralGroup.sr 2 := by decide
    rw [hr2, hsr2]
    have hm1 := d8_indV_mk_mul_left d8ChiSqrt2
      ⟨DihedralGroup.r 2, (mem_d8SubA_iff _).mpr (by decide)⟩ 1 1
    have hm2 := d8_indV_mk_mul_left d8ChiSqrt2
      ⟨DihedralGroup.sr 2, (mem_d8SubA_iff _).mpr (by decide)⟩ 1 1
    simp only [mul_one] at hm1 hm2
    rw [hm1, hm2, hchi_r2, hchi_sr2, ← add_smul, smul_smul]; norm_num
  have hg3_s1_s3 :
      d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 1) +
      d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 3) = 0 := by
    rw [d8PermToInd_single, d8PermToInd_single, sum_H_mixed, sum_H_mixed]
    have e1 : (DihedralGroup.r (1 : ZMod 4) * DihedralGroup.r 0)⁻¹ = DihedralGroup.r 3 := by decide
    have e2 : (DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 0)⁻¹ = DihedralGroup.sr 3 := by decide
    have e3 : (DihedralGroup.r (3 : ZMod 4) * DihedralGroup.r 0)⁻¹ =
        DihedralGroup.r 2 * DihedralGroup.r 3 := by decide
    have e4 : (DihedralGroup.r (3 : ZMod 4) * DihedralGroup.sr 0)⁻¹ =
        DihedralGroup.r 2 * DihedralGroup.sr 3 := by decide
    rw [e1, e2, e3, e4]
    have hm3 := d8_indV_mk_mul_left d8ChiSqrt2
      ⟨DihedralGroup.r 2, (mem_d8SubA_iff _).mpr (by decide)⟩ (DihedralGroup.r 3) 1
    have hm4 := d8_indV_mk_mul_left d8ChiSqrt2
      ⟨DihedralGroup.r 2, (mem_d8SubA_iff _).mpr (by decide)⟩ (DihedralGroup.sr 3) 1
    rw [hm3, hm4, hchi_r2]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
      smul_add, smul_neg]
    abel
  have hv0 : (0 : ZMod 4).val % 2 = 0 := by decide
  have hv1' : (1 : ZMod 4).val % 2 ≠ 0 := by decide
  have hv2' : (2 : ZMod 4).val % 2 = 0 := by decide
  have hv3' : (3 : ZMod 4).val % 2 ≠ 0 := by decide
  refine ⟨hHnotNorm, hANorm, hAelem, ⟨d8ThreeSumEquiv d8SubH_mixed ⊤ ⊤ d8SubA 1 d8Eps2 d8ChiSqrt2
    v₁ v₂ v₃ hv₁ hv₂ hv₃ (1 / 8 : ℂ) (1 / 8 : ℂ) (1 / 4 : ℂ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩⟩
  · -- hleft
    change d8EigenToPerm _ _ _ _ _ (d8PermToInd _ _ _ _ (s 0)) +
      d8EigenToPerm _ _ _ _ _ (d8PermToInd _ _ _ _ (s 0)) +
      d8EigenToPerm _ _ _ _ _ (d8PermToInd _ _ _ _ (s 0)) = s 0
    rw [hg1_s 0, hg2_s 0, hg3_s0, hv0]
    simp only [↓reduceIte, map_smul, d8EigenToPerm_mk, inv_one, map_one, Module.End.one_apply,
      one_smul, v₁, v₂, v₃]
    module
  · -- h11
    simp only [v₁, map_add, hg1_s]; module
  · -- h12
    simp only [v₂, map_add, map_sub, hg1_s]; module
  · -- h13
    simp only [v₃, map_sub, hg1_s]; module
  · -- h21
    simp only [v₁, map_add, hg2_s, hv0, hv2', ↓reduceIte,
      ite_eq_right (fun h => absurd h hv1'), ite_eq_right (fun h => absurd h hv3')]
    module
  · -- h22
    simp only [v₂, map_add, map_sub, hg2_s, hv0, hv2', ↓reduceIte,
      ite_eq_right (fun h => absurd h hv1'), ite_eq_right (fun h => absurd h hv3')]
    module
  · -- h23
    simp only [v₃, map_sub, hg2_s, hv0, hv2', ↓reduceIte]
    module
  · -- h31
    simp only [v₁, map_add]
    have hre :
        d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 0) +
        d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 1) +
        d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 2) +
        d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 3) =
        (d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 0) +
         d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 2)) +
        (d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 1) +
         d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 3)) := by abel
    rw [hre, hg3_s0, hg3_s2, hg3_s1_s3]; module
  · -- h32
    simp only [v₂, map_add, map_sub]
    have hre :
        d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 0) -
        d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 1) +
        d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 2) -
        d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 3) =
        (d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 0) +
         d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 2)) -
        (d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 1) +
         d8PermToInd d8SubH_mixed d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 3)) := by abel
    rw [hre, hg3_s0, hg3_s2, hg3_s1_s3]; module
  · -- h33
    simp only [v₃, map_sub, hg3_s0, hg3_s2]; module

/-- Section 3.4 (`ℚ(⁴√(-2))` Pure `D_8` Core): Inside `D_8`, the subgroup `H' = ⟨r⁻¹ c⟩`
fixing `ℚ(α)` (`α = (1 + i) / ⁴√2`, `α^4 = -2`) is not normal, `A ∩ H' = 1`, and
`ℂ[D_8 / H'] ≃ 1 ⊕ ε_{-2} ⊕ Ind_A^{D_8} χ_{√2}`. -/
theorem d8_quartic_tot_imag_orbit_decomp_proof :
    ¬ d8SubH_totImag.Normal ∧
    d8SubA ⊓ d8SubH_totImag = ⊥ ∧
    Nonempty ((Representation.ofMulAction ℂ D8 (D8 ⧸ d8SubH_totImag)).Equiv
      (prodRep
        (prodRep
          (Representation.ind (⊤ : Subgroup D8).subtype (signRep (1 : (⊤ : Subgroup D8) →* ℤˣ)))
          (Representation.ind (⊤ : Subgroup D8).subtype (signRep d8EpsNeg2)))
        (Representation.ind d8SubA.subtype (signRep d8ChiSqrt2)))) := by
  have hHnotNorm : ¬ d8SubH_totImag.Normal := by
    intro hN
    have hg : d8Rot⁻¹ * d8Conj ∈ d8SubH_totImag := Subgroup.mem_zpowers _
    have hconj := Subgroup.Normal.conj_mem hN (d8Rot⁻¹ * d8Conj) hg d8Rot
    have heq : d8Rot * (d8Rot⁻¹ * d8Conj) * d8Rot⁻¹ = DihedralGroup.sr 3 := by decide
    rw [heq, mem_d8SubH_totImag_iff] at hconj
    rcases hconj with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have hinf : d8SubA ⊓ d8SubH_totImag = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxA, hxH⟩
    change x ∈ d8SubA at hxA
    change x ∈ d8SubH_totImag at hxH
    rw [mem_d8SubA_iff] at hxA
    rw [mem_d8SubH_totImag_iff] at hxH
    rw [Subgroup.mem_bot]
    revert x hxA hxH; decide
  let s : ZMod 4 → MonoidAlgebra ℂ (D8 ⧸ d8SubH_totImag) :=
    fun k => MonoidAlgebra.single ((DihedralGroup.r k : D8) : D8 ⧸ d8SubH_totImag) 1
  have hact_r : ∀ (j k : ZMod 4),
      Representation.ofMulAction ℂ D8 (D8 ⧸ d8SubH_totImag) (DihedralGroup.r j) (s k) =
        s (j + k) := fun j k => by
    simp only [s, Representation.ofMulAction_single]
    change MonoidAlgebra.single (((DihedralGroup.r j * DihedralGroup.r k : D8) : D8 ⧸ d8SubH_totImag)) 1 = _
    rw [DihedralGroup.r_mul_r]
  have hact_sr : ∀ (j k : ZMod 4),
      Representation.ofMulAction ℂ D8 (D8 ⧸ d8SubH_totImag) (DihedralGroup.sr j) (s k) =
        s (1 - j - k) := fun j k => by
    simp only [s, Representation.ofMulAction_single]
    congr 1
    change (((DihedralGroup.sr j * DihedralGroup.r k : D8) : D8 ⧸ d8SubH_totImag)) = _
    apply coset_eq_totImag
    right
    revert j k; decide
  let w₁ : MonoidAlgebra ℂ (D8 ⧸ d8SubH_totImag) := s 0 + s 1 + s 2 + s 3
  let w₂ : MonoidAlgebra ℂ (D8 ⧸ d8SubH_totImag) := s 0 - s 1 + s 2 - s 3
  let w₃ : MonoidAlgebra ℂ (D8 ⧸ d8SubH_totImag) := s 0 + s 1 - s 2 - s 3
  have hw₁ : ∀ j : (⊤ : Subgroup D8),
      Representation.ofMulAction ℂ D8 (D8 ⧸ d8SubH_totImag) j.1 w₁ =
        (((1 : (⊤ : Subgroup D8) →* ℤˣ) j : ℤ) : ℂ) • w₁ := by
    rintro ⟨g, _⟩
    simp only [MonoidHom.one_apply, Units.val_one, Int.cast_one, one_smul, w₁, map_add]
    cases g with
    | r j =>
      simp only [hact_r]
      fin_cases j
      · change s 0 + s 1 + s 2 + s 3 = s 0 + s 1 + s 2 + s 3; rfl
      · change s 1 + s 2 + s 3 + s 0 = s 0 + s 1 + s 2 + s 3; abel
      · change s 2 + s 3 + s 0 + s 1 = s 0 + s 1 + s 2 + s 3; abel
      · change s 3 + s 0 + s 1 + s 2 = s 0 + s 1 + s 2 + s 3; abel
    | sr j =>
      simp only [hact_sr]
      fin_cases j
      · change s 1 + s 0 + s 3 + s 2 = s 0 + s 1 + s 2 + s 3; abel
      · change s 0 + s 3 + s 2 + s 1 = s 0 + s 1 + s 2 + s 3; abel
      · change s 3 + s 2 + s 1 + s 0 = s 0 + s 1 + s 2 + s 3; abel
      · change s 2 + s 1 + s 0 + s 3 = s 0 + s 1 + s 2 + s 3; abel
  have hw₂ : ∀ j : (⊤ : Subgroup D8),
      Representation.ofMulAction ℂ D8 (D8 ⧸ d8SubH_totImag) j.1 w₂ =
        ((d8EpsNeg2 j : ℤ) : ℂ) • w₂ := by
    rintro ⟨g, _⟩
    simp only [w₂, map_add, map_sub]
    cases g with
    | r j =>
      simp only [hact_r, d8EpsNeg2, MonoidHom.coe_mk, OneHom.coe_mk]
      fin_cases j
      · change s 0 - s 1 + s 2 - s 3 = ((1 : ℤ) : ℂ) • (s 0 - s 1 + s 2 - s 3); simp
      · change s 1 - s 2 + s 3 - s 0 = ((-1 : ℤ) : ℂ) • (s 0 - s 1 + s 2 - s 3); simp; abel
      · change s 2 - s 3 + s 0 - s 1 = ((1 : ℤ) : ℂ) • (s 0 - s 1 + s 2 - s 3); simp; abel
      · change s 3 - s 0 + s 1 - s 2 = ((-1 : ℤ) : ℂ) • (s 0 - s 1 + s 2 - s 3); simp; abel
    | sr j =>
      simp only [hact_sr, d8EpsNeg2, MonoidHom.coe_mk, OneHom.coe_mk]
      fin_cases j
      · change s 1 - s 0 + s 3 - s 2 = ((-1 : ℤ) : ℂ) • (s 0 - s 1 + s 2 - s 3); simp; abel
      · change s 0 - s 3 + s 2 - s 1 = ((1 : ℤ) : ℂ) • (s 0 - s 1 + s 2 - s 3); simp; abel
      · change s 3 - s 2 + s 1 - s 0 = ((-1 : ℤ) : ℂ) • (s 0 - s 1 + s 2 - s 3); simp; abel
      · change s 2 - s 1 + s 0 - s 3 = ((1 : ℤ) : ℂ) • (s 0 - s 1 + s 2 - s 3); simp; abel
  have hw₃ : ∀ j : d8SubA,
      Representation.ofMulAction ℂ D8 (D8 ⧸ d8SubH_totImag) j.1 w₃ =
        ((d8ChiSqrt2 j : ℤ) : ℂ) • w₃ := by
    rintro ⟨g, hg⟩
    have hg' := (mem_d8SubA_iff g).mp hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg'
    simp only [w₃, map_add, map_sub]
    rcases hg' with rfl | rfl | rfl | rfl
    · simp only [hact_r, d8ChiSqrt2, MonoidHom.coe_mk, OneHom.coe_mk]
      change s 0 + s 1 - s 2 - s 3 = ((1 : ℤ) : ℂ) • (s 0 + s 1 - s 2 - s 3); simp
    · simp only [hact_r, d8ChiSqrt2, MonoidHom.coe_mk, OneHom.coe_mk]
      change s 2 + s 3 - s 0 - s 1 = ((-1 : ℤ) : ℂ) • (s 0 + s 1 - s 2 - s 3); simp; abel
    · simp only [hact_sr, d8ChiSqrt2, MonoidHom.coe_mk, OneHom.coe_mk]
      change s 1 + s 0 - s 3 - s 2 = ((1 : ℤ) : ℂ) • (s 0 + s 1 - s 2 - s 3); simp; abel
    · simp only [hact_sr, d8ChiSqrt2, MonoidHom.coe_mk, OneHom.coe_mk]
      change s 3 + s 2 - s 1 - s 0 = ((-1 : ℤ) : ℂ) • (s 0 + s 1 - s 2 - s 3); simp; abel
  have hg1_s : ∀ k : ZMod 4,
      d8PermToInd d8SubH_totImag (⊤ : Subgroup D8) (1 : (⊤ : Subgroup D8) →* ℤˣ) (1 / 8 : ℂ) (s k) =
        (1 / 4 : ℂ) • Representation.IndV.mk (⊤ : Subgroup D8).subtype
          (signRep (1 : (⊤ : Subgroup D8) →* ℤˣ)) 1 1 := fun k => by
    rw [d8PermToInd_single, sum_H_totImag]
    have h1 := d8_indV_mk_mul_left (1 : (⊤ : Subgroup D8) →* ℤˣ)
      ⟨(DihedralGroup.r k * DihedralGroup.r 0)⁻¹, Subgroup.mem_top _⟩ 1 1
    have h2 := d8_indV_mk_mul_left (1 : (⊤ : Subgroup D8) →* ℤˣ)
      ⟨(DihedralGroup.r k * DihedralGroup.sr 1)⁻¹, Subgroup.mem_top _⟩ 1 1
    simp only [mul_one, MonoidHom.one_apply, Units.val_one, Int.cast_one, one_smul] at h1 h2
    rw [h1, h2, ← two_smul ℂ, smul_smul]; norm_num
  have hg2_s : ∀ k : ZMod 4,
      d8PermToInd d8SubH_totImag (⊤ : Subgroup D8) d8EpsNeg2 (1 / 8 : ℂ) (s k) =
        (if k.val % 2 = 0 then (1 / 4 : ℂ) else (-1 / 4 : ℂ)) •
          Representation.IndV.mk (⊤ : Subgroup D8).subtype (signRep d8EpsNeg2) 1 1 := fun k => by
    rw [d8PermToInd_single, sum_H_totImag]
    have hm1 := d8_indV_mk_mul_left d8EpsNeg2
      ⟨(DihedralGroup.r k * DihedralGroup.r 0)⁻¹, Subgroup.mem_top _⟩ 1 1
    have hm2 := d8_indV_mk_mul_left d8EpsNeg2
      ⟨(DihedralGroup.r k * DihedralGroup.sr 1)⁻¹, Subgroup.mem_top _⟩ 1 1
    simp only [mul_one] at hm1 hm2
    rw [hm1, hm2, ← add_smul, smul_smul]
    congr 1
    rcases zmod4_cases k with rfl | rfl | rfl | rfl
    · have a : d8EpsNeg2 ⟨(DihedralGroup.r 0 * DihedralGroup.r 0)⁻¹, Subgroup.mem_top _⟩ = 1 := by decide
      have b : d8EpsNeg2 ⟨(DihedralGroup.r 0 * DihedralGroup.sr 1)⁻¹, Subgroup.mem_top _⟩ = 1 := by decide
      have c : (0 : ZMod 4).val % 2 = 0 := by decide
      rw [a, b, c]; norm_num
    · have a : d8EpsNeg2 ⟨(DihedralGroup.r 1 * DihedralGroup.r 0)⁻¹, Subgroup.mem_top _⟩ = -1 := by decide
      have b : d8EpsNeg2 ⟨(DihedralGroup.r 1 * DihedralGroup.sr 1)⁻¹, Subgroup.mem_top _⟩ = -1 := by decide
      have c : (1 : ZMod 4).val % 2 ≠ 0 := by decide
      rw [a, b, ite_eq_right (fun h => absurd h c)]; norm_num
    · have a : d8EpsNeg2 ⟨(DihedralGroup.r 2 * DihedralGroup.r 0)⁻¹, Subgroup.mem_top _⟩ = 1 := by decide
      have b : d8EpsNeg2 ⟨(DihedralGroup.r 2 * DihedralGroup.sr 1)⁻¹, Subgroup.mem_top _⟩ = 1 := by decide
      have c : (2 : ZMod 4).val % 2 = 0 := by decide
      rw [a, b, c]; norm_num
    · have a : d8EpsNeg2 ⟨(DihedralGroup.r 3 * DihedralGroup.r 0)⁻¹, Subgroup.mem_top _⟩ = -1 := by decide
      have b : d8EpsNeg2 ⟨(DihedralGroup.r 3 * DihedralGroup.sr 1)⁻¹, Subgroup.mem_top _⟩ = -1 := by decide
      have c : (3 : ZMod 4).val % 2 ≠ 0 := by decide
      rw [a, b, ite_eq_right (fun h => absurd h c)]; norm_num
  have hchi_r2 : d8ChiSqrt2 ⟨DihedralGroup.r 2, (mem_d8SubA_iff _).mpr (by decide)⟩ = -1 := by decide
  have hchi_sr0 : d8ChiSqrt2 ⟨DihedralGroup.sr 0, (mem_d8SubA_iff _).mpr (by decide)⟩ = 1 := by decide
  have hchi_sr2 : d8ChiSqrt2 ⟨DihedralGroup.sr 2, (mem_d8SubA_iff _).mpr (by decide)⟩ = -1 := by decide
  let u0 := Representation.IndV.mk d8SubA.subtype (signRep d8ChiSqrt2) 1 1
  let u1 := Representation.IndV.mk d8SubA.subtype (signRep d8ChiSqrt2) (DihedralGroup.r 1) 1
  have hg3_s0 : d8PermToInd d8SubH_totImag d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 0) =
      (1 / 4 : ℂ) • (u0 + u1) := by
    rw [d8PermToInd_single, sum_H_totImag]
    have e1 : (DihedralGroup.r (0 : ZMod 4) * DihedralGroup.r 0)⁻¹ = 1 := by decide
    have e2 : (DihedralGroup.r (0 : ZMod 4) * DihedralGroup.sr 1)⁻¹ =
        DihedralGroup.sr 0 * DihedralGroup.r 1 := by decide
    rw [e1, e2]
    have hm := d8_indV_mk_mul_left d8ChiSqrt2
      ⟨DihedralGroup.sr 0, (mem_d8SubA_iff _).mpr (by decide)⟩ (DihedralGroup.r 1) 1
    rw [hm, hchi_sr0, Units.val_one, Int.cast_one, one_smul]
  have hg3_s1 : d8PermToInd d8SubH_totImag d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 1) =
      (1 / 4 : ℂ) • (u0 - u1) := by
    rw [d8PermToInd_single, sum_H_totImag]
    have e1 : (DihedralGroup.r (1 : ZMod 4) * DihedralGroup.r 0)⁻¹ =
        DihedralGroup.r 2 * DihedralGroup.r 1 := by decide
    have e2 : (DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 1)⁻¹ =
        DihedralGroup.sr 0 * 1 := by decide
    rw [e1, e2]
    have hm1 := d8_indV_mk_mul_left d8ChiSqrt2
      ⟨DihedralGroup.r 2, (mem_d8SubA_iff _).mpr (by decide)⟩ (DihedralGroup.r 1) 1
    have hm2 := d8_indV_mk_mul_left d8ChiSqrt2
      ⟨DihedralGroup.sr 0, (mem_d8SubA_iff _).mpr (by decide)⟩ 1 1
    rw [hm1, hm2, hchi_r2, hchi_sr0]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    change (1 / 4 : ℂ) • ((-1 : ℂ) • u1 + (1 : ℂ) • u0) = (1 / 4 : ℂ) • (u0 - u1)
    module
  have hg3_s2 : d8PermToInd d8SubH_totImag d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 2) =
      (1 / 4 : ℂ) • (-u0 - u1) := by
    rw [d8PermToInd_single, sum_H_totImag]
    have e1 : (DihedralGroup.r (2 : ZMod 4) * DihedralGroup.r 0)⁻¹ =
        DihedralGroup.r 2 * 1 := by decide
    have e2 : (DihedralGroup.r (2 : ZMod 4) * DihedralGroup.sr 1)⁻¹ =
        DihedralGroup.sr 2 * DihedralGroup.r 1 := by decide
    rw [e1, e2]
    have hm1 := d8_indV_mk_mul_left d8ChiSqrt2
      ⟨DihedralGroup.r 2, (mem_d8SubA_iff _).mpr (by decide)⟩ 1 1
    have hm2 := d8_indV_mk_mul_left d8ChiSqrt2
      ⟨DihedralGroup.sr 2, (mem_d8SubA_iff _).mpr (by decide)⟩ (DihedralGroup.r 1) 1
    rw [hm1, hm2, hchi_r2, hchi_sr2]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    change (1 / 4 : ℂ) • ((-1 : ℂ) • u0 + (-1 : ℂ) • u1) = (1 / 4 : ℂ) • (-u0 - u1)
    module
  have hg3_s3 : d8PermToInd d8SubH_totImag d8SubA d8ChiSqrt2 (1 / 4 : ℂ) (s 3) =
      (1 / 4 : ℂ) • (-u0 + u1) := by
    rw [d8PermToInd_single, sum_H_totImag]
    have e1 : (DihedralGroup.r (3 : ZMod 4) * DihedralGroup.r 0)⁻¹ = DihedralGroup.r 1 := by decide
    have e2 : (DihedralGroup.r (3 : ZMod 4) * DihedralGroup.sr 1)⁻¹ =
        DihedralGroup.sr 2 * 1 := by decide
    rw [e1, e2]
    have hm2 := d8_indV_mk_mul_left d8ChiSqrt2
      ⟨DihedralGroup.sr 2, (mem_d8SubA_iff _).mpr (by decide)⟩ 1 1
    rw [hm2, hchi_sr2]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    change (1 / 4 : ℂ) • (u1 + (-1 : ℂ) • u0) = (1 / 4 : ℂ) • (-u0 + u1)
    module
  have hv0 : (0 : ZMod 4).val % 2 = 0 := by decide
  have hv1' : (1 : ZMod 4).val % 2 ≠ 0 := by decide
  have hv2' : (2 : ZMod 4).val % 2 = 0 := by decide
  have hv3' : (3 : ZMod 4).val % 2 ≠ 0 := by decide
  refine ⟨hHnotNorm, hinf, ⟨d8ThreeSumEquiv d8SubH_totImag ⊤ ⊤ d8SubA 1 d8EpsNeg2 d8ChiSqrt2
    w₁ w₂ w₃ hw₁ hw₂ hw₃ (1 / 8 : ℂ) (1 / 8 : ℂ) (1 / 4 : ℂ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩⟩
  · -- hleft
    change d8EigenToPerm _ _ _ _ _ (d8PermToInd _ _ _ _ (s 0)) +
      d8EigenToPerm _ _ _ _ _ (d8PermToInd _ _ _ _ (s 0)) +
      d8EigenToPerm _ _ _ _ _ (d8PermToInd _ _ _ _ (s 0)) = s 0
    rw [hg1_s 0, hg2_s 0, hg3_s0, hv0]
    simp only [↓reduceIte, map_smul, map_add, d8EigenToPerm_mk, inv_one, map_one,
      Module.End.one_apply, one_smul, u0, u1, w₁, w₂, w₃]
    have hrinv : (DihedralGroup.r (1 : ZMod 4))⁻¹ = DihedralGroup.r 3 := by decide
    rw [hrinv, map_sub, map_sub, map_add, hact_r, hact_r, hact_r, hact_r]
    change (1 / 4 : ℂ) • (s 0 + s 1 + s 2 + s 3) +
      (1 / 4 : ℂ) • (s 0 - s 1 + s 2 - s 3) +
      (1 / 4 : ℂ) • ((s 0 + s 1 - s 2 - s 3) + (s 3 + s 0 - s 1 - s 2)) = s 0
    module
  · -- h11
    simp only [w₁, map_add, hg1_s]; module
  · -- h12
    simp only [w₂, map_add, map_sub, hg1_s]; module
  · -- h13
    simp only [w₃, map_add, map_sub, hg1_s]; module
  · -- h21
    simp only [w₁, map_add, hg2_s, hv0, hv2', ↓reduceIte,
      ite_eq_right (fun h => absurd h hv1'), ite_eq_right (fun h => absurd h hv3')]
    module
  · -- h22
    simp only [w₂, map_add, map_sub, hg2_s, hv0, hv2', ↓reduceIte,
      ite_eq_right (fun h => absurd h hv1'), ite_eq_right (fun h => absurd h hv3')]
    module
  · -- h23
    simp only [w₃, map_add, map_sub, hg2_s, hv0, hv2', ↓reduceIte,
      ite_eq_right (fun h => absurd h hv1'), ite_eq_right (fun h => absurd h hv3')]
    module
  · -- h31
    simp only [w₁, map_add, hg3_s0, hg3_s1, hg3_s2, hg3_s3]; module
  · -- h32
    simp only [w₂, map_add, map_sub, hg3_s0, hg3_s1, hg3_s2, hg3_s3]; module
  · -- h33
    simp only [w₃, map_add, map_sub, hg3_s0, hg3_s1, hg3_s2, hg3_s3]; module

end BSDRankTotallyReal
