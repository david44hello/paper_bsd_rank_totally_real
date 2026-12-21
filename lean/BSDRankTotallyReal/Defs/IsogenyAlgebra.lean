-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankTotallyReal.Defs.CyclicPermBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace BSDRankTotallyReal

open scoped TensorProduct

/-- Complexification `V_ℂ = ℂ ⊗_ℚ V` of a `ℚ`-representation `ρ : Representation ℚ G V`,
with `G` acting on the second tensor factor (`g • (z ⊗ₜ v) = z ⊗ₜ (ρ g v)`). -/
noncomputable def complexifyRep {G V : Type} [Group G] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ G V) : Representation ℂ G (ℂ ⊗[ℚ] V) where
  toFun g := LinearMap.baseChange ℂ (ρ g)
  map_one' := by
    rw [map_one]
    exact LinearMap.baseChange_one (R := ℚ) (A := ℂ) (M := V)
  map_mul' g₁ g₂ := by
    rw [map_mul]
    ext v
    simp [LinearMap.baseChange_tmul]

/-- Finite direct sum of `k`-representations indexed by `ι` (works over any field `k` and
any group `Γ`, finite or infinite). -/
def directSumKRep (k : Type) [Field k] {Γ ι : Type} [Group Γ] (V : ι → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k Γ (V i)) : Representation k Γ (∀ i, V i) where
  toFun g :=
    { toFun := fun v i => ρ i g (v i)
      map_add' := fun v w => by ext i; exact map_add (ρ i g) (v i) (w i)
      map_smul' := fun c v => by ext i; exact map_smul (ρ i g) c (v i) }
  map_one' := by ext v i; simp
  map_mul' g₁ g₂ := by ext v i; simp [map_mul]

/-- Finite direct sum of `ℚ`-representations indexed by `ι`. -/
abbrev directSumQRep {G ι : Type} [Group G] (V : ι → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    (ρ : ∀ i, Representation ℚ G (V i)) : Representation ℚ G (∀ i, V i) :=
  directSumKRep ℚ V ρ

/-- The `η`-eigenspace of a subgroup `J ≤ G` acting on a complex representation `ρ`
(`{ v ∈ V | ∀ j ∈ J, ρ j v = η(j) • v }`). -/
def signEigenspace {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (J : Subgroup G) (η : J →* ℤˣ) : Submodule ℂ V where
  carrier := { v : V | ∀ j : J, ρ j.1 v = ((η j : ℤ) : ℂ) • v }
  add_mem' {v w} hv hw j := by rw [map_add, hv j, hw j, smul_add]
  zero_mem' j := by simp
  smul_mem' c {v} hv j := by rw [map_smul, hv j, smul_comm]

/-- Independent `H`-module data for the Hom spaces `W_i = Hom_P(E_i, B) ⊗_ℤ ℚ` of Corollary 4.2,
allowing `E_i(P) ⊗ ℚ = 0` (rank zero) while preserving `dim_ℚ W_i = n_i`. -/
structure HomSpaceData (H ι : Type) [Group H] [Fintype ι] where
  /-- Multiplicity `n_i` of `E_i` in the `P`-isogeny `B ~_P ∏_i E_i^{n_i}`. -/
  mult : ι → ℕ
  /-- The rational `H`-representation `W_i = Hom_P(E_i, B) ⊗_ℤ ℚ` (independent of any point
  realization, so valid even when `rk E_i(P) = 0`). -/
  WV : ι → Type
  [instAddW : ∀ i, AddCommGroup (WV i)]
  [instModW : ∀ i, Module ℚ (WV i)]
  [instFinW : ∀ i, FiniteDimensional ℚ (WV i)]
  WRep : ∀ i, Representation ℚ H (WV i)
  /-- Composition with a `P`-isogeny `B ~_P ∏_i E_i^{n_i}` identifies `W_i` with the column
  space `ℚ^{n_i}` (using `End_P(E_i) = ℤ` and pairwise nonisogenous `E_i/F`). -/
  homColEquiv : ∀ i : ι, WV i ≃ₗ[ℚ] (Fin (mult i) → ℚ)

attribute [instance] HomSpaceData.instAddW HomSpaceData.instModW HomSpaceData.instFinW

/-- Coefficient-and-group-general realization of a `P`-isogeny `B ~_P ∏_i E_i^{n_i}` over any
field `k` and any group `Γ` (finite or infinite) acting on `EV i` and `BV` with Hom-space
representation `WRepK i` and column coordinates `homColEquivK i : WVK i ≃ₗ[k] (Fin (mult i) → k)`.
- Used over `k = ℚ, Γ = H` for rational Mordell-Weil spaces `E_i(P) ⊗ ℚ, B(P) ⊗ ℚ`;
- Used over `k = ℂ, Γ = Gal(K̄/K)` (with `W_{i,ℂ}` inflated along `galProj : Γ →* H`) for
  rational Tate modules `V_ℓ(E_i) ⊗_{ℚ_ℓ} ℂ, V_ℓ(B) ⊗_{ℚ_ℓ} ℂ`!
Neither `pIsogeny` is assumed `Γ`-equivariant, nor is `evalAct` required to be injective. -/
structure GeneralRealizationDecomp (k : Type) [Field k] {Γ ι : Type} [Group Γ]
    [Fintype ι] [DecidableEq ι]
    (mult : ι → ℕ)
    (WVK : ι → Type) [∀ i, AddCommGroup (WVK i)] [∀ i, Module k (WVK i)]
    (WRepK : ∀ i, Representation k Γ (WVK i))
    (homColEquivK : ∀ i : ι, WVK i ≃ₗ[k] (Fin (mult i) → k))
    (EV : ι → Type) [∀ i, AddCommGroup (EV i)] [∀ i, Module k (EV i)]
    (ERep : ∀ i, Representation k Γ (EV i))
    (BV : Type) [AddCommGroup BV] [Module k BV]
    (BRep : Representation k Γ BV) where
  /-- The `P`-isogeny on the realization `BV ≃_k ∏_i (Fin (n_i) → EV i)`
  (NOT assumed `Γ`-equivariant!). -/
  pIsogeny : BV ≃ₗ[k] (∀ i : ι, Fin (mult i) → EV i)
  /-- Functorial evaluation action `WVK i →ₗ[k] (EV i →ₗ[k] BV)` (may have a kernel, e.g. at rank 0). -/
  evalAct : ∀ i : ι, WVK i →ₗ[k] (EV i →ₗ[k] BV)
  /-- Functorial `Γ`-equivariance of evaluation: `(γ • f)(γ • x) = γ • (f x)`. -/
  evalAct_equivariant : ∀ (i : ι) (γ : Γ) (w : WVK i) (x : EV i),
    evalAct i (WRepK i γ w) (ERep i γ x) = BRep γ (evalAct i w x)
  /-- Compatibility with column coordinates under the `P`-isogeny. -/
  evalAct_col_compat : ∀ (i : ι) (w : WVK i) (x : EV i) (j : ι) (m : Fin (mult j)),
    pIsogeny (evalAct i w x) j m =
      if hji : j = i then (homColEquivK i w (hji ▸ m)) • (hji ▸ x) else 0

/-- Mordell-Weil specialization of `GeneralRealizationDecomp` over `k = ℚ` and `Γ = H`. -/
abbrev RealizationPDecomposition {H ι : Type} [Group H] [Fintype ι] [DecidableEq ι]
    (hom : HomSpaceData H ι)
    (EV : ι → Type) [∀ i, AddCommGroup (EV i)] [∀ i, Module ℚ (EV i)]
    (ERep : ∀ i, Representation ℚ H (EV i))
    (BV : Type) [AddCommGroup BV] [Module ℚ BV]
    (BRep : Representation ℚ H BV) :=
  GeneralRealizationDecomp ℚ hom.mult hom.WV hom.WRep hom.homColEquiv EV ERep BV BRep

/-- Complexified column-coordinate equivalence `(ℂ ⊗_ℚ W_i) ≃ₗ[ℂ] (Fin (mult i) → ℂ)`
induced by `hom.homColEquiv i : W_i ≃ₗ[ℚ] (Fin (mult i) → ℚ)`. -/
noncomputable def HomSpaceData.homColEquivC {H ι : Type} [Group H] [Fintype ι]
    (hom : HomSpaceData H ι) (i : ι) :
    (ℂ ⊗[ℚ] hom.WV i) ≃ₗ[ℂ] (Fin (hom.mult i) → ℂ) :=
  let toFunQ : (ℂ ⊗[ℚ] hom.WV i) →ₗ[ℚ] (Fin (hom.mult i) → ℂ) :=
    TensorProduct.lift
      { toFun := fun z =>
          { toFun := fun w k => z * ((hom.homColEquiv i w k : ℚ) : ℂ)
            map_add' := fun w₁ w₂ => by ext k; simp [mul_add]
            map_smul' := fun q w => by ext k; simp [Rat.smul_def]; ring }
        map_add' := fun z₁ z₂ => by apply LinearMap.ext; intro w; ext k; simp [add_mul]
        map_smul' := fun q z => by
          apply LinearMap.ext; intro w; ext k
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
            Rat.smul_def, RingHom.id_apply]
          ring }
  let toFun : (ℂ ⊗[ℚ] hom.WV i) →ₗ[ℂ] (Fin (hom.mult i) → ℂ) :=
    { toFun := toFunQ
      map_add' := toFunQ.map_add
      map_smul' := fun c t => by
        induction t using TensorProduct.inductionOn with
        | add t₁ t₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
        | tmul z w =>
          ext k
          change toFunQ ((c * z) ⊗ₜ[ℚ] w) k = c * toFunQ (z ⊗ₜ[ℚ] w) k
          simp only [toFunQ, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
          ring }
  let invFun : (Fin (hom.mult i) → ℂ) →ₗ[ℂ] (ℂ ⊗[ℚ] hom.WV i) :=
    { toFun := fun f => ∑ k : Fin (hom.mult i), f k ⊗ₜ[ℚ] ((hom.homColEquiv i).symm (Pi.single k (1 : ℚ)))
      map_add' := fun f₁ f₂ => by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        exact (TensorProduct.smul_tmul' c (f k) _).symm }
  LinearEquiv.ofLinearMap toFun invFun
    (by
      apply LinearMap.ext; intro f; ext m
      change toFun (∑ k : Fin (hom.mult i), f k ⊗ₜ[ℚ] ((hom.homColEquiv i).symm (Pi.single k (1 : ℚ)))) m = f m
      rw [map_sum, Finset.sum_apply]
      change ∑ k : Fin (hom.mult i), f k * (((hom.homColEquiv i ((hom.homColEquiv i).symm (Pi.single k 1)) m) : ℚ) : ℂ) = f m
      simp only [LinearEquiv.apply_symm_apply]
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [Pi.single_eq_of_ne (Ne.symm hkm)]
      · intro hm; exact absurd (Finset.mem_univ m) hm)
    (by
      apply LinearMap.ext; intro t
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, LinearMap.id_apply]
      | tmul z w =>
        change ∑ k : Fin (hom.mult i), (z * ((hom.homColEquiv i w k : ℚ) : ℂ)) ⊗ₜ[ℚ]
            ((hom.homColEquiv i).symm (Pi.single k (1 : ℚ))) = z ⊗ₜ[ℚ] w
        have hstep : ∀ k : Fin (hom.mult i),
            (z * ((hom.homColEquiv i w k : ℚ) : ℂ)) ⊗ₜ[ℚ]
              ((hom.homColEquiv i).symm (Pi.single k (1 : ℚ))) =
            z ⊗ₜ[ℚ] ((hom.homColEquiv i w k) • ((hom.homColEquiv i).symm (Pi.single k (1 : ℚ)))) := by
          intro k
          have hz : z * ((hom.homColEquiv i w k : ℚ) : ℂ) = (hom.homColEquiv i w k) • z := by
            rw [Rat.smul_def, mul_comm]
          rw [hz, TensorProduct.smul_tmul]
        simp_rw [hstep, ← TensorProduct.tmul_sum]
        congr 1
        apply (hom.homColEquiv i).injective
        ext m
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          LinearEquiv.apply_symm_apply]
        rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hkm; simp [Pi.single_eq_of_ne (Ne.symm hkm)]
        · intro hm; exact absurd (Finset.mem_univ m) hm)

/-- Tate-module specialization of `GeneralRealizationDecomp` over `k = ℂ` (after `ℚ̄_ℓ ≃ ℂ`)
with arbitrary Galois group `Γ` mapping to `H` via `galProj : Γ →* H`, inflating the SAME
`hom.WRep i` along `galProj`! -/
abbrev TateRealizationDecomp {H Γ ι : Type} [Group H] [Group Γ] [Fintype ι] [DecidableEq ι]
    (hom : HomSpaceData H ι) (galProj : Γ →* H)
    (TEV : ι → Type) [∀ i, AddCommGroup (TEV i)] [∀ i, Module ℂ (TEV i)]
    (TERep : ∀ i, Representation ℂ Γ (TEV i))
    (TBV : Type) [AddCommGroup TBV] [Module ℂ TBV]
    (TBRep : Representation ℂ Γ TBV) :=
  GeneralRealizationDecomp ℂ hom.mult
    (fun i => ℂ ⊗[ℚ] hom.WV i)
    (fun i => (complexifyRep (hom.WRep i)).comp galProj)
    hom.homColEquivC
    TEV TERep TBV TBRep

end BSDRankTotallyReal
