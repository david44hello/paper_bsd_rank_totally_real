-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankTotallyReal.Defs.GroupReductions
public import BSDRankTotallyReal.Defs.QuarticD8
public import BSDRankTotallyReal.Defs.IsogenyAlgebra
public import Mathlib.FieldTheory.Minpoly.Basic

@[expose] public section

namespace BSDRankTotallyReal

open scoped BigOperators TensorProduct

/-! ### External Inputs for Proposition 2.2 (Base BSD Rank Equality) -/

/-- Auxiliary Galois potential-modularity realization for a non-CM elliptic curve `E/F` over a
totally real field `F`:
- Goel potential modularity [Theorem A, p. 2, §2.3, p. 10] supplies a finite totally real Galois
  extension `H/F` (group `G`) such that `E` is modular over every cyclic fixed field `H^C`;
- GoelGRH [Theorem 3.1 and §3.2] supplies meromorphic continuation & holomorphy at `s = 1`
  downstairs and twisted additivity/isomorphism invariance on `Rep ℂ G`;
- Equations `(1)` and `(2)` identify `rk` and `ordL` over `F` and `H^C` with invariants and
  permutation representations `ℂ[G/C]`.
Neither cyclic descent transfer equation (`n · rk E = ∑ a_C rk(E/H^C)` nor
`n · ordL E = ∑ a_C ordL(E/H^C)`) is assumed: BOTH are PROVED in Lean from Lemma 2.1 +
character rigidity + `ordLRep_iso`/`ordLRep_prod`! -/
structure PotentialModularityRealization (Field : Type) (Curve : Field → Type)
    (IsTotallyReal : Field → Prop) (IsModular : ∀ {F}, Curve F → Prop)
    (ordL : ∀ {F}, Curve F → ℤ) (rk : ∀ {F}, Curve F → ℕ)
    {F : Field} (E : Curve F) where
  G : Type
  [instGroupG : Group G]
  [instFintypeG : Fintype G]
  fixedField : CycConjClass G → Field
  baseChange : ∀ c : CycConjClass G, Curve (fixedField c)
  fixedField_totallyReal : ∀ c, IsTotallyReal (fixedField c)
  baseChange_modular : ∀ c, IsModular (baseChange c)
  /-- Rational Mordell-Weil representation `E(H) ⊗_ℤ ℚ` of `G = Gal(H/F)`. -/
  MWQ : Type
  [instAddMW : AddCommGroup MWQ]
  [instModMW : Module ℚ MWQ]
  [instFinMW : FiniteDimensional ℚ MWQ]
  mwRepQ : Representation ℚ G MWQ
  /-- Galois invariants on `E(H) ⊗ ℂ`: base rank `rk E(F) = dim (E(H) ⊗ ℂ)^G` and
  cyclic fixed-field rank `rk E(H^C) = dim (E(H) ⊗ ℂ)^C`. -/
  rk_base_eq : rk E = Module.finrank ℂ (signEigenspace (complexifyRep mwRepQ) ⊤ 1)
  rk_cyc_eq : ∀ c : CycConjClass G,
    rk (baseChange c) =
      Module.finrank ℂ (signEigenspace (complexifyRep mwRepQ) (cycClassRep c).1 1)
  /-- Analytic order `ord_{s=1} L(E/F, ρ, s) ∈ ℤ` on finite-dimensional complex representations
  of `G` (GoelGRH Theorem 3.1 & §3.2 continuation/holomorphy downstairs). -/
  ordLRep : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
    Representation ℂ G W → ℤ
  ordLRep_iso : ∀ {W₁ W₂ : Type} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    {ρ₁ : Representation ℂ G W₁} {ρ₂ : Representation ℂ G W₂},
    ρ₁.Equiv ρ₂ → ordLRep ρ₁ = ordLRep ρ₂
  ordLRep_prod : ∀ {W₁ W₂ : Type} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    (ρ₁ : Representation ℂ G W₁) (ρ₂ : Representation ℂ G W₂),
    ordLRep (prodRep ρ₁ ρ₂) = ordLRep ρ₁ + ordLRep ρ₂
  /-- Base `L`-order is the trivial-representation order (GoelGRH §3.2 continuation downstairs). -/
  ordL_base_eq : ordL E = ordLRep (Representation.trivial ℂ G ℂ)
  /-- Equation `(2)` (`eq:permL`) at cyclic subgroups `C`:
  `ord_{s=1} L(E/H^C, s) = ord_{s=1} L(E/F, ℂ[G/C], s)`. -/
  ordL_cyc_eq : ∀ c : CycConjClass G,
    ordL (baseChange c) = ordLRep (Representation.ofMulAction ℂ G (G ⧸ (cycClassRep c).1))

attribute [instance] PotentialModularityRealization.instGroupG
  PotentialModularityRealization.instFintypeG PotentialModularityRealization.instAddMW
  PotentialModularityRealization.instModMW PotentialModularityRealization.instFinMW

/-- Named external theorem inputs for Proposition 2.2 (`prop:base`):
- `chandler_cm` / `chandler_modular`: Chandler [Theorem A, p. 1, §§5.3, 10.6];
- `oai030_modular`: OpenAI [Theorem 1.1 and §9];
- `goel_pm_realization`: Goel potential modularity [Theorem A, p. 2, §2.3] + GoelGRH
  [Theorem 3.1, §3.2] continuation downstairs + equations `(1)`--`(2)`.
`ordL` takes values in `ℤ` (signed meromorphic order at `s = 1`). -/
structure BaseRankInputs where
  Field : Type
  IsTotallyReal : Field → Prop
  IsImagQuadratic : Field → Prop
  Curve : Field → Type
  HasGeometricCM : ∀ {F}, Curve F → Prop
  IsModular : ∀ {F}, Curve F → Prop
  /-- Order of vanishing `ord_{s=1} L(E/F, s) ∈ ℤ` (may be signed a priori). -/
  ordL : ∀ {F}, Curve F → ℤ
  /-- Mordell-Weil rank `rk E(F) ∈ ℕ`. -/
  rk : ∀ {F}, Curve F → ℕ
  /-- Chandler [Theorem A, §5.3]: CM elliptic curves over totally real or imaginary quadratic
  fields satisfy `ord_{s=1} L(E/F, s) = rk E(F)`. -/
  chandler_cm : ∀ {F} (E : Curve F),
    (IsTotallyReal F ∨ IsImagQuadratic F) → HasGeometricCM E → ordL E = (rk E : ℤ)
  /-- Chandler [Theorem A, §10.6]: Modular elliptic curves over totally real or imaginary
  quadratic fields satisfy `ord_{s=1} L(E/F, s) = rk E(F)`. -/
  chandler_modular : ∀ {F} (E : Curve F),
    (IsTotallyReal F ∨ IsImagQuadratic F) → IsModular E → ordL E = (rk E : ℤ)
  /-- OpenAI [Theorem 1.1 and §9]: Every non-CM elliptic curve over an imaginary quadratic
  field is modular (matching Chandler's unitary cuspidal criterion everywhere). -/
  oai030_modular : ∀ {F} (E : Curve F),
    IsImagQuadratic F → ¬ HasGeometricCM E → IsModular E
  /-- Goel potential modularity [Theorem A, §2.3] + GoelGRH [Theorem 3.1, §3.2]:
  every non-CM elliptic curve over a totally real field admits a `PotentialModularityRealization`. -/
  goel_pm_realization : ∀ {F} (E : Curve F),
    IsTotallyReal F → ¬ HasGeometricCM E →
    Nonempty (PotentialModularityRealization Field Curve IsTotallyReal IsModular ordL rk E)

/-! ### Section 3 Setup and Theorem 1.1 System -/

/-- The two cases of Section 3 / Theorem 1.1 for a finite Galois extension `P/F` with group `G`:
- Case (1): `F` totally real and `P` abelian over a totally real intermediate field `L = P^{B₀}`
  (`B₀ ≤ G` abelian, NOT assumed normal over `F`), together with the conjugate-stable set
  `complexConj ⊆ B₀` of complex conjugations on `P` (involutions fixing `L` and closed under
  `G`-conjugation because `P/F` is Galois). Our proved lemma deduces `complexConj ⊆ B₀.normalCore[2]`,
  placing every `c ∈ complexConj` inside `A = elemSubgroup`!
- Case (2): `F` imaginary quadratic and `P/F` multiquadratic (`A = ⊤ = G` elementary abelian). -/
inductive Section3Case (G : Type) [Group G] where
  | totallyRealAbelian (B₀ : Subgroup G)
      (hB₀_comm : ∀ x ∈ B₀, ∀ y ∈ B₀, x * y = y * x)
      (complexConj : Set G)
      (hConj_sq : ∀ c ∈ complexConj, c * c = 1)
      (hConj_mem : ∀ c ∈ complexConj, c ∈ B₀)
      (hConj_stable : ∀ g : G, ∀ c ∈ complexConj, g * c * g⁻¹ ∈ complexConj)
  | imagQuadMultiquadratic
      (hG_elem : IsElemAbelianTwo (⊤ : Subgroup G))

/-- The normal core `B = B₀.normalCore ≤ B₀` is abelian whenever `B₀` is abelian. -/
theorem normalCore_comm_of_comm {G : Type} [Group G] (B₀ : Subgroup G)
    (hB₀ : ∀ x ∈ B₀, ∀ y ∈ B₀, x * y = y * x) :
    ∀ x ∈ B₀.normalCore, ∀ y ∈ B₀.normalCore, x * y = y * x :=
  fun x hx y hy => hB₀ x (Subgroup.normalCore_le B₀ hx) y (Subgroup.normalCore_le B₀ hy)

/-- The canonical elementary abelian normal `2`-subgroup `A ⊴ G` constructed from `Section3Case`:
`A = (B₀.normalCore)[2]` in Case (1), and `A = ⊤ = G` in Case (2). -/
def Section3Case.elemSubgroup {G : Type} [Group G] : Section3Case G → Subgroup G
  | .totallyRealAbelian B₀ hB₀_comm _ _ _ _ =>
      twoTorsionSubgroup B₀.normalCore (normalCore_comm_of_comm B₀ hB₀_comm)
  | .imagQuadMultiquadratic _ => ⊤

/-- `Section3Case.elemSubgroup` is automatically normal in `G` (using normality of `B₀.normalCore`
and characteristicness of `B[2]` in Case (1), and normality of `⊤` in Case (2)). -/
instance Section3Case.elemSubgroup_normal {G : Type} [Group G] (c : Section3Case G) :
    c.elemSubgroup.Normal := by
  cases c with
  | totallyRealAbelian B₀ hB₀_comm _ _ _ _ =>
    change (twoTorsionSubgroup B₀.normalCore (normalCore_comm_of_comm B₀ hB₀_comm)).Normal
    refine ⟨fun n hn g => ?_⟩
    refine ⟨Subgroup.Normal.conj_mem inferInstance n hn.1 g, ?_⟩
    calc (g * n * g⁻¹) * (g * n * g⁻¹)
        = g * (n * n) * g⁻¹ := by group
      _ = g * 1 * g⁻¹ := by rw [hn.2]
      _ = 1 := by group
  | imagQuadMultiquadratic _ =>
    change (⊤ : Subgroup G).Normal
    infer_instance

/-- `Section3Case.elemSubgroup` is automatically elementary abelian of exponent dividing `2`. -/
theorem Section3Case.elemSubgroup_elemAbelianTwo {G : Type} [Group G] (c : Section3Case G) :
    IsElemAbelianTwo c.elemSubgroup := by
  cases c with
  | totallyRealAbelian B₀ hB₀_comm _ _ _ _ =>
    intro a ha; exact ha.2
  | imagQuadMultiquadratic hG_elem =>
    exact hG_elem

/-- In Case (1), every complex conjugation `c ∈ complexConj` lies in `B₀.normalCore` (by
`G`-conjugation stability) and has `c^2 = 1`, hence lies in `A = (B₀.normalCore)[2]`! -/
theorem Section3Case.complexConj_subset_elemSubgroup {G : Type} [Group G]
    {B₀ : Subgroup G} {hB₀_comm : ∀ x ∈ B₀, ∀ y ∈ B₀, x * y = y * x}
    {complexConj : Set G}
    {hConj_sq : ∀ c ∈ complexConj, c * c = 1}
    {hConj_mem : ∀ c ∈ complexConj, c ∈ B₀}
    {hConj_stable : ∀ g : G, ∀ c ∈ complexConj, g * c * g⁻¹ ∈ complexConj}
    {c : G} (hc : c ∈ complexConj) :
    c ∈ (Section3Case.totallyRealAbelian B₀ hB₀_comm complexConj
      hConj_sq hConj_mem hConj_stable).elemSubgroup := by
  refine ⟨?_, hConj_sq c hc⟩
  intro g
  exact hConj_mem _ (hConj_stable g c hc)

/-- Case-matched reality / base-field criterion for fixed fields `P^J` (`J ≤ G`):
- Case (1): if `J` contains every complex conjugation (`complexConj ⊆ J`), then `P^J` is totally real
  (containment `complexConj ⊆ A ≤ J` is PROVED in Lean via `complexConj_subset_elemSubgroup`!).
- Case (2): at `J = ⊤`, the fixed field `P^⊤ = F` is imaginary quadratic (and `A = ⊤ ≤ J`
  forces `J = ⊤`, PROVED in Lean!). -/
def Section3Case.FixedFieldCriterion {G : Type} [Group G] (I : BaseRankInputs)
    (c : Section3Case G) (subField : ∀ J : Subgroup G, c.elemSubgroup ≤ J → I.Field) : Prop :=
  match c with
  | .totallyRealAbelian _ _ complexConj _ _ _ =>
      ∀ (J : Subgroup G) (hJ : _ ≤ J), (∀ σ ∈ complexConj, σ ∈ J) →
        I.IsTotallyReal (subField J hJ)
  | .imagQuadMultiquadratic _ =>
      ∀ (J : Subgroup G) (hJ : ⊤ ≤ J), J = ⊤ → I.IsImagQuadratic (subField J hJ)

/-- Full system for Theorem 1.1 (`thm:main`) and Equation `(5)` (`eq:orbitformula`) on a
finite Galois extension `P/F` with group `G` and elliptic curve `E/F`.
All paper deductions (Proposition 2.2, `B = B₀.normalCore`, `A = B[2]` normality, Lemma 3.1,
Lemma 2.1, character rigidity, rational self-duality, dual separation `ρ ⊕ ρ^∨`, Frobenius
reciprocity) are PROVED in Lean rather than assumed here. -/
structure GaloisBSDSystem (G : Type) [Group G] [Fintype G] where
  /-- Base rank inputs (Proposition 2.2 is deduced from this, not assumed). -/
  baseInputs : BaseRankInputs
  /-- Case (1) or Case (2) structure on `G = Gal(P/F)`. -/
  s3Case : Section3Case G
  /-- Rational Mordell-Weil representation `E(P) ⊗_ℤ ℚ` of `G`. -/
  MWQ : Type
  [instAddMW : AddCommGroup MWQ]
  [instModMW : Module ℚ MWQ]
  [instFinMW : FiniteDimensional ℚ MWQ]
  mwRepQ : Representation ℚ G MWQ
  /-- Twisted analytic order `a(ρ) = ord_{s=1} L(E/F, ρ, s) ∈ ℤ` on finite-dimensional
  complex representations of `G` (GoelGRH Theorem 3.1). -/
  ordLRep : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
    Representation ℂ G W → ℤ
  ordLRep_iso : ∀ {W₁ W₂ : Type} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    {ρ₁ : Representation ℂ G W₁} {ρ₂ : Representation ℂ G W₂},
    ρ₁.Equiv ρ₂ → ordLRep ρ₁ = ordLRep ρ₂
  ordLRep_prod : ∀ {W₁ W₂ : Type} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    (ρ₁ : Representation ℂ G W₁) (ρ₂ : Representation ℂ G W₂),
    ordLRep (prodRep ρ₁ ρ₂) = ordLRep ρ₁ + ordLRep ρ₂
  /-- Functional equation self-duality `a(ρ^∨) = a(ρ)` (GoelGRH Theorem 3.1: self-dual unitary
  elliptic parameter + central units at `s = 1`). -/
  ordLRep_dual : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G W),
    ordLRep ρ.dual = ordLRep ρ
  /-- For every subgroup `J ≥ A` (`P^J ⊆ R = P^A`), the fixed field `P^J` satisfies the
  case-specific reality / base-field criterion (from which `IsTotallyReal ∨ IsImagQuadratic`
  is DEDUCED in Lean via `complexConj_subset_elemSubgroup` in Case (1) and `J = ⊤` in Case (2)!). -/
  subFieldAboveA : ∀ (J : Subgroup G), s3Case.elemSubgroup ≤ J → baseInputs.Field
  subFieldAboveA_criterion : s3Case.FixedFieldCriterion baseInputs subFieldAboveA
  /-- Quadratic twist `E^η / P^J` for `J ≥ A` and sign character `η : J →* ℤˣ`. -/
  twistCurve : ∀ (J : Subgroup G) (hJ : s3Case.elemSubgroup ≤ J),
    (J →* ℤˣ) → baseInputs.Curve (subFieldAboveA J hJ)
  /-- Equation `(3)` (`eq:signanalytic`, GoelGRH §§3.2--3.3):
  `ord_{s=1} L(E/F, Ind_J^G η, s) = ord_{s=1} L(E^η / P^J, s)`. -/
  ordL_ind_sign : ∀ (J : Subgroup G) (hJ : s3Case.elemSubgroup ≤ J) (η : J →* ℤˣ),
    ordLRep (Representation.ind J.subtype (signRep η)) =
      baseInputs.ordL (twistCurve J hJ η)
  /-- Twisting isomorphism on `η`-eigenspaces (input to Equation `(4)` `eq:signalgebraic`;
  Frobenius reciprocity itself is PROVED in Lean!):
  `rk E^η(P^J) = dim_ℂ (η-eigenspace of J on E(P) ⊗ ℂ)`. -/
  rk_twist_eq_eigenspace : ∀ (J : Subgroup G) (hJ : s3Case.elemSubgroup ≤ J) (η : J →* ℤˣ),
    baseInputs.rk (twistCurve J hJ η) =
      Module.finrank ℂ (signEigenspace (complexifyRep mwRepQ) J η)
  /-- Untwisted `ord_{s=1} L(E/P^H, s)` for any intermediate field `K = P^H` (`H ≤ G`). -/
  ordLSubfield : Subgroup G → ℤ
  /-- Equation `(2)` (`eq:permL`): `ord_{s=1} L(E/P^H, s) = ord_{s=1} L(E/F, ℂ[G/H], s)`. -/
  ordLSubfield_eq_perm : ∀ (H : Subgroup G),
    ordLSubfield H = ordLRep (Representation.ofMulAction ℂ G (G ⧸ H))
  /-- Untwisted Mordell-Weil rank `rk E(P^H)` for any intermediate field `K = P^H` (`H ≤ G`). -/
  rkSubfield : Subgroup G → ℕ
  /-- Galois invariants on Mordell-Weil spaces: `rk E(P^H) = dim_ℂ (E(P) ⊗ ℂ)^H`. -/
  rkSubfield_eq_invariants : ∀ (H : Subgroup G),
    rkSubfield H = Module.finrank ℂ (signEigenspace (complexifyRep mwRepQ) H 1)
  /-- Twisted `ord_{s=1} L(E/P^H, τ, s)` for any `H ≤ G` and finite-dimensional complex
  representation `τ` of `H`. -/
  ordLOver : ∀ (H : Subgroup G) {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
    Representation ℂ H W → ℤ
  /-- Induction invariance of Artin `L`-functions (GoelGRH §§3.2--3.3):
  `ord_{s=1} L(E/P^H, τ, s) = ord_{s=1} L(E/F, Ind_H^G τ, s)`. -/
  ordLOver_eq_ind : ∀ (H : Subgroup G) {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (τ : Representation ℂ H W),
    ordLOver H τ = ordLRep (Representation.ind H.subtype τ)

attribute [instance] GaloisBSDSystem.instAddMW GaloisBSDSystem.instModMW GaloisBSDSystem.instFinMW

/-- Complexified Mordell-Weil representation `V = E(P) ⊗_ℤ ℂ` of a `GaloisBSDSystem`. -/
noncomputable def GaloisBSDSystem.mwRepC {G : Type} [Group G] [Fintype G]
    (S : GaloisBSDSystem G) : Representation ℂ G (ℂ ⊗[ℚ] S.MWQ) :=
  complexifyRep S.mwRepQ

/-- Algebraic multiplicity `m(ρ) = dim_ℂ Hom_G(ρ, E(P) ⊗_ℤ ℂ)`. -/
noncomputable def GaloisBSDSystem.multRep {G : Type} [Group G] [Fintype G]
    (S : GaloisBSDSystem G) {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G W) : ℕ :=
  Module.finrank ℂ (Representation.IntertwiningMap ρ S.mwRepC)

/-- Algebraic multiplicity over `K = P^H`: `dim_ℂ Hom_H(τ, E(P) ⊗_ℤ ℂ)`. -/
noncomputable def GaloisBSDSystem.multOver {G : Type} [Group G] [Fintype G]
    (S : GaloisBSDSystem G) (H : Subgroup G) {W : Type} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ H W) : ℕ :=
  Module.finrank ℂ (Representation.IntertwiningMap τ (S.mwRepC.comp H.subtype))

/-! ### Nonnormal Overfield Reduction (Theorem 1.1 Final Sentence, Case (1)) -/

/-- Data for the final sentence of Theorem 1.1: in Case (1), `M/L` is finite abelian over a
finite totally real `L/F`, `P/F` is the normal closure of `M/F` (group `G`), `L̃/F` is the
normal closure of `L/F` (`B = Gal(P/L̃) ⊴ G`), and restriction to the conjugate abelian
extensions `σ(M)/L̃` gives jointly faithful homomorphisms into abelian groups (proving `B`
is abelian in Lean!), tied directly to the original curve's `ordL` and `rk` over `K = P^H`
for any `H ≤ G` (with no normality assumption on `K/F` or `M/F`). -/
structure NonnormalOverfieldSystem (G : Type) [Group G] [Fintype G] where
  B : Subgroup G
  [instBNormal : B.Normal]
  ConjIdx : Type
  ConjGrp : ConjIdx → Type
  [instConjGrp : ∀ i, CommGroup (ConjGrp i)]
  /-- Conjugate restriction homomorphisms `resHom σ : B →* Gal(σ(M) · L̃ / L̃)`, obtained by
  base change of the conjugate abelian extensions `σ(M)/σ(L)` along `L̃/σ(L)`. -/
  resHom : ∀ i : ConjIdx, B →* ConjGrp i
  /-- Joint faithfulness of the conjugate restriction maps (since `P` is the compositum over
  `L̃` of the conjugate abelian extensions `σ(M) · L̃ / L̃`). -/
  resHom_joint_faithful : ∀ b : B, (∀ i : ConjIdx, resHom i b = 1) → b = 1
  /-- Conjugate-stable set of complex conjugations in `B = Gal(P/L̃)` (since `L̃` is totally real). -/
  complexConj : Set G
  hConj_sq : ∀ c ∈ complexConj, c * c = 1
  hConj_mem : ∀ c ∈ complexConj, c ∈ B
  hConj_stable : ∀ g : G, ∀ c ∈ complexConj, g * c * g⁻¹ ∈ complexConj
  /-- Arbitrary subgroup `H ≤ G` fixing the intermediate field `F ⊆ K = P^H ⊆ M ⊆ P`. -/
  H : Subgroup G
  /-- Order of vanishing `ord_{s=1} L(E/K, s)` and Mordell-Weil rank `rk E(K)` of the original
  curve `E` over `K`. -/
  ordLE_K : ℤ
  rkE_K : ℕ
  /-- Underlying `GaloisBSDSystem` on `P/F` (constructed once `B` is proved abelian), matching
  `ordLE_K` and `rkE_K` at `H`. -/
  toSystem : (hB : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x) →
    { S : GaloisBSDSystem G //
      S.s3Case = .totallyRealAbelian B hB complexConj hConj_sq hConj_mem hConj_stable ∧
      S.ordLSubfield H = ordLE_K ∧
      S.rkSubfield H = rkE_K }

attribute [instance] NonnormalOverfieldSystem.instBNormal NonnormalOverfieldSystem.instConjGrp

/-! ### Section 3.4 Nonnormal Quartic Examples (`G = D_8`) -/

/-- Specialization of `GaloisBSDSystem D8` to `P = ℚ(⁴√2, i)` (`G = D_8`, `A = ⟨r^2, c⟩`,
`R = ℚ(√2)`), tracking the two nonnormal quartic subfields `ℚ(⁴√2)` (`H = ⟨c⟩`) and
`ℚ(α)` (`H' = ⟨r⁻¹ c⟩`, `α = (1+i)/⁴√2`, `α^4 = -2`). -/
structure QuarticD8System where
  sys : GaloisBSDSystem D8
  hA_eq : sys.s3Case.elemSubgroup = d8SubA
  rkQ : ℕ
  rkQ_twist2 : ℕ
  rkQ_twistNeg2 : ℕ
  rkR_twistSqrt2 : ℕ
  rkQ_eq : rkQ = sys.baseInputs.rk (sys.twistCurve ⊤ (by simp) 1)
  rkQ_twist2_eq : rkQ_twist2 = sys.baseInputs.rk (sys.twistCurve ⊤ (by simp) d8Eps2)
  rkQ_twistNeg2_eq : rkQ_twistNeg2 = sys.baseInputs.rk (sys.twistCurve ⊤ (by simp) d8EpsNeg2)
  rkR_twistSqrt2_eq :
    rkR_twistSqrt2 = sys.baseInputs.rk (sys.twistCurve d8SubA (by rw [hA_eq]) d8ChiSqrt2)

/-! ### Corollary 4.1 (`cor:realj`) & CM Remark -/

/-- Quadratic-twist system for Corollary 4.1 (`cor:realj`): CM field `K` with maximal totally
real subfield `F`, a quadratic twist `E = (E_0)_K^{(δ)}` over `K` of a curve `E_0/F` (allowing
any `j`, including `0` and `1728`), any finite multiquadratic extension `M/K` (including `M = K`,
i.e., `HM = B`), and normal closure `P` of `M(√δ)/F` with group `G`, elementary abelian
`B = Gal(P/K) ⊴ G`, complex conjugation `c` (`c^2 = 1`, `G = B ⊔ ⟨c⟩`), and `HM = Gal(P/M) ≤ B`.
Our proved lemma `commuting_conjugations_elem_abelian_normal` places `P/F` into Case (1)! -/
structure CMFieldQuadraticTwistSystem (G : Type) [Group G] [Fintype G] where
  /-- Elementary abelian normal subgroup `B = Gal(P/K) ⊴ G` (compositum of conjugate
  multiquadratic extensions over `K`). -/
  B : Subgroup G
  [instBNormal : B.Normal]
  hB_elem : IsElemAbelianTwo B
  /-- One fixed complex conjugation `c ∈ G` with `c^2 = 1` and `G = B ⊔ ⟨c⟩`. -/
  c : G
  hc_sq : c * c = 1
  hG_gen : B ⊔ Subgroup.zpowers c = ⊤
  /-- Subgroup `H_M = Gal(P/M) ≤ B` fixing the finite multiquadratic extension `M/K`
  (with `H_M = B` for `M = K`). -/
  HM : Subgroup G
  hHM_le_B : HM ≤ B
  /-- Sign character `η : H_M →* ℤˣ` of `Gal(P/M)` acting on `√δ` (may be trivial `1`). -/
  twistSign : HM →* ℤˣ
  /-- Underlying `GaloisBSDSystem` for `E_0/F` on `P/F` once `A = commConjSubgroup B c` is
  proved normal and elementary abelian (Case (1) of Section 3, with `complexConj` being the
  set of involutions `{b * c | b ∈ B, (b * c)^2 = 1} ⊆ commConjSubgroup B c`). -/
  sysE0 : (hAComm : ∀ x ∈ commConjSubgroup B c, ∀ y ∈ commConjSubgroup B c, x * y = y * x) →
    (hConj_sq : ∀ σ ∈ { g : G | ∃ b ∈ B, g = b * c ∧ g * g = 1 }, σ * σ = 1) →
    (hConj_mem : ∀ σ ∈ { g : G | ∃ b ∈ B, g = b * c ∧ g * g = 1 }, σ ∈ commConjSubgroup B c) →
    (hConj_stable : ∀ g : G, ∀ σ ∈ { g : G | ∃ b ∈ B, g = b * c ∧ g * g = 1 },
      g * σ * g⁻¹ ∈ { g : G | ∃ b ∈ B, g = b * c ∧ g * g = 1 }) →
    { S : GaloisBSDSystem G //
      S.s3Case = Section3Case.totallyRealAbelian (commConjSubgroup B c) hAComm
        { g : G | ∃ b ∈ B, g = b * c ∧ g * g = 1 } hConj_sq hConj_mem hConj_stable }
  /-- Order of vanishing `ord_{s=1} L(E/M, s)` and rank `rk E(M)` of `E = (E_0)_K^{(δ)}`. -/
  ordLE_M : ℤ
  rkE_M : ℕ
  /-- Equations `(3)`--`(4)` identifying `E/M` with the `twistSign`-twist of `(E_0)_M`. -/
  ordLE_M_eq : ∀ (hAComm : ∀ x ∈ commConjSubgroup B c, ∀ y ∈ commConjSubgroup B c, x * y = y * x)
    (hConj_sq : ∀ σ ∈ { g : G | ∃ b ∈ B, g = b * c ∧ g * g = 1 }, σ * σ = 1)
    (hConj_mem : ∀ σ ∈ { g : G | ∃ b ∈ B, g = b * c ∧ g * g = 1 }, σ ∈ commConjSubgroup B c)
    (hConj_stable : ∀ g : G, ∀ σ ∈ { g : G | ∃ b ∈ B, g = b * c ∧ g * g = 1 },
      g * σ * g⁻¹ ∈ { g : G | ∃ b ∈ B, g = b * c ∧ g * g = 1 }),
    ordLE_M = (sysE0 hAComm hConj_sq hConj_mem hConj_stable).1.ordLOver HM (signRep twistSign)
  rkE_M_eq : ∀ (hAComm : ∀ x ∈ commConjSubgroup B c, ∀ y ∈ commConjSubgroup B c, x * y = y * x)
    (hConj_sq : ∀ σ ∈ { g : G | ∃ b ∈ B, g = b * c ∧ g * g = 1 }, σ * σ = 1)
    (hConj_mem : ∀ σ ∈ { g : G | ∃ b ∈ B, g = b * c ∧ g * g = 1 }, σ ∈ commConjSubgroup B c)
    (hConj_stable : ∀ g : G, ∀ σ ∈ { g : G | ∃ b ∈ B, g = b * c ∧ g * g = 1 },
      g * σ * g⁻¹ ∈ { g : G | ∃ b ∈ B, g = b * c ∧ g * g = 1 }),
    rkE_M = (sysE0 hAComm hConj_sq hConj_mem hConj_stable).1.multOver HM (signRep twistSign)

attribute [instance] CMFieldQuadraticTwistSystem.instBNormal

/-- Real-`j` system for Corollary 4.1 (`cor:realj`): given a curve `E/K` over a CM field `K`
(maximal totally real subfield `F`) with `j(E) ∈ F \ {0, 1728}`, our proved Weierstrass model
`weierstrass_j_invariant_model_spec` gives the canonical nonsingular curve `E_0/F`
(`y^2 = x^3 - 3tx - 2t`, `t = j/(j-1728)`) with `Δ ≠ 0` and `j(E_0) = j(E)`, and
isomorphism-over-`K̄` twist classification (`Aut(E_0) = {±1}`) realizes `E` as a quadratic twist
of `(E_0)_K` (tied to the same `ordLE_M` and `rkE_M`). -/
structure CMFieldRealJSystem (G : Type) [Group G] [Fintype G] where
  KField : Type
  [instKField : Field KField]
  [instCharZeroK : CharZero KField]
  FSubfield : Subfield KField
  jInv : KField
  hj_in_F : jInv ∈ FSubfield
  hj_ne_zero : jInv ≠ 0
  hj_ne_1728 : jInv ≠ 1728
  ordLE_M : ℤ
  rkE_M : ℕ
  /-- From the canonical nonsingular `F`-model `ab = weierstrassJModel ⟨jInv, hj_in_F⟩`
  (`Δ(ab) ≠ 0`, `j(ab) = jInv` — verified by our proved `weierstrass_j_invariant_model_spec`),
  Galois descent of `Aut(E_0) = {±1}` realizes `E` as a quadratic twist of `(E_0)_K` with the
  SAME `ordLE_M` and `rkE_M` (no universal quantification over other `F`-models with one fixed `G`). -/
  twistOfCanonicalModel :
    let ab := weierstrassJModel (⟨jInv, hj_in_F⟩ : FSubfield)
    weierstrassDisc ab.1 ab.2 ≠ 0 →
    (weierstrassJ ab.1 ab.2 : KField) = jInv →
    { T : CMFieldQuadraticTwistSystem G // T.ordLE_M = ordLE_M ∧ T.rkE_M = rkE_M }

attribute [instance] CMFieldRealJSystem.instKField CMFieldRealJSystem.instCharZeroK

/-- Sutherland [Corollary 21.2] input for the CM Remark following Corollary 4.1:
Does NOT assume `jInv ∈ FSubfield`! Instead supplies:
- the Hilbert class polynomial `classPoly ∈ ℚ[X]`, irreducible over `ℚ` (Sutherland Cor 21.2);
- `jInv` is a root of `classPoly`;
- the principal lattice `ℂ/𝒪` is conjugation-stable, giving a real root `r : ℝ` of `classPoly`;
- embedding extension from `ℚ(jInv)` to `K →+* ℂ` carrying `jInv` to `r` (when `minpoly` matches);
- CM-field characterization `(σ x).im = 0 ↔ x ∈ FSubfield`;
- the SAME canonical-model twist law for the SAME `(KField, FSubfield, jInv, ordLE_M, rkE_M)`!
Membership `jInv ∈ FSubfield` and rank equality for the SAME curve are then PROVED in Lean! -/
structure CMRemarkSystem (G : Type) [Group G] [Fintype G] where
  KField : Type
  [instKField : Field KField]
  [instCharZeroK : CharZero KField]
  FSubfield : Subfield KField
  jInv : KField
  hj_ne_zero : jInv ≠ 0
  hj_ne_1728 : jInv ≠ 1728
  /-- Hilbert class polynomial `H_𝒪 ∈ ℚ[X]` of the CM order `𝒪`. -/
  classPoly : Polynomial ℚ
  /-- Sutherland [Corollary 21.2]: `H_𝒪` is irreducible over `ℚ`. -/
  suth_classPoly_irred : Irreducible classPoly
  /-- `j(E)` is a root of `H_𝒪`. -/
  jInv_root_classPoly : Polynomial.aeval jInv classPoly = 0
  /-- Conjugation stability of the lattice `𝒪 ⊂ ℂ` yields a real root `r ∈ ℝ` of `H_𝒪`. -/
  realRoot : ℝ
  realRoot_root_classPoly : Polynomial.aeval (realRoot : ℂ) classPoly = 0
  /-- Field-theory embedding extension: if `z ∈ ℂ` has the same minimal polynomial over `ℚ` as
  `jInv ∈ K`, some embedding `σ : K →+* ℂ` sends `jInv` to `z`. -/
  embed_of_minpoly_eq : ∀ z : ℂ,
    minpoly ℚ jInv = minpoly ℚ z → ∃ σ : KField →+* ℂ, σ jInv = z
  /-- CM-field characterization: for every embedding `σ : K →+* ℂ`, `σ⁻¹(ℝ) = F`. -/
  cm_real_preimage : ∀ (σ : KField →+* ℂ) (x : KField),
    (σ x).im = 0 ↔ x ∈ FSubfield
  /-- Same curve's `ord_{s=1} L(E/M, s)` and `rk E(M)` over `M/K`. -/
  ordLE_M : ℤ
  rkE_M : ℕ
  /-- Canonical-model twist law for the EXACT SAME `(KField, FSubfield, jInv, ordLE_M, rkE_M)`
  once `jInv ∈ FSubfield` is proved! -/
  twistOfCanonicalModel : (hj : jInv ∈ FSubfield) →
    let ab := weierstrassJModel (⟨jInv, hj⟩ : FSubfield)
    weierstrassDisc ab.1 ab.2 ≠ 0 →
    (weierstrassJ ab.1 ab.2 : KField) = jInv →
    { T : CMFieldQuadraticTwistSystem G // T.ordLE_M = ordLE_M ∧ T.rkE_M = rkE_M }

attribute [instance] CMRemarkSystem.instKField CMRemarkSystem.instCharZeroK

/-! ### Corollary 4.2 (`cor:forms`) — Abelian Varieties Isogenous to Products of Elliptic Curves -/

/-- System for Corollary 4.2 (`cor:forms`): `P/F` as in Section 3 (group `G`), `K = P^H`,
and an abelian variety `B/K` isogenous over `P` to `∏_i E_i^{n_i}` (`E_i/F` pairwise
nonisogenous over `P`, `End_P(E_i) = ℤ`).
- Uses independent `hom : HomSpaceData A.H ι` shared across BOTH rational Mordell-Weil spaces
  (`mwDecomp`, valid even when `rk E_i(P) = 0`!) AND rational Tate modules (`tateDecomp`)!
- Proves BOTH the Mordell-Weil evaluation isomorphism `⨁_i (W_i ⊗_ℚ E_i(P)) ≃_H B(P) ⊗ ℚ` AND
  the dualized Tate isomorphism `V_ℓ(B)^∨ ≃_Γ ⨁_i (W_i^∨ ⊗_ℂ V_ℓ(E_i)^∨)` in Lean, then derives
  `ord_{s=1} L(B/K, τ, s) = ∑_i ord_{s=1} L(E_i/K, W_{i,ℂ}^∨ ⊗_ℂ τ, s)` from outside local
  product/isomorphism laws restricted specifically to these geometric `H^1` summands! -/
structure AbelianVarietyFormsSystem (G ι : Type) [Group G] [Fintype G]
    [Fintype ι] [DecidableEq ι] where
  /-- Fixing subgroup `H ≤ G` with `K = P^H`. -/
  H : Subgroup G
  /-- Each factor curve `E_i/F` has a `GaloisBSDSystem` on `P/F`. -/
  sysE : ι → GaloisBSDSystem G
  /-- Shared Hom-space `H`-representations `W_i = Hom_P(E_i, B) ⊗_ℤ ℚ` with column coordinates
  `W_i ≃_ℚ ℚ^{n_i}` (independent of Mordell-Weil rank, so valid at rank zero!). -/
  hom : HomSpaceData H ι
  /-- Rational Mordell-Weil representation `B(P) ⊗_ℤ ℚ` of `H`. -/
  BV : Type
  [instAddB : AddCommGroup BV]
  [instModB : Module ℚ BV]
  [instFinB : FiniteDimensional ℚ BV]
  bRepQ : Representation ℚ H BV
  /-- Mordell-Weil realization of `B ~_P ∏_i E_i^{n_i}` (with `pIsogeny` NOT assumed `H`-equivariant). -/
  mwDecomp : RealizationPDecomposition hom
    (fun i => (sysE i).MWQ) (fun i => (sysE i).mwRepQ.comp H.subtype) BV bRepQ
  /-- Absolute Galois group `Γ = Gal(K̄/K)` (arbitrary group, not assumed finite) with its
  natural quotient homomorphism `galProj : Γ →* H = Gal(P/K)`. -/
  AbsGal : Type
  [instGroupAbsGal : Group AbsGal]
  galProj : AbsGal →* H
  /-- Rational Tate-module realizations `V_ℓ(E_i) ⊗_{ℚ_ℓ} ℂ` and `V_ℓ(B) ⊗_{ℚ_ℓ} ℂ` as
  finite-dimensional `ℂ`-representations of `AbsGal`, sharing the SAME `hom` (inflated via
  `galProj : AbsGal →* H`)! -/
  TateEV : ι → Type
  [instAddTE : ∀ i, AddCommGroup (TateEV i)]
  [instModTE : ∀ i, Module ℂ (TateEV i)]
  [instFinTE : ∀ i, FiniteDimensional ℂ (TateEV i)]
  tateERep : ∀ i, Representation ℂ AbsGal (TateEV i)
  TateBV : Type
  [instAddTB : AddCommGroup TateBV]
  [instModTB : Module ℂ TateBV]
  [instFinTB : FiniteDimensional ℂ TateBV]
  tateBRep : Representation ℂ AbsGal TateBV
  tateDecomp : TateRealizationDecomp hom galProj TateEV tateERep TateBV tateBRep
  /-- Analytic `H^1`-level `L`-order functional on geometric `AbsGal`-representations twisted by `τ`,
  with isomorphism invariance and direct-sum additivity specialized specifically to the actual
  geometric summands `W_{i,ℂ}^∨|_Γ ⊗ V_ℓ(E_i)^∨` (never assuming additivity on discontinuous
  abstract `AbsGal`-representations without `L`-functions!). -/
  ordLB : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
    Representation ℂ H W → ℤ
  ordLH1 : ∀ {U W : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
    Representation ℂ AbsGal U → Representation ℂ H W → ℤ
  ordLH1_iso_tate : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W),
    tateBRep.dual.Equiv
      (directSumRep
        (fun i => Module.Dual ℂ (ℂ ⊗[ℚ] hom.WV i) ⊗[ℂ] Module.Dual ℂ (TateEV i))
        (fun i => Representation.tprod
          (Representation.dual ((complexifyRep (hom.WRep i)).comp galProj))
          (tateERep i).dual)) →
    ordLH1 tateBRep.dual τ =
      ordLH1
        (directSumRep
          (fun i => Module.Dual ℂ (ℂ ⊗[ℚ] hom.WV i) ⊗[ℂ] Module.Dual ℂ (TateEV i))
          (fun i => Representation.tprod
            (Representation.dual ((complexifyRep (hom.WRep i)).comp galProj))
            (tateERep i).dual))
        τ
  ordLH1_directSum_factors : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W),
    ordLH1
      (directSumRep
        (fun i => Module.Dual ℂ (ℂ ⊗[ℚ] hom.WV i) ⊗[ℂ] Module.Dual ℂ (TateEV i))
        (fun i => Representation.tprod
          (Representation.dual ((complexifyRep (hom.WRep i)).comp galProj))
          (tateERep i).dual))
      τ =
    ∑ i : ι,
      ordLH1
        (Representation.tprod
          (Representation.dual ((complexifyRep (hom.WRep i)).comp galProj))
          (tateERep i).dual)
        τ
  ordLB_eq_H1 : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W),
    ordLB τ = ordLH1 tateBRep.dual τ
  ordLH1_factor_eq : ∀ (i : ι) {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W),
    ordLH1 (Representation.tprod
      (Representation.dual ((complexifyRep (hom.WRep i)).comp galProj))
      (tateERep i).dual) τ =
    (sysE i).ordLOver H (Representation.tprod (complexifyRep (hom.WRep i)).dual τ)
  /-- Untwisted `ord_{s=1} L(B/L, s)` and `rk B(L)` for any intermediate field `L = P^{H'}`
  between `K = P^H` and `P` (`H' ≤ H`), using `H'`-invariants (Frobenius reciprocity proved!). -/
  ordLB_interm : Subgroup H → ℤ
  rkB_interm : Subgroup H → ℕ
  ordLB_interm_eq : ∀ (H' : Subgroup H),
    ordLB_interm H' = ordLB (Representation.ofMulAction ℂ H (H ⧸ H'))
  rkB_interm_eq : ∀ (H' : Subgroup H),
    rkB_interm H' = Module.finrank ℂ (signEigenspace (complexifyRep bRepQ) H' 1)

attribute [instance] AbelianVarietyFormsSystem.instAddB AbelianVarietyFormsSystem.instModB
  AbelianVarietyFormsSystem.instFinB AbelianVarietyFormsSystem.instGroupAbsGal
  AbelianVarietyFormsSystem.instAddTE AbelianVarietyFormsSystem.instModTE
  AbelianVarietyFormsSystem.instFinTE AbelianVarietyFormsSystem.instAddTB
  AbelianVarietyFormsSystem.instModTB AbelianVarietyFormsSystem.instFinTB

end BSDRankTotallyReal
