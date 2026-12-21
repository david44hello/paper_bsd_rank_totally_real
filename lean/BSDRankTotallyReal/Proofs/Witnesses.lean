-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankTotallyReal.Defs.BSDInterfaces
public import BSDRankTotallyReal.Proofs.CyclicPermBasis
public import BSDRankTotallyReal.Proofs.GroupReductions
public import BSDRankTotallyReal.Proofs.QuarticD8
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

namespace BSDRankTotallyReal

open scoped BigOperators TensorProduct

/-! ### Reusable linear-algebra & representation-theory helpers for consistency witnesses -/

private lemma zmod4_cases_w (k : ZMod 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private noncomputable def intertwiningEquivOfEquivLeft {G V₁ V₂ W : Type} [Group G]
    [AddCommMonoid V₁] [Module ℂ V₁] [AddCommMonoid V₂] [Module ℂ V₂]
    [AddCommGroup W] [Module ℂ W]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂}
    (e : ρ₁.Equiv ρ₂) (σ : Representation ℂ G W) :
    Representation.IntertwiningMap ρ₁ σ ≃ₗ[ℂ] Representation.IntertwiningMap ρ₂ σ where
  toFun f :=
    { toLinearMap := f.toLinearMap.comp e.symm.toIntertwiningMap.toLinearMap
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply]
        have h1 := LinearMap.ext_iff.mp (e.symm.toIntertwiningMap.isIntertwining' g) v
        have h2 := LinearMap.ext_iff.mp (f.isIntertwining' g) (e.symm.toIntertwiningMap.toLinearMap v)
        simp only [LinearMap.comp_apply] at h1 h2
        rw [h1, h2] }
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl
  invFun f :=
    { toLinearMap := f.toLinearMap.comp e.toIntertwiningMap.toLinearMap
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply]
        have h1 := LinearMap.ext_iff.mp (e.toIntertwiningMap.isIntertwining' g) v
        have h2 := LinearMap.ext_iff.mp (f.isIntertwining' g) (e.toIntertwiningMap.toLinearMap v)
        simp only [LinearMap.comp_apply] at h1 h2
        rw [h1, h2] }
  left_inv f := by
    ext v
    change f (e.symm (e v)) = f v
    simp
  right_inv f := by
    ext v
    change f (e (e.symm v)) = f v
    simp

private noncomputable def intertwiningEquivOfEquivRight {G V W₁ W₂ : Type} [Group G]
    [AddCommMonoid V] [Module ℂ V] [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂]
    (ρ : Representation ℂ G V)
    {σ₁ : Representation ℂ G W₁} {σ₂ : Representation ℂ G W₂}
    (e : σ₁.Equiv σ₂) :
    Representation.IntertwiningMap ρ σ₁ ≃ₗ[ℂ] Representation.IntertwiningMap ρ σ₂ where
  toFun f :=
    { toLinearMap := e.toIntertwiningMap.toLinearMap.comp f.toLinearMap
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply]
        have h1 := LinearMap.ext_iff.mp (f.isIntertwining' g) v
        have h2 := LinearMap.ext_iff.mp (e.toIntertwiningMap.isIntertwining' g) (f.toLinearMap v)
        simp only [LinearMap.comp_apply] at h1 h2
        rw [h1, h2] }
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp
  invFun f :=
    { toLinearMap := e.symm.toIntertwiningMap.toLinearMap.comp f.toLinearMap
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply]
        have h1 := LinearMap.ext_iff.mp (f.isIntertwining' g) v
        have h2 := LinearMap.ext_iff.mp (e.symm.toIntertwiningMap.isIntertwining' g) (f.toLinearMap v)
        simp only [LinearMap.comp_apply] at h1 h2
        rw [h1, h2] }
  left_inv f := by
    ext v
    change e.symm (e (f v)) = f v
    simp
  right_inv f := by
    ext v
    change e (e.symm (f v)) = f v
    simp

private noncomputable def intertwiningProdEquiv {G V₁ V₂ W : Type} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup W] [Module ℂ W]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂)
    (σ : Representation ℂ G W) :
    Representation.IntertwiningMap (prodRep ρ₁ ρ₂) σ ≃ₗ[ℂ]
      Representation.IntertwiningMap ρ₁ σ × Representation.IntertwiningMap ρ₂ σ where
  toFun f :=
    ( { toLinearMap := f.toLinearMap.comp (LinearMap.inl ℂ V₁ V₂)
        isIntertwining' := fun g => by
          apply LinearMap.ext; intro v
          have h := LinearMap.ext_iff.mp (f.isIntertwining' g) (v, 0)
          simpa [prodRep] using h },
      { toLinearMap := f.toLinearMap.comp (LinearMap.inr ℂ V₁ V₂)
        isIntertwining' := fun g => by
          apply LinearMap.ext; intro v
          have h := LinearMap.ext_iff.mp (f.isIntertwining' g) (0, v)
          simpa [prodRep] using h } )
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun fg :=
    { toLinearMap := fg.1.toLinearMap.comp (LinearMap.fst ℂ V₁ V₂) +
        fg.2.toLinearMap.comp (LinearMap.snd ℂ V₁ V₂)
      isIntertwining' := fun g => by
        apply LinearMap.ext; rintro ⟨v₁, v₂⟩
        have h1 := LinearMap.ext_iff.mp (fg.1.isIntertwining' g) v₁
        have h2 := LinearMap.ext_iff.mp (fg.2.isIntertwining' g) v₂
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, prodRep, MonoidHom.coe_mk, OneHom.coe_mk,
          LinearMap.prodMap_apply, map_add] at h1 h2 ⊢
        rw [h1, h2] }
  left_inv f := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    rintro ⟨v₁, v₂⟩
    change f (v₁, 0) + f (0, v₂) = f (v₁, v₂)
    rw [← map_add]
    simp
  right_inv fg := by
    apply Prod.ext
    · ext v₁; change fg.1 v₁ + fg.2 0 = fg.1 v₁; simp
    · ext v₂; change fg.1 0 + fg.2 v₂ = fg.2 v₂; simp

private lemma finrank_intertwining_prod {G V₁ V₂ W : Type} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂)
    (σ : Representation ℂ G W) :
    Module.finrank ℂ (Representation.IntertwiningMap (prodRep ρ₁ ρ₂) σ) =
      Module.finrank ℂ (Representation.IntertwiningMap ρ₁ σ) +
      Module.finrank ℂ (Representation.IntertwiningMap ρ₂ σ) := by
  rw [(intertwiningProdEquiv ρ₁ ρ₂ σ).finrank_eq, Module.finrank_prod]

/-- Linear equivalence `ℂ ⊗_ℚ (Fin r → ℚ) ≃ₗ[ℂ] (Fin r → ℂ)`. -/
private noncomputable def complexifyFinEquiv (r : ℕ) :
    (ℂ ⊗[ℚ] (Fin r → ℚ)) ≃ₗ[ℂ] (Fin r → ℂ) :=
  let toFunQ : (ℂ ⊗[ℚ] (Fin r → ℚ)) →ₗ[ℚ] (Fin r → ℂ) :=
    TensorProduct.lift
      { toFun := fun z =>
          { toFun := fun f i => z * (f i : ℂ)
            map_add' := fun f₁ f₂ => by ext i; simp [mul_add]
            map_smul' := fun q f => by ext i; simp [Rat.smul_def]; ring }
        map_add' := fun z₁ z₂ => by apply LinearMap.ext; intro f; ext i; simp [add_mul]
        map_smul' := fun q z => by
          apply LinearMap.ext; intro f; ext i
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
            Rat.smul_def, RingHom.id_apply]
          ring }
  let toFun : (ℂ ⊗[ℚ] (Fin r → ℚ)) →ₗ[ℂ] (Fin r → ℂ) :=
    { toFun := toFunQ
      map_add' := toFunQ.map_add
      map_smul' := fun c t => by
        induction t using TensorProduct.inductionOn with
        | add t₁ t₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
        | tmul z f =>
          ext i
          change toFunQ ((c * z) ⊗ₜ[ℚ] f) i = c * toFunQ (z ⊗ₜ[ℚ] f) i
          simp only [toFunQ, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
          ring }
  let invFun : (Fin r → ℂ) →ₗ[ℂ] (ℂ ⊗[ℚ] (Fin r → ℚ)) :=
    { toFun := fun f => ∑ i : Fin r, f i ⊗ₜ[ℚ] (Pi.single (M := fun _ => ℚ) i (1 : ℚ))
      map_add' := fun f₁ f₂ => by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact (TensorProduct.smul_tmul' c (f i) _).symm }
  { toFun := toFun
    map_add' := map_add toFun
    map_smul' := map_smul toFun
    invFun := invFun
    left_inv := fun t => by
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul z f =>
        change ∑ i : Fin r, (z * (f i : ℂ)) ⊗ₜ[ℚ] (Pi.single (M := fun _ => ℚ) i (1 : ℚ)) =
          z ⊗ₜ[ℚ] f
        have hstep : ∀ i : Fin r,
            (z * (f i : ℂ)) ⊗ₜ[ℚ] (Pi.single (M := fun _ => ℚ) i (1 : ℚ)) =
            z ⊗ₜ[ℚ] ((f i) • (Pi.single (M := fun _ => ℚ) i (1 : ℚ))) := fun i => by
          have hz : z * (f i : ℂ) = (f i) • z := by rw [Rat.smul_def, mul_comm]
          rw [hz, TensorProduct.smul_tmul]
        simp_rw [hstep, ← TensorProduct.tmul_sum]
        congr 1
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro hj; exact absurd (Finset.mem_univ j) hj
    right_inv := fun f => by
      ext j
      change toFun (∑ i : Fin r, f i ⊗ₜ[ℚ] (Pi.single (M := fun _ => ℚ) i (1 : ℚ))) j = f j
      rw [map_sum, Finset.sum_apply]
      change ∑ i : Fin r, f i * (((Pi.single (M := fun _ => ℚ) i (1 : ℚ) j) : ℚ) : ℂ) = f j
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj; exact absurd (Finset.mem_univ j) hj }

private lemma finrank_complexify_fin (r : ℕ) :
    Module.finrank ℂ (ℂ ⊗[ℚ] (Fin r → ℚ)) = r := by
  rw [(complexifyFinEquiv r).finrank_eq, Module.finrank_fin_fun]

private lemma finrank_signEigenspace_trivial {G : Type} [Group G] (r : ℕ) (H : Subgroup G) :
    Module.finrank ℂ
      (signEigenspace (complexifyRep (Representation.trivial ℚ G (Fin r → ℚ))) H 1) = r := by
  have htop :
      signEigenspace (complexifyRep (Representation.trivial ℚ G (Fin r → ℚ))) H 1 = ⊤ := by
    rw [eq_top_iff]
    intro v _ j
    simp only [complexifyRep, MonoidHom.coe_mk, OneHom.coe_mk, Representation.trivial,
      LinearMap.baseChange_one, Module.End.one_apply, MonoidHom.one_apply, Units.val_one,
      Int.cast_one, one_smul]
  rw [htop, finrank_top, finrank_complexify_fin]

private lemma finrank_intertwining_trivial_complexify {G : Type} [Group G] (r : ℕ) :
    Module.finrank ℂ
      (Representation.IntertwiningMap (Representation.trivial ℂ G ℂ)
        (complexifyRep (Representation.trivial ℚ G (Fin r → ℚ)))) = r := by
  let e : Representation.IntertwiningMap (Representation.trivial ℂ G ℂ)
      (complexifyRep (Representation.trivial ℚ G (Fin r → ℚ))) ≃ₗ[ℂ] (ℂ ⊗[ℚ] (Fin r → ℚ)) :=
    { toFun := fun f => f 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v =>
        { toLinearMap := LinearMap.toSpanSingleton ℂ _ v
          isIntertwining' := fun g => by
            apply LinearMap.ext_ring
            simp [Representation.trivial, complexifyRep] }
      left_inv := fun f => by
        ext
        simp [LinearMap.toSpanSingleton_apply]
      right_inv := fun v => by simp [LinearMap.toSpanSingleton_apply] }
  rw [e.finrank_eq, finrank_complexify_fin]

/-! ### Conjunct 1: `witnessBaseInputs : BaseRankInputs` -/

private noncomputable def witnessBaseInputs : BaseRankInputs where
  Field := Bool
  IsTotallyReal b := b = true
  IsImagQuadratic b := b = false
  Curve _ := ℕ × Bool × Bool
  HasGeometricCM E := E.2.1 = true
  IsModular {b} E := E.2.2 = true ∨ (b = false ∧ E.2.1 = false)
  ordL E := (E.1 : ℤ)
  rk E := E.1
  chandler_cm _ _ _ := rfl
  chandler_modular _ _ _ := rfl
  oai030_modular {b} E hb hncm := by
    right
    refine ⟨hb, ?_⟩
    cases h : E.2.1
    · rfl
    · exact absurd h hncm
  goel_pm_realization {b} E _ _ := by
    refine ⟨{
      G := Multiplicative (ZMod 1)
      fixedField := fun _ => true
      baseChange := fun _ => (E.1, false, true)
      fixedField_totallyReal := fun _ => rfl
      baseChange_modular := fun _ => Or.inl rfl
      MWQ := Fin E.1 → ℚ
      mwRepQ := Representation.trivial ℚ (Multiplicative (ZMod 1)) (Fin E.1 → ℚ)
      rk_base_eq := (finrank_signEigenspace_trivial E.1 ⊤).symm
      rk_cyc_eq := fun c => (finrank_signEigenspace_trivial E.1 (cycClassRep c).1).symm
      ordLRep := fun {_} _ _ _ ρ =>
        (Module.finrank ℂ
          (Representation.IntertwiningMap ρ
            (complexifyRep (Representation.trivial ℚ (Multiplicative (ZMod 1)) (Fin E.1 → ℚ)))) : ℤ)
      ordLRep_iso := fun {_ _} _ _ _ _ _ _ {_ _} e => by
        exact_mod_cast (intertwiningEquivOfEquivLeft e _).finrank_eq
      ordLRep_prod := fun {_ _} _ _ _ _ _ _ ρ₁ ρ₂ => by
        exact_mod_cast finrank_intertwining_prod ρ₁ ρ₂ _
      ordL_base_eq := by
        exact_mod_cast (finrank_intertwining_trivial_complexify (G := Multiplicative (ZMod 1)) E.1).symm
      ordL_cyc_eq := fun c => by
        have h1 : Module.finrank ℂ
            (Representation.IntertwiningMap
              (Representation.ofMulAction ℂ (Multiplicative (ZMod 1))
                (Multiplicative (ZMod 1) ⧸ (cycClassRep c).1))
              (complexifyRep (Representation.trivial ℚ (Multiplicative (ZMod 1)) (Fin E.1 → ℚ)))) =
            Module.finrank ℂ
              (Representation.IntertwiningMap
                (Representation.ind (cycClassRep c).1.subtype (signRep 1))
                (complexifyRep (Representation.trivial ℚ (Multiplicative (ZMod 1)) (Fin E.1 → ℚ)))) :=
          (intertwiningEquivOfEquivLeft (ofMulActionEquivIndTrivial (cycClassRep c).1) _).finrank_eq
        change (E.1 : ℤ) = (Module.finrank ℂ _ : ℤ)
        rw [h1, finrank_intertwining_ind_sign, finrank_signEigenspace_trivial]
    }⟩

/-! ### Universal `GaloisBSDSystem` builder -/

private noncomputable def mkWitnessGaloisSystem (G : Type) [Group G] [Fintype G]
    (s3Case : Section3Case G) (r : ℕ) : GaloisBSDSystem G where
  baseInputs := witnessBaseInputs
  s3Case := s3Case
  MWQ := Fin r → ℚ
  mwRepQ := Representation.trivial ℚ G (Fin r → ℚ)
  ordLRep := fun {_} _ _ _ ρ =>
    (Module.finrank ℂ
      (Representation.IntertwiningMap ρ
        (complexifyRep (Representation.trivial ℚ G (Fin r → ℚ)))) : ℤ)
  ordLRep_iso := fun {_ _} _ _ _ _ _ _ {_ _} e => by
    exact_mod_cast (intertwiningEquivOfEquivLeft e _).finrank_eq
  ordLRep_prod := fun {_ _} _ _ _ _ _ _ ρ₁ ρ₂ => by
    exact_mod_cast finrank_intertwining_prod ρ₁ ρ₂ _
  ordLRep_dual := fun {_} _ _ _ ρ => by
    exact_mod_cast finrank_intertwining_dual_eq (Representation.trivial ℚ G (Fin r → ℚ)) ρ
  subFieldAboveA _ _ :=
    match s3Case with
    | .totallyRealAbelian _ _ _ _ _ _ => true
    | .imagQuadMultiquadratic _ => false
  subFieldAboveA_criterion := by
    cases s3Case <;> intro J hJ _ <;> rfl
  twistCurve J _ η :=
    (Module.finrank ℂ
      (signEigenspace (complexifyRep (Representation.trivial ℚ G (Fin r → ℚ))) J η),
      true, true)
  ordL_ind_sign J _ η := by
    change (Module.finrank ℂ _ : ℤ) = (Module.finrank ℂ _ : ℤ)
    exact_mod_cast finrank_intertwining_ind_sign
      (complexifyRep (Representation.trivial ℚ G (Fin r → ℚ))) J η
  rk_twist_eq_eigenspace _ _ _ := rfl
  ordLSubfield H :=
    (Module.finrank ℂ
      (Representation.IntertwiningMap
        (Representation.ofMulAction ℂ G (G ⧸ H))
        (complexifyRep (Representation.trivial ℚ G (Fin r → ℚ)))) : ℤ)
  ordLSubfield_eq_perm _ := rfl
  rkSubfield H :=
    Module.finrank ℂ
      (signEigenspace (complexifyRep (Representation.trivial ℚ G (Fin r → ℚ))) H 1)
  rkSubfield_eq_invariants _ := rfl
  ordLOver := fun H {_} _ _ _ τ =>
    (Module.finrank ℂ
      (Representation.IntertwiningMap
        (Representation.ind H.subtype τ)
        (complexifyRep (Representation.trivial ℚ G (Fin r → ℚ)))) : ℤ)
  ordLOver_eq_ind := fun _ {_} _ _ _ _ => rfl

private lemma mkWitnessGaloisSystem_rkSubfield {G : Type} [Group G] [Fintype G]
    (s3Case : Section3Case G) (r : ℕ) (H : Subgroup G) :
    (mkWitnessGaloisSystem G s3Case r).rkSubfield H = r :=
  finrank_signEigenspace_trivial r H

private lemma mkWitnessGaloisSystem_ordLSubfield {G : Type} [Group G] [Fintype G]
    (s3Case : Section3Case G) (r : ℕ) (H : Subgroup G) :
    (mkWitnessGaloisSystem G s3Case r).ordLSubfield H = (r : ℤ) := by
  change (Module.finrank ℂ
      (Representation.IntertwiningMap
        (Representation.ofMulAction ℂ G (G ⧸ H))
        (complexifyRep (Representation.trivial ℚ G (Fin r → ℚ)))) : ℤ) = (r : ℤ)
  rw [(intertwiningEquivOfEquivLeft (ofMulActionEquivIndTrivial H) _).finrank_eq,
    finrank_intertwining_ind_sign, finrank_signEigenspace_trivial]

/-! ### Concrete `D_8` Case (1) and `C_2 × C_2` Case (2) witnesses -/

private lemma d8SubA_comm : ∀ x ∈ d8SubA, ∀ y ∈ d8SubA, x * y = y * x := by
  have hAelem : IsElemAbelianTwo d8SubA := d8_quartic_mixed_orbit_decomp_proof.2.2.1
  exact fun x hx y hy => hAelem.mul_comm hx hy

private lemma d8SubA_normal : d8SubA.Normal :=
  d8_quartic_mixed_orbit_decomp_proof.2.1

private def d8Case : Section3Case D8 :=
  Section3Case.totallyRealAbelian d8SubA d8SubA_comm
    { g : D8 | g ∈ d8SubA }
    (fun c hc => d8_quartic_mixed_orbit_decomp_proof.2.2.1 c hc)
    (fun _ hc => hc)
    (fun g c hc => Subgroup.Normal.conj_mem d8SubA_normal c hc g)

private lemma d8Case_elemSubgroup : d8Case.elemSubgroup = d8SubA := by
  ext x
  change x ∈ d8SubA.normalCore ∧ x * x = 1 ↔ x ∈ d8SubA
  constructor
  · intro hx; exact Subgroup.normalCore_le d8SubA hx.1
  · intro hx
    refine ⟨?_, d8_quartic_mixed_orbit_decomp_proof.2.2.1 x hx⟩
    intro g
    exact Subgroup.Normal.conj_mem d8SubA_normal x hx g

private lemma elem2_c2xc2 :
    IsElemAbelianTwo (⊤ : Subgroup (Multiplicative (ZMod 2 × ZMod 2))) := by
  intro a _
  change Multiplicative.ofAdd (Multiplicative.toAdd a + Multiplicative.toAdd a) =
    Multiplicative.ofAdd (0 : ZMod 2 × ZMod 2)
  congr 1
  rcases Multiplicative.toAdd a with ⟨x, y⟩
  ext <;> fin_cases x <;> fin_cases y <;> decide

/-! ### Conjunct 6--8: `CMFieldQuadraticTwistSystem`, `CMFieldRealJSystem`, `CMRemarkSystem` -/

private lemma d8_sup_sr1_eq_top : d8SubA ⊔ Subgroup.zpowers (DihedralGroup.sr (1 : ZMod 4)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hr2 : DihedralGroup.r (2 : ZMod 4) ∈ d8SubA := by
    have : DihedralGroup.r (2 : ZMod 4) = d8Rot ^ 2 := by decide
    rw [this]; exact Subgroup.subset_closure (by simp)
  have hsr0 : DihedralGroup.sr (0 : ZMod 4) ∈ d8SubA :=
    Subgroup.subset_closure (by simp [d8Conj])
  have hsr2 : DihedralGroup.sr (2 : ZMod 4) ∈ d8SubA := by
    have : DihedralGroup.sr (2 : ZMod 4) = (d8Rot ^ 2) * d8Conj := by decide
    rw [this]
    exact d8SubA.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  have hsr1 : DihedralGroup.sr (1 : ZMod 4) ∈ Subgroup.zpowers (DihedralGroup.sr (1 : ZMod 4)) :=
    Subgroup.mem_zpowers _
  cases g with
  | r k =>
    rcases zmod4_cases_w k with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · have : DihedralGroup.r (1 : ZMod 4) = DihedralGroup.sr 0 * DihedralGroup.sr 1 := by decide
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hsr0) (Subgroup.mem_sup_right hsr1)
    · exact Subgroup.mem_sup_left hr2
    · have : DihedralGroup.r (3 : ZMod 4) = DihedralGroup.sr 2 * DihedralGroup.sr 1 := by decide
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hsr2) (Subgroup.mem_sup_right hsr1)
  | sr k =>
    rcases zmod4_cases_w k with rfl | rfl | rfl | rfl
    · exact Subgroup.mem_sup_left hsr0
    · exact Subgroup.mem_sup_right hsr1
    · exact Subgroup.mem_sup_left hsr2
    · have : DihedralGroup.sr (3 : ZMod 4) = DihedralGroup.r 2 * DihedralGroup.sr 1 := by decide
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hr2) (Subgroup.mem_sup_right hsr1)

private noncomputable def witnessCMQuadTwist : CMFieldQuadraticTwistSystem D8 where
  B := d8SubA
  instBNormal := d8SubA_normal
  hB_elem := d8_quartic_mixed_orbit_decomp_proof.2.2.1
  c := DihedralGroup.sr 1
  hc_sq := by decide
  hG_gen := d8_sup_sr1_eq_top
  HM := d8SubA
  hHM_le_B := le_rfl
  twistSign := 1
  sysE0 hAComm hsq hmem hst :=
    ⟨mkWitnessGaloisSystem D8
      (Section3Case.totallyRealAbelian (commConjSubgroup d8SubA (DihedralGroup.sr 1)) hAComm
        { g : D8 | ∃ b ∈ d8SubA, g = b * DihedralGroup.sr 1 ∧ g * g = 1 } hsq hmem hst) 1,
      rfl⟩
  ordLE_M := 1
  rkE_M := 1
  ordLE_M_eq _ _ _ _ := by
    change (1 : ℤ) = (Module.finrank ℂ
      (Representation.IntertwiningMap
        (Representation.ind d8SubA.subtype (signRep (1 : d8SubA →* ℤˣ)))
        (complexifyRep (Representation.trivial ℚ D8 (Fin 1 → ℚ)))) : ℤ)
    rw [finrank_intertwining_ind_sign, finrank_signEigenspace_trivial]
    rfl
  rkE_M_eq _ _ _ _ := by
    change 1 = Module.finrank ℂ
      (Representation.IntertwiningMap (signRep (1 : d8SubA →* ℤˣ))
        ((complexifyRep (Representation.trivial ℚ D8 (Fin 1 → ℚ))).comp d8SubA.subtype))
    rw [(intertwiningSignRepEquiv _ d8SubA 1).finrank_eq, finrank_signEigenspace_trivial]

private noncomputable def witnessCMRealJ : CMFieldRealJSystem D8 where
  KField := ℚ
  FSubfield := ⊤
  jInv := 1
  hj_in_F := trivial
  hj_ne_zero := one_ne_zero
  hj_ne_1728 := by norm_num
  ordLE_M := 1
  rkE_M := 1
  twistOfCanonicalModel _ _ := ⟨witnessCMQuadTwist, rfl, rfl⟩

private noncomputable def witnessCMRemark : CMRemarkSystem D8 where
  KField := ℚ
  FSubfield := ⊤
  jInv := 1
  hj_ne_zero := one_ne_zero
  hj_ne_1728 := by norm_num
  classPoly := Polynomial.X - Polynomial.C 1
  suth_classPoly_irred := Polynomial.irreducible_X_sub_C (1 : ℚ)
  jInv_root_classPoly := by simp
  realRoot := 1
  realRoot_root_classPoly := by simp
  embed_of_minpoly_eq z hz := by
    have hmp1 : minpoly ℚ (1 : ℚ) = Polynomial.X - Polynomial.C 1 := by
      refine (minpoly.unique ℚ (1 : ℚ) (Polynomial.monic_X_sub_C 1) (by simp) ?_).symm
      intro q hqm hq
      exact Polynomial.degree_le_of_dvd
        (Polynomial.dvd_iff_isRoot.mpr (by simpa [Polynomial.IsRoot] using hq)) hqm.ne_zero
    have hroot : Polynomial.aeval z (Polynomial.X - Polynomial.C (1 : ℚ)) = 0 := by
      rw [← hmp1, hz]
      exact minpoly.aeval ℚ z
    have hz1 : z = 1 := by
      simpa [sub_eq_zero] using hroot
    exact ⟨algebraMap ℚ ℂ, by rw [hz1, map_one]⟩
  cm_real_preimage σ x := by
    have hσ : σ = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [hσ]
    simp
  ordLE_M := 1
  rkE_M := 1
  twistOfCanonicalModel _ _ _ := ⟨witnessCMQuadTwist, rfl, rfl⟩

/-! ### Conjunct 9: Rank-zero `AbelianVarietyFormsSystem D8 (Fin 1)` -/

private noncomputable def witnessAVRankZero : AbelianVarietyFormsSystem D8 (Fin 1) :=
  let H : Subgroup D8 := ⊤
  let hom : HomSpaceData H (Fin 1) :=
    { mult := fun _ => 1
      WV := fun _ => ℚ
      WRep := fun _ => Representation.trivial ℚ H ℚ
      homColEquiv := fun _ => (LinearEquiv.funUnique (Fin 1) ℚ ℚ).symm }
  { H := H
    sysE := fun _ => mkWitnessGaloisSystem D8 d8Case 0
    hom := hom
    BV := Fin 0 → ℚ
    bRepQ := Representation.trivial ℚ H (Fin 0 → ℚ)
    mwDecomp :=
      { pIsogeny :=
          { toFun := fun _ _ _ => Fin.elim0
            map_add' := fun _ _ => funext fun _ => funext fun _ => funext fun i => Fin.elim0 i
            map_smul' := fun _ _ => funext fun _ => funext fun _ => funext fun i => Fin.elim0 i
            invFun := fun _ => Fin.elim0
            left_inv := fun _ => funext fun i => Fin.elim0 i
            right_inv := fun _ => funext fun _ => funext fun _ => funext fun i => Fin.elim0 i }
        evalAct := fun _ => 0
        evalAct_equivariant := fun _ _ _ _ => by simp
        evalAct_col_compat := fun _ _ _ _ _ => funext fun i => Fin.elim0 i }
    AbsGal := H
    galProj := MonoidHom.id H
    TateEV := fun _ => ℂ
    tateERep := fun _ => Representation.trivial ℂ H ℂ
    TateBV := ℂ
    tateBRep := Representation.trivial ℂ H ℂ
    tateDecomp :=
      { pIsogeny :=
          { toFun := fun z _ _ => z
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun f => f 0 0
            left_inv := fun _ => rfl
            right_inv := fun f => by ext i j; fin_cases i; fin_cases j; rfl }
        evalAct := fun i =>
          { toFun := fun w => LinearMap.toSpanSingleton ℂ ℂ (hom.homColEquivC i w 0)
            map_add' := fun w₁ w₂ => by
              apply LinearMap.ext; intro z
              simp only [LinearMap.add_apply, map_add, Pi.add_apply, LinearMap.toSpanSingleton_apply,
                smul_eq_mul]
              ring
            map_smul' := fun c w => by
              apply LinearMap.ext; intro z
              simp only [LinearMap.smul_apply, map_smul, Pi.smul_apply,
                LinearMap.toSpanSingleton_apply, RingHom.id_apply, smul_eq_mul]
              ring }
        evalAct_equivariant := fun i h w z => by
          have h1 : complexifyRep (hom.WRep i) h w = w := by
            change LinearMap.baseChange ℂ (1 : ℚ →ₗ[ℚ] ℚ) w = w
            rw [LinearMap.baseChange_one]
            rfl
          simp only [LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.comp_apply, MonoidHom.id_apply,
            Representation.trivial_apply, h1]
        evalAct_col_compat := fun i w z j m => by
          fin_cases i; fin_cases j; fin_cases m
          simp [LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] }
    ordLB := fun {_} _ _ _ _ => 0
    ordLH1 := fun {_ _} _ _ _ _ _ _ _ _ => 0
    ordLH1_iso_tate := fun {_} _ _ _ _ _ => rfl
    ordLH1_directSum_factors := fun {_} _ _ _ _ => by simp
    ordLB_eq_H1 := fun {_} _ _ _ _ => rfl
    ordLH1_factor_eq := fun i {_} _ _ _ τ => by
      change (0 : ℤ) = (Module.finrank ℂ
        (Representation.IntertwiningMap
          (Representation.ind H.subtype (Representation.tprod (complexifyRep (hom.WRep i)).dual τ))
          (complexifyRep (Representation.trivial ℚ D8 (Fin 0 → ℚ)))) : ℤ)
      have hsub : Subsingleton (ℂ ⊗[ℚ] (Fin 0 → ℚ)) :=
        Module.finrank_zero_iff.mp (finrank_complexify_fin 0)
      have _ : Subsingleton
          (Representation.IntertwiningMap
            (Representation.ind H.subtype (Representation.tprod (complexifyRep (hom.WRep i)).dual τ))
            (complexifyRep (Representation.trivial ℚ D8 (Fin 0 → ℚ)))) :=
        ⟨fun f g => by ext v; exact Subsingleton.elim _ _⟩
      simp [Module.finrank_zero_of_subsingleton]
    ordLB_interm := fun _ => 0
    rkB_interm := fun _ => 0
    ordLB_interm_eq := fun _ => rfl
    rkB_interm_eq := fun H' => (finrank_signEigenspace_trivial 0 H').symm }

/-! ### Conjunct 10: Non-`H`-equivariant quadratic-twist `AbelianVarietyFormsSystem D8 (Fin 1)` -/

private def eps2RepQ : Representation ℚ (⊤ : Subgroup D8) ℚ where
  toFun h := ((d8Eps2 h : ℤ) : ℚ) • LinearMap.id
  map_one' := by apply LinearMap.ext; intro x; simp
  map_mul' h₁ h₂ := by
    apply LinearMap.ext; intro x
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, map_mul,
      Units.val_mul, Int.cast_mul, smul_eq_mul]
    ring

private def eps2RepQFin1 : Representation ℚ (⊤ : Subgroup D8) (Fin 1 → ℚ) where
  toFun h := ((d8Eps2 h : ℤ) : ℚ) • LinearMap.id
  map_one' := by apply LinearMap.ext; intro x; ext i; simp
  map_mul' h₁ h₂ := by
    apply LinearMap.ext; intro x; ext i
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, map_mul,
      Units.val_mul, Int.cast_mul, Pi.smul_apply, smul_eq_mul]
    ring

private noncomputable def tprodEquivLeft {G V₁ V₂ W : Type} [Group G]
    [AddCommMonoid V₁] [Module ℂ V₁] [AddCommMonoid V₂] [Module ℂ V₂]
    [AddCommMonoid W] [Module ℂ W]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂}
    (e : ρ₁.Equiv ρ₂) (τ : Representation ℂ G W) :
    (Representation.tprod ρ₁ τ).Equiv (Representation.tprod ρ₂ τ) :=
  Representation.Equiv.mk
    (TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl ℂ W))
    (fun g => by
      apply TensorProduct.ext
      apply LinearMap.ext; intro v
      apply LinearMap.ext; intro w
      change (e.toLinearEquiv (ρ₁ g v)) ⊗ₜ[ℂ] (τ g w) = (ρ₂ g (e.toLinearEquiv v)) ⊗ₜ[ℂ] (τ g w)
      have h := LinearMap.ext_iff.mp (e.toIntertwiningMap.isIntertwining' g) v
      simp only [LinearMap.comp_apply] at h
      exact congrArg (fun x => x ⊗ₜ[ℂ] τ g w) h)

private noncomputable def tprodTrivDualCancel {G V W : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (τ : Representation ℂ G W) :
    (Representation.tprod
        (Representation.tprod ρ (Representation.trivial ℂ G ℂ).dual) τ).Equiv
      (Representation.tprod ρ τ) :=
  let eDualTriv : Module.Dual ℂ ℂ ≃ₗ[ℂ] ℂ :=
    { toFun := fun φ => φ 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun z => z • LinearMap.id
      left_inv := fun φ => by apply LinearMap.ext_ring; simp
      right_inv := fun z => by simp }
  let eMid : (V ⊗[ℂ] Module.Dual ℂ ℂ) ≃ₗ[ℂ] V :=
    (TensorProduct.congr (LinearEquiv.refl ℂ V) eDualTriv).trans (TensorProduct.rid ℂ V)
  let eAll : ((V ⊗[ℂ] Module.Dual ℂ ℂ) ⊗[ℂ] W) ≃ₗ[ℂ] (V ⊗[ℂ] W) :=
    TensorProduct.congr eMid (LinearEquiv.refl ℂ W)
  Representation.Equiv.mk eAll (fun g => by
    apply TensorProduct.ext
    apply LinearMap.ext; intro vw
    apply LinearMap.ext; intro w
    induction vw using TensorProduct.inductionOn with
    | add x y hx hy =>
      change eAll ((Representation.tprod _ τ g) ((x + y) ⊗ₜ[ℂ] w)) =
        (Representation.tprod ρ τ g) (eAll ((x + y) ⊗ₜ[ℂ] w))
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) hx hy
    | tmul v φ =>
      change eAll ((ρ g v ⊗ₜ[ℂ] (Representation.trivial ℂ G ℂ).dual g φ) ⊗ₜ[ℂ] τ g w) =
        (Representation.tprod ρ τ g) (eAll ((v ⊗ₜ[ℂ] φ) ⊗ₜ[ℂ] w))
      simp only [eAll, eMid, eDualTriv, TensorProduct.congr_tmul, LinearEquiv.trans_apply,
        LinearEquiv.refl_apply, TensorProduct.rid_tmul, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Representation.dual_apply, Module.Dual.transpose_apply,
        LinearMap.comp_apply, Representation.trivial_apply, Representation.tprod_apply,
        TensorProduct.map_tmul, map_smul])

private noncomputable def complexifyTrivFin1EquivTriv (G : Type) [Group G] :
    Representation.Equiv
      ((complexifyRep (Representation.trivial ℚ G (Fin 1 → ℚ))).comp (⊤ : Subgroup G).subtype)
      (Representation.trivial ℂ (⊤ : Subgroup G) ℂ) :=
  let e : (ℂ ⊗[ℚ] (Fin 1 → ℚ)) ≃ₗ[ℂ] ℂ :=
    (complexifyFinEquiv 1).trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ)
  Representation.Equiv.mk e (fun _ => by
    apply LinearMap.ext; intro t
    change e (LinearMap.baseChange ℂ (1 : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ)) t) = e t
    rw [LinearMap.baseChange_one]
    rfl)

private noncomputable def witnessAVTwist : AbelianVarietyFormsSystem D8 (Fin 1) :=
  let H : Subgroup D8 := ⊤
  let hom : HomSpaceData H (Fin 1) :=
    { mult := fun _ => 1
      WV := fun _ => ℚ
      WRep := fun _ => eps2RepQ
      homColEquiv := fun _ => (LinearEquiv.funUnique (Fin 1) ℚ ℚ).symm }
  { H := H
    sysE := fun _ => mkWitnessGaloisSystem D8 d8Case 1
    hom := hom
    BV := Fin 1 → ℚ
    bRepQ := eps2RepQFin1
    mwDecomp :=
      { pIsogeny :=
          { toFun := fun x _ _ => x
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun f => f 0 0
            left_inv := fun _ => rfl
            right_inv := fun f => by ext i k; fin_cases i; fin_cases k; rfl }
        evalAct := fun _ =>
          { toFun := fun w => w • LinearMap.id
            map_add' := fun w₁ w₂ => by
              apply LinearMap.ext; intro x; ext m
              change (w₁ + w₂) * x m = w₁ * x m + w₂ * x m
              ring
            map_smul' := fun q w => by
              apply LinearMap.ext; intro x; ext m
              change (q * w) * x m = q * (w * x m)
              ring }
        evalAct_equivariant := fun _ h w x => by
          ext m
          change (((d8Eps2 h : ℤ) : ℚ) * w) * x m = ((d8Eps2 h : ℤ) : ℚ) * (w * x m)
          ring
        evalAct_col_compat := fun i w x j m => by
          fin_cases i; fin_cases j; fin_cases m
          rfl }
    AbsGal := H
    galProj := MonoidHom.id H
    TateEV := fun _ => ℂ
    tateERep := fun _ => Representation.trivial ℂ H ℂ
    TateBV := ℂ
    tateBRep := signRep d8Eps2
    tateDecomp :=
      { pIsogeny :=
          { toFun := fun z _ _ => z
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun f => f 0 0
            left_inv := fun _ => rfl
            right_inv := fun f => by ext i k; fin_cases i; fin_cases k; rfl }
        evalAct := fun i =>
          { toFun := fun w => LinearMap.toSpanSingleton ℂ ℂ (hom.homColEquivC i w 0)
            map_add' := fun w₁ w₂ => by
              apply LinearMap.ext; intro z
              simp only [LinearMap.add_apply, map_add, Pi.add_apply, LinearMap.toSpanSingleton_apply,
                smul_eq_mul]
              ring
            map_smul' := fun c w => by
              apply LinearMap.ext; intro z
              simp only [LinearMap.smul_apply, map_smul, Pi.smul_apply,
                LinearMap.toSpanSingleton_apply, RingHom.id_apply, smul_eq_mul]
              ring }
        evalAct_equivariant := fun i h w z => by
          have hcol :
              hom.homColEquivC i (complexifyRep (hom.WRep i) h w) 0 =
                ((d8Eps2 h : ℤ) : ℂ) * hom.homColEquivC i w 0 := by
            induction w using TensorProduct.inductionOn with
            | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, mul_add]
            | tmul c q =>
              change (c * ((((d8Eps2 h : ℤ) : ℚ) * (q : ℚ) : ℚ) : ℂ)) =
                ((d8Eps2 h : ℤ) : ℂ) * (c * ((q : ℚ) : ℂ))
              rw [Rat.cast_mul, Rat.cast_intCast]
              ring
          change z * hom.homColEquivC i (complexifyRep (hom.WRep i) h w) 0 =
            ((d8Eps2 h : ℤ) : ℂ) * (z * hom.homColEquivC i w 0)
          rw [hcol]
          ring
        evalAct_col_compat := fun i w z j m => by
          fin_cases i; fin_cases j; fin_cases m
          simp [LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] }
    ordLB := fun {_} _ _ _ τ =>
      (Module.finrank ℂ
        (Representation.IntertwiningMap
          (Representation.tprod (signRep d8Eps2).dual τ)
          (Representation.trivial ℂ H ℂ)) : ℤ)
    ordLH1 := fun {_ _} _ _ _ _ _ _ U τ =>
      (Module.finrank ℂ
        (Representation.IntertwiningMap
          (Representation.tprod U τ)
          (Representation.trivial ℂ H ℂ)) : ℤ)
    ordLH1_iso_tate := fun {_} _ _ _ τ e => by
      exact_mod_cast (intertwiningEquivOfEquivLeft (tprodEquivLeft e τ)
        (Representation.trivial ℂ H ℂ)).finrank_eq
    ordLH1_directSum_factors := fun {_} _ _ _ τ => by
      rw [Fin.sum_univ_one]
      let eLin :
          ((i : Fin 1) → Module.Dual ℂ (ℂ ⊗[ℚ] hom.WV i) ⊗[ℂ] Module.Dual ℂ ℂ) ≃ₗ[ℂ]
          (Module.Dual ℂ (ℂ ⊗[ℚ] hom.WV 0) ⊗[ℂ] Module.Dual ℂ ℂ) :=
        { toFun := fun f => f 0
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun x _ => x
          left_inv := fun f => by ext i; fin_cases i; rfl
          right_inv := fun _ => rfl }
      let eDS : (directSumRep
          (fun i : Fin 1 => Module.Dual ℂ (ℂ ⊗[ℚ] hom.WV i) ⊗[ℂ] Module.Dual ℂ ℂ)
          (fun i => Representation.tprod
            (Representation.dual ((complexifyRep (hom.WRep i)).comp (MonoidHom.id H)))
            (Representation.trivial ℂ H ℂ).dual)).Equiv
          (Representation.tprod
            (Representation.dual ((complexifyRep (hom.WRep 0)).comp (MonoidHom.id H)))
            (Representation.trivial ℂ H ℂ).dual) :=
        Representation.Equiv.mk eLin (fun _ => by
          apply LinearMap.ext; intro _; rfl)
      exact_mod_cast (intertwiningEquivOfEquivLeft (tprodEquivLeft eDS τ)
        (Representation.trivial ℂ H ℂ)).finrank_eq
    ordLB_eq_H1 := fun {_} _ _ _ _ => rfl
    ordLH1_factor_eq := fun i {_} _ _ _ τ => by
      fin_cases i
      change (Module.finrank ℂ
          (Representation.IntertwiningMap
            (Representation.tprod
              (Representation.tprod (complexifyRep eps2RepQ).dual (Representation.trivial ℂ H ℂ).dual)
              τ)
            (Representation.trivial ℂ H ℂ)) : ℤ) =
        (Module.finrank ℂ
          (Representation.IntertwiningMap
            (Representation.ind H.subtype (Representation.tprod (complexifyRep eps2RepQ).dual τ))
            (complexifyRep (Representation.trivial ℚ D8 (Fin 1 → ℚ)))) : ℤ)
      have hL :
          Module.finrank ℂ
            (Representation.IntertwiningMap
              (Representation.tprod
                (Representation.tprod (complexifyRep eps2RepQ).dual (Representation.trivial ℂ H ℂ).dual)
                τ)
              (Representation.trivial ℂ H ℂ)) =
          Module.finrank ℂ
            (Representation.IntertwiningMap
              (Representation.tprod (complexifyRep eps2RepQ).dual τ)
              (Representation.trivial ℂ H ℂ)) :=
        (intertwiningEquivOfEquivLeft (tprodTrivDualCancel _ τ) _).finrank_eq
      have hR :
          Module.finrank ℂ
            (Representation.IntertwiningMap
              (Representation.ind H.subtype (Representation.tprod (complexifyRep eps2RepQ).dual τ))
              (complexifyRep (Representation.trivial ℚ D8 (Fin 1 → ℚ)))) =
          Module.finrank ℂ
            (Representation.IntertwiningMap
              (Representation.tprod (complexifyRep eps2RepQ).dual τ)
              (Representation.trivial ℂ H ℂ)) := by
        rw [(frobeniusReciprocityEquiv H _ _).finrank_eq]
        exact (intertwiningEquivOfEquivRight _ (complexifyTrivFin1EquivTriv D8)).finrank_eq
      rw [hL, hR]
    ordLB_interm := fun H' =>
      (Module.finrank ℂ
        (Representation.IntertwiningMap
          (Representation.tprod (signRep d8Eps2).dual (Representation.ofMulAction ℂ H (H ⧸ H')))
          (Representation.trivial ℂ H ℂ)) : ℤ)
    rkB_interm := fun H' =>
      Module.finrank ℂ (signEigenspace (complexifyRep eps2RepQFin1) H' 1)
    ordLB_interm_eq := fun _ => rfl
    rkB_interm_eq := fun _ => rfl }

/-! ### Main Theorem: `systems_nonvacuous_proof` -/

/-- Consistency / Joint-Satisfiability Witnesses for all 10 required branches and models. -/
theorem systems_nonvacuous_proof :
    (∃ I : BaseRankInputs,
      (∃ F : I.Field, ∃ E : I.Curve F, I.IsTotallyReal F ∧ ¬ I.HasGeometricCM E ∧ ¬ I.IsModular E ∧ 0 < I.rk E) ∧
      (∃ F : I.Field, ∃ E : I.Curve F, I.IsImagQuadratic F ∧ ¬ I.HasGeometricCM E) ∧
      (∃ F : I.Field, ∃ E : I.Curve F, I.IsTotallyReal F ∧ I.HasGeometricCM E)) ∧
    (∃ S : GaloisBSDSystem D8, 0 < S.rkSubfield d8SubH_mixed) ∧
    (∃ S : GaloisBSDSystem (Multiplicative (ZMod 2 × ZMod 2)),
      (∃ hG, S.s3Case = Section3Case.imagQuadMultiquadratic hG) ∧ 0 < S.rkSubfield ⊤) ∧
    (∃ N : NonnormalOverfieldSystem D8, 0 < N.rkE_K) ∧
    (∃ Q : QuarticD8System, 0 < Q.sys.rkSubfield d8SubH_mixed) ∧
    (∃ T : CMFieldQuadraticTwistSystem D8, 0 < T.rkE_M) ∧
    (∃ C : CMFieldRealJSystem D8, 0 < C.rkE_M) ∧
    (∃ R : CMRemarkSystem D8, 0 < R.rkE_M) ∧
    (∃ A : AbelianVarietyFormsSystem D8 (Fin 1),
      A.hom.mult 0 = 1 ∧ Module.finrank ℚ ((A.sysE 0).MWQ) = 0 ∧ Module.finrank ℚ A.BV = 0 ∧
      A.rkB_interm ⊥ = 0) ∧
    (∃ A : AbelianVarietyFormsSystem D8 (Fin 1),
      0 < A.rkB_interm ⊥ ∧
      ∃ (h : A.H) (x : A.BV),
        A.mwDecomp.pIsogeny (A.bRepQ h x) ≠
          fun i k => (A.sysE i).mwRepQ h.1 (A.mwDecomp.pIsogeny x i k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) BaseRankInputs exercising all 3 predicate branches
    refine ⟨witnessBaseInputs, ?_, ?_, ?_⟩
    · refine ⟨true, (1, false, false), rfl, ?_, ?_, Nat.zero_lt_one⟩
      · change ¬ (false = true); decide
      · change ¬ (false = true ∨ (true = false ∧ false = false)); decide
    · refine ⟨false, (1, false, true), rfl, ?_⟩
      change ¬ (false = true); decide
    · exact ⟨true, (1, true, true), rfl, rfl⟩
  · -- (2) GaloisBSDSystem D8 (Case 1)
    refine ⟨mkWitnessGaloisSystem D8 d8Case 1, ?_⟩
    rw [mkWitnessGaloisSystem_rkSubfield]
    exact Nat.zero_lt_one
  · -- (3) GaloisBSDSystem C_2 × C_2 (Case 2)
    refine ⟨mkWitnessGaloisSystem (Multiplicative (ZMod 2 × ZMod 2))
        (Section3Case.imagQuadMultiquadratic elem2_c2xc2) 1,
      ⟨elem2_c2xc2, rfl⟩, ?_⟩
    rw [mkWitnessGaloisSystem_rkSubfield]
    exact Nat.zero_lt_one
  · -- (4) NonnormalOverfieldSystem D8
    let _ : CommGroup d8SubA :=
      { (inferInstance : Group d8SubA) with
        mul_comm := fun a b => Subtype.ext (d8SubA_comm a.1 a.2 b.1 b.2) }
    refine ⟨{
      B := d8SubA
      instBNormal := d8SubA_normal
      ConjIdx := Unit
      ConjGrp := fun _ => d8SubA
      resHom := fun _ => MonoidHom.id d8SubA
      resHom_joint_faithful := fun b hb => hb ()
      complexConj := { g : D8 | g ∈ d8SubA }
      hConj_sq := fun c hc => d8_quartic_mixed_orbit_decomp_proof.2.2.1 c hc
      hConj_mem := fun _ hc => hc
      hConj_stable := fun g c hc => Subgroup.Normal.conj_mem d8SubA_normal c hc g
      H := d8SubH_mixed
      ordLE_K := 1
      rkE_K := 1
      toSystem := fun hB =>
        ⟨mkWitnessGaloisSystem D8
          (Section3Case.totallyRealAbelian d8SubA hB { g : D8 | g ∈ d8SubA }
            (fun c hc => d8_quartic_mixed_orbit_decomp_proof.2.2.1 c hc)
            (fun _ hc => hc)
            (fun g c hc => Subgroup.Normal.conj_mem d8SubA_normal c hc g)) 1,
          rfl,
          mkWitnessGaloisSystem_ordLSubfield _ 1 d8SubH_mixed,
          mkWitnessGaloisSystem_rkSubfield _ 1 d8SubH_mixed⟩
    }, Nat.zero_lt_one⟩
  · -- (5) QuarticD8System
    let sys := mkWitnessGaloisSystem D8 d8Case 1
    refine ⟨{
      sys := sys
      hA_eq := d8Case_elemSubgroup
      rkQ := sys.baseInputs.rk (sys.twistCurve ⊤ (by simp) 1)
      rkQ_twist2 := sys.baseInputs.rk (sys.twistCurve ⊤ (by simp) d8Eps2)
      rkQ_twistNeg2 := sys.baseInputs.rk (sys.twistCurve ⊤ (by simp) d8EpsNeg2)
      rkR_twistSqrt2 :=
        sys.baseInputs.rk (sys.twistCurve d8SubA
          (by change d8Case.elemSubgroup ≤ d8SubA; rw [d8Case_elemSubgroup]) d8ChiSqrt2)
      rkQ_eq := rfl
      rkQ_twist2_eq := rfl
      rkQ_twistNeg2_eq := rfl
      rkR_twistSqrt2_eq := rfl
    }, ?_⟩
    change 0 < (mkWitnessGaloisSystem D8 d8Case 1).rkSubfield d8SubH_mixed
    rw [mkWitnessGaloisSystem_rkSubfield]
    exact Nat.zero_lt_one
  · -- (6) CMFieldQuadraticTwistSystem D8
    exact ⟨witnessCMQuadTwist, Nat.zero_lt_one⟩
  · -- (7) CMFieldRealJSystem D8
    exact ⟨witnessCMRealJ, Nat.zero_lt_one⟩
  · -- (8) CMRemarkSystem D8
    exact ⟨witnessCMRemark, Nat.zero_lt_one⟩
  · -- (9) AbelianVarietyFormsSystem rank-zero factor
    refine ⟨witnessAVRankZero, rfl, ?_, ?_, rfl⟩
    · exact Module.finrank_fin_fun ℚ
    · exact Module.finrank_fin_fun ℚ
  · -- (10) AbelianVarietyFormsSystem non-H-equivariant quadratic twist with rk > 0
    refine ⟨witnessAVTwist, ?_, ?_⟩
    · change 0 < Module.finrank ℂ (signEigenspace (complexifyRep eps2RepQFin1) ⊥ 1)
      have htop : signEigenspace (complexifyRep eps2RepQFin1) ⊥ 1 = ⊤ := by
        rw [eq_top_iff]
        intro v _ ⟨j, hj⟩
        rw [Subgroup.mem_bot] at hj
        subst hj
        simp
      rw [htop, finrank_top, finrank_complexify_fin]
      exact Nat.zero_lt_one
    · refine ⟨⟨d8Rot, Subgroup.mem_top _⟩, fun _ => (1 : ℚ), ?_⟩
      intro heq
      have h0 := congrFun (congrFun (congrFun heq 0) ⟨0, Nat.zero_lt_one⟩) 0
      have heps : d8Eps2 ⟨d8Rot, Subgroup.mem_top _⟩ = -1 := by decide
      change (((d8Eps2 ⟨d8Rot, Subgroup.mem_top _⟩ : ℤ) : ℚ) * (1 : ℚ)) = (1 : ℚ) at h0
      rw [heps] at h0
      norm_num at h0

end BSDRankTotallyReal
