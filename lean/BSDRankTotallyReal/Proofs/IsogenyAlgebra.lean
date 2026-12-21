-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankTotallyReal.Defs.IsogenyAlgebra
public import BSDRankTotallyReal.Proofs.CyclicPermBasis

@[expose] public section

namespace BSDRankTotallyReal

open scoped BigOperators TensorProduct

/-! ### Corollary 4.2: General Evaluation Isomorphism (Over Any Field `k` and Group `Γ`),
Direct Dualization for Absolute Galois Tate Modules, Rational-Real-Part Closure, and
Tensor-Hom Adjunction -/

/-- General functorial evaluation isomorphism over ANY field `k` and ANY group `Γ` (finite or
infinite, allowing `EV i = 0`, i.e., rank zero, and NOT assuming `pIsogeny` is `Γ`-equivariant). -/
theorem isogeny_evaluation_equiv_general (k : Type) [Field k] {Γ ι : Type} [Group Γ]
    [Fintype ι] [DecidableEq ι]
    {mult : ι → ℕ}
    {WVK : ι → Type} [∀ i, AddCommGroup (WVK i)] [∀ i, Module k (WVK i)]
    {WRepK : ∀ i, Representation k Γ (WVK i)}
    {homColEquivK : ∀ i : ι, WVK i ≃ₗ[k] (Fin (mult i) → k)}
    {EV : ι → Type} [∀ i, AddCommGroup (EV i)] [∀ i, Module k (EV i)]
    {ERep : ∀ i, Representation k Γ (EV i)}
    {BV : Type} [AddCommGroup BV] [Module k BV]
    {BRep : Representation k Γ BV}
    (d : GeneralRealizationDecomp k mult WVK WRepK homColEquivK EV ERep BV BRep) :
    Nonempty ((directSumKRep k (fun i => WVK i ⊗[k] EV i)
      (fun i => Representation.tprod (WRepK i) (ERep i))).Equiv BRep) := by
  let eval_i : ∀ i : ι, (WVK i ⊗[k] EV i) →ₗ[k] BV := fun i =>
    TensorProduct.lift (d.evalAct i)
  let evalMap : (∀ i : ι, WVK i ⊗[k] EV i) →ₗ[k] BV :=
    { toFun := fun v => ∑ i : ι, eval_i i (v i)
      map_add' := fun v w => by simp [Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum] }
  let basisCol : ∀ (i : ι) (m : Fin (mult i)), WVK i := fun i m =>
    (homColEquivK i).symm (Pi.single m (1 : k))
  let invMap : BV →ₗ[k] (∀ i : ι, WVK i ⊗[k] EV i) :=
    { toFun := fun b i => ∑ m : Fin (mult i), basisCol i m ⊗ₜ[k] (d.pIsogeny b i m)
      map_add' := fun b₁ b₂ => by
        ext i; simp only [Pi.add_apply, map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' := fun c b => by
        ext i
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, TensorProduct.tmul_smul,
          Finset.smul_sum] }
  have hright : ∀ b : BV, evalMap (invMap b) = b := by
    intro b
    apply d.pIsogeny.injective
    ext j m
    change d.pIsogeny (∑ i : ι, eval_i i (∑ r : Fin (mult i), basisCol i r ⊗ₜ[k] d.pIsogeny b i r)) j m =
      d.pIsogeny b j m
    simp only [map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp only [eval_i, TensorProduct.lift.tmul]
      rw [Finset.sum_eq_single m]
      · rw [d.evalAct_col_compat j (basisCol j m) (d.pIsogeny b j m) j m]
        simp [basisCol]
      · intro r _ hrm
        rw [d.evalAct_col_compat j (basisCol j r) (d.pIsogeny b j r) j m]
        simp [basisCol, Pi.single_eq_of_ne (Ne.symm hrm)]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    · intro i _ hij
      simp only [eval_i, TensorProduct.lift.tmul]
      refine Finset.sum_eq_zero (fun r _ => ?_)
      rw [d.evalAct_col_compat i (basisCol i r) (d.pIsogeny b i r) j m]
      simp [Ne.symm hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hleft : ∀ v : (∀ i : ι, WVK i ⊗[k] EV i), invMap (evalMap v) = v := by
    intro v
    ext i
    change ∑ m : Fin (mult i), basisCol i m ⊗ₜ[k] d.pIsogeny (∑ j : ι, eval_i j (v j)) i m = v i
    have hsingle : ∀ (j : ι) (t : WVK j ⊗[k] EV j),
        (∑ m : Fin (mult i), basisCol i m ⊗ₜ[k] d.pIsogeny (eval_i j t) i m) =
          if h : j = i then h ▸ t else 0 := by
      intro j t
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ =>
        simp only [map_add, Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib, h₁, h₂]
        split_ifs with h
        · subst h; rfl
        · simp
      | tmul w x =>
        simp only [eval_i, TensorProduct.lift.tmul]
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceDIte]
          have hcompat : ∀ m : Fin (mult j),
              d.pIsogeny (d.evalAct j w x) j m = (homColEquivK j w m) • x := by
            intro m
            simpa using d.evalAct_col_compat j w x j m
          simp_rw [hcompat, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
          congr 1
          apply (homColEquivK j).injective
          ext m
          simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            basisCol, LinearEquiv.apply_symm_apply]
          rw [Finset.sum_eq_single m]
          · rw [Pi.single_eq_same, mul_one]
          · intro r _ hr; rw [Pi.single_eq_of_ne (Ne.symm hr), mul_zero]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        · simp only [hji, ↓reduceDIte]
          refine Finset.sum_eq_zero (fun m _ => ?_)
          rw [d.evalAct_col_compat j w x i m]
          simp [Ne.symm hji]
    simp only [map_sum, Finset.sum_apply, TensorProduct.tmul_sum]
    rw [Finset.sum_comm]
    simp_rw [hsingle]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine ⟨{
    toLinearEquiv := LinearEquiv.ofLinearMap evalMap invMap (LinearMap.ext hright) (LinearMap.ext hleft)
    isIntertwining' := fun γ => by
      apply LinearMap.ext; intro v
      change ∑ i : ι, eval_i i (Representation.tprod (WRepK i) (ERep i) γ (v i)) =
        BRep γ (∑ i : ι, eval_i i (v i))
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      induction v i using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul w x =>
        change d.evalAct i (WRepK i γ w) (ERep i γ x) = BRep γ (d.evalAct i w x)
        exact d.evalAct_equivariant i γ w x
  }⟩

/-- Proof of `isogeny_evaluation_equiv`: Mordell-Weil specialization (`k = ℚ`, `Γ = H`). -/
theorem isogeny_evaluation_equiv_proof {H ι : Type} [Group H] [Fintype ι] [DecidableEq ι]
    {hom : HomSpaceData H ι}
    {EV : ι → Type} [∀ i, AddCommGroup (EV i)] [∀ i, Module ℚ (EV i)]
    [∀ i, FiniteDimensional ℚ (EV i)]
    {ERep : ∀ i, Representation ℚ H (EV i)}
    {BV : Type} [AddCommGroup BV] [Module ℚ BV] [FiniteDimensional ℚ BV]
    {BRep : Representation ℚ H BV}
    (d : RealizationPDecomposition hom EV ERep BV BRep) :
    Nonempty ((directSumQRep (fun i => hom.WV i ⊗[ℚ] EV i)
      (fun i => Representation.tprod (hom.WRep i) (ERep i))).Equiv BRep) :=
  isogeny_evaluation_equiv_general ℚ d

/-- Complexifying an `H`-equivariant `ℚ`-isomorphism gives an `H`-equivariant `ℂ`-isomorphism. -/
noncomputable def complexifyEquiv {H V₁ V₂ : Type} [Group H]
    [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]
    {ρ₁ : Representation ℚ H V₁} {ρ₂ : Representation ℚ H V₂}
    (e : ρ₁.Equiv ρ₂) : (complexifyRep ρ₁).Equiv (complexifyRep ρ₂) where
  toLinearEquiv := LinearEquiv.baseChange ℚ ℂ V₁ V₂ e.toLinearEquiv
  isIntertwining' := fun h => by
    apply LinearMap.ext; intro t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul z v =>
      change z ⊗ₜ[ℚ] (e.toLinearEquiv (ρ₁ h v)) = z ⊗ₜ[ℚ] (ρ₂ h (e.toLinearEquiv v))
      congr 1
      exact congrArg (fun l : V₁ →ₗ[ℚ] V₂ => l v) (e.isIntertwining' h)

/-- Dual of a `Γ`-equivariant `ℂ`-isomorphism `ρ₁ ≃ ρ₂` is a `Γ`-equivariant isomorphism
`ρ₂.dual ≃ ρ₁.dual` (works for ANY group `Γ`, finite or infinite!). -/
noncomputable def dualEquivOfEquiv {Γ V₁ V₂ : Type} [Group Γ]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ Γ V₁} {ρ₂ : Representation ℂ Γ V₂}
    (e : ρ₁.Equiv ρ₂) : ρ₂.dual.Equiv ρ₁.dual where
  toLinearEquiv := e.toLinearEquiv.dualMap
  isIntertwining' := fun γ => by
    apply LinearMap.ext; intro φ
    apply LinearMap.ext; intro v
    change φ (ρ₂ γ⁻¹ (e.toLinearEquiv v)) = φ (e.toLinearEquiv (ρ₁ γ⁻¹ v))
    congr 1
    exact (congrArg (fun l : V₁ →ₗ[ℂ] V₂ => l v) (e.isIntertwining' γ⁻¹)).symm

/-- Canonical `Γ`-equivariant dual-of-direct-sum isomorphism
`(directSumRep V ρ).dual ≃_Γ directSumRep (fun i => Module.Dual ℂ (V i)) (fun i => (ρ i).dual)`
for any group `Γ` (finite or infinite) and finite index `ι`. -/
noncomputable def dualDirectSumEquiv {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]
    (V : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ Γ (V i)) :
    (directSumRep V ρ).dual.Equiv
      (directSumRep (fun i => Module.Dual ℂ (V i)) (fun i => (ρ i).dual)) where
  toLinearEquiv :=
    { toFun := fun φ i => φ.comp (LinearMap.single ℂ V i)
      invFun := fun ψ =>
        { toFun := fun v => ∑ i : ι, ψ i (v i)
          map_add' := fun v w => by simp [Finset.sum_add_distrib]
          map_smul' := fun c v => by simp [Finset.mul_sum] }
      left_inv := fun φ => by
        apply LinearMap.ext; intro v
        have hv : v = ∑ i : ι, LinearMap.single ℂ V i (v i) := by
          ext j; simp [LinearMap.single_apply]
        conv_rhs => rw [hv]
        rw [map_sum]
        rfl
      right_inv := fun ψ => by
        ext i x
        change ∑ j : ι, ψ j (LinearMap.single ℂ V i x j) = ψ i x
        rw [Finset.sum_eq_single i]
        · simp [LinearMap.single_apply]
        · intro j _ hji; simp [LinearMap.single_apply, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      map_add' := fun _ _ => by ext i x; rfl
      map_smul' := fun _ _ => by ext i x; rfl }
  isIntertwining' := fun γ => by
    apply LinearMap.ext; intro φ
    ext i x
    change φ (directSumRep V ρ γ⁻¹ (LinearMap.single ℂ V i x)) =
      φ (LinearMap.single ℂ V i (ρ i γ⁻¹ x))
    congr 1
    ext j
    by_cases hji : j = i
    · subst hji; simp [directSumRep, LinearMap.single_apply]
    · simp [directSumRep, LinearMap.single_apply, hji]

/-- Canonical `Γ`-equivariant dual-of-tensor-product isomorphism
`(A^∨ ⊗_ℂ B^∨) ≃_Γ (A ⊗_ℂ B)^∨` for finite-dimensional `ℂ`-representations of ANY group `Γ`
(finite or infinite!). -/
noncomputable def dualTensorEquiv {Γ A B : Type} [Group Γ]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    (ρA : Representation ℂ Γ A) (ρB : Representation ℂ Γ B) :
    (Representation.tprod ρA.dual ρB.dual).Equiv (Representation.tprod ρA ρB).dual where
  toLinearEquiv := TensorProduct.dualDistribEquiv ℂ A B
  isIntertwining' := fun γ => by
    apply LinearMap.ext; intro t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul φ ψ =>
      apply LinearMap.ext; intro u
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
      | tmul a b =>
        simp [Representation.tprod_apply, Representation.dual_apply,
          TensorProduct.dualDistribEquiv, Module.Dual.transpose_apply, mul_comm]

/-- Direct dualization of `tateDecomp` for ANY absolute Galois group `Γ = AbsGal` (finite or
infinite, NOT using finite-group character theory!):
`TBRep.dual ≃_Γ ⨁_i (((complexifyRep (hom.WRep i)).comp galProj).dual ⊗_ℂ (TERep i).dual)`. -/
theorem dual_tate_equiv_directSum {H Γ ι : Type} [Group H] [Group Γ] [Fintype ι] [DecidableEq ι]
    {hom : HomSpaceData H ι} {galProj : Γ →* H}
    {TEV : ι → Type} [∀ i, AddCommGroup (TEV i)] [∀ i, Module ℂ (TEV i)]
    [∀ i, FiniteDimensional ℂ (TEV i)]
    {TERep : ∀ i, Representation ℂ Γ (TEV i)}
    {TBV : Type} [AddCommGroup TBV] [Module ℂ TBV] [FiniteDimensional ℂ TBV]
    {TBRep : Representation ℂ Γ TBV}
    (d : TateRealizationDecomp hom galProj TEV TERep TBV TBRep) :
    Nonempty (TBRep.dual.Equiv
      (directSumRep
        (fun i => Module.Dual ℂ (ℂ ⊗[ℚ] hom.WV i) ⊗[ℂ] Module.Dual ℂ (TEV i))
        (fun i => Representation.tprod
          (Representation.dual ((complexifyRep (hom.WRep i)).comp galProj))
          (TERep i).dual))) := by
  obtain ⟨eEval⟩ := isogeny_evaluation_equiv_general ℂ d
  let e1 := dualEquivOfEquiv eEval
  let e2 := dualDirectSumEquiv (fun i => (ℂ ⊗[ℚ] hom.WV i) ⊗[ℂ] TEV i)
    (fun i => Representation.tprod ((complexifyRep (hom.WRep i)).comp galProj) (TERep i))
  let e3 : (directSumRep
      (fun i => Module.Dual ℂ ((ℂ ⊗[ℚ] hom.WV i) ⊗[ℂ] TEV i))
      (fun i => (Representation.tprod ((complexifyRep (hom.WRep i)).comp galProj) (TERep i)).dual)).Equiv
      (directSumRep
        (fun i => Module.Dual ℂ (ℂ ⊗[ℚ] hom.WV i) ⊗[ℂ] Module.Dual ℂ (TEV i))
        (fun i => Representation.tprod
          (Representation.dual ((complexifyRep (hom.WRep i)).comp galProj))
          (TERep i).dual)) :=
    { toLinearEquiv := LinearEquiv.piCongrRight (fun i =>
        (dualTensorEquiv ((complexifyRep (hom.WRep i)).comp galProj) (TERep i)).symm.toLinearEquiv)
      isIntertwining' := fun γ => by
        apply LinearMap.ext; intro v
        ext i
        exact congrArg (fun l => l (v i))
          ((dualTensorEquiv ((complexifyRep (hom.WRep i)).comp galProj) (TERep i)).symm.isIntertwining' γ) }
  exact ⟨e1.trans (e2.trans e3)⟩

/-- Proof of `rat_dual_tensor_rat_real_part`: tensoring a rational-real-part character `τ`
with `(complexifyRep WRep).dual` preserves rational real part. -/
theorem rat_dual_tensor_rat_real_part_proof {H WV W : Type} [Group H] [Fintype H]
    [AddCommGroup WV] [Module ℚ WV] [FiniteDimensional ℚ WV]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (WRep : Representation ℚ H WV) (τ : Representation ℂ H W)
    (hτ : HasRationalRealPartChar τ) :
    HasRationalRealPartChar (Representation.tprod (complexifyRep WRep).dual τ) := by
  intro h
  obtain ⟨q, hq⟩ := hτ h
  refine ⟨WRep.character h⁻¹ * q, ?_⟩
  have hchar : (Representation.tprod (complexifyRep WRep).dual τ).character h =
      ((WRep.character h⁻¹ : ℚ) : ℂ) * τ.character h := by
    rw [Representation.char_tensor, Pi.mul_apply, Representation.char_dual,
      complexifyRep_character_eq]
  rw [hchar, Complex.mul_re]
  have hreal_re : (((WRep.character h⁻¹ : ℚ) : ℂ)).re = (WRep.character h⁻¹ : ℝ) := by simp
  have hreal_im : (((WRep.character h⁻¹ : ℚ) : ℂ)).im = 0 := by simp
  rw [hreal_re, hreal_im, hq]
  simp

/-- Proof of `tensor_hom_multiplicity_sum`:
`dim_ℂ Hom_H(τ, (⨁_i W_i ⊗_ℚ E_i)_ℂ) = ∑_i dim_ℂ Hom_H(W_{i,ℂ}^∨ ⊗_ℂ τ, E_{i,ℂ})`.
Proved cleanly via character inner products (`card_inv_mul_sum_char_mul_char_eq_finrank`). -/
theorem tensor_hom_multiplicity_sum_proof {H ι W : Type} [Group H] [Fintype H] [Fintype ι]
    {WV EV : ι → Type}
    [∀ i, AddCommGroup (WV i)] [∀ i, Module ℚ (WV i)] [∀ i, FiniteDimensional ℚ (WV i)]
    [∀ i, AddCommGroup (EV i)] [∀ i, Module ℚ (EV i)] [∀ i, FiniteDimensional ℚ (EV i)]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (WRep : ∀ i, Representation ℚ H (WV i))
    (ERep : ∀ i, Representation ℚ H (EV i))
    (τ : Representation ℂ H W) :
    Module.finrank ℂ
      (Representation.IntertwiningMap τ
        (complexifyRep (directSumQRep (fun i => WV i ⊗[ℚ] EV i)
          (fun i => Representation.tprod (WRep i) (ERep i))))) =
    ∑ i : ι,
      Module.finrank ℂ
        (Representation.IntertwiningMap
          (Representation.tprod (complexifyRep (WRep i)).dual τ)
          (complexifyRep (ERep i))) := by
  classical
  have : Invertible (Nat.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne')
  have hchar_sum : ∀ h : H,
      (complexifyRep (directSumQRep (fun i => WV i ⊗[ℚ] EV i)
        (fun i => Representation.tprod (WRep i) (ERep i)))).character h =
      ∑ i : ι, (complexifyRep (WRep i)).character h * (complexifyRep (ERep i)).character h := by
    intro h
    rw [complexifyRep_character_eq]
    let bT : ∀ i, Module.Basis (Fin (Module.finrank ℚ (WV i ⊗[ℚ] EV i))) ℚ (WV i ⊗[ℚ] EV i) :=
      fun i => Module.finBasis ℚ (WV i ⊗[ℚ] EV i)
    let bPi : Module.Basis (Σ i : ι, Fin (Module.finrank ℚ (WV i ⊗[ℚ] EV i))) ℚ
        (∀ i, WV i ⊗[ℚ] EV i) := Pi.basis (fun i => bT i)
    have htrQ : (directSumQRep (fun i => WV i ⊗[ℚ] EV i)
        (fun i => Representation.tprod (WRep i) (ERep i))).character h =
        ∑ i : ι, (Representation.tprod (WRep i) (ERep i)).character h := by
      change LinearMap.trace ℚ _ _ = ∑ i : ι, LinearMap.trace ℚ _ _
      rw [LinearMap.trace_eq_matrix_trace ℚ bPi, Matrix.trace]
      simp only [Matrix.diag_apply, Fintype.sum_sigma]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [LinearMap.trace_eq_matrix_trace ℚ (bT i), Matrix.trace]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [LinearMap.toMatrix_apply, bPi, Pi.basis_apply, directSumKRep]
    rw [htrQ, Rat.cast_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Representation.char_tensor, Pi.mul_apply, Rat.cast_mul,
      complexifyRep_character_eq, complexifyRep_character_eq]
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_sum]
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank τ]
  simp_rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [hchar_sum h, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Representation.char_tensor, Pi.mul_apply, Representation.char_dual, inv_inv]
  ring

end BSDRankTotallyReal
