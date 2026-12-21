-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankTotallyReal.Defs.BSDInterfaces
public import BSDRankTotallyReal.Proofs.CyclicPermBasis
public import BSDRankTotallyReal.Proofs.SignOrbits
public import BSDRankTotallyReal.Proofs.GroupReductions
public import BSDRankTotallyReal.Proofs.QuarticD8
public import BSDRankTotallyReal.Proofs.IsogenyAlgebra

@[expose] public section

namespace BSDRankTotallyReal

open scoped BigOperators TensorProduct

/-! ### Common Additive Representation Transfer via Lemma 2.1 & Character Rigidity -/

/-- `k`-fold direct sum of a complex representation `ρ`. -/
private def repPow {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    (k : ℕ) (ρ : Representation ℂ G W) : Representation ℂ G (Fin k → W) :=
  directSumRep (fun _ : Fin k => W) (fun _ => ρ)

/-- Any isomorphism-invariant, binary-direct-sum-additive `ℤ`-valued invariant `val` on
finite-dimensional complex representations of `G` satisfies `val 0 = 0`. -/
private lemma val_zero_of_subsingleton {G W : Type} [Group G]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Subsingleton W]
    (val : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Representation ℂ G V → ℤ)
    (h_iso : ∀ {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
      [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
      {σ₁ : Representation ℂ G V₁} {σ₂ : Representation ℂ G V₂},
      σ₁.Equiv σ₂ → val σ₁ = val σ₂)
    (h_prod : ∀ {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
      [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
      (σ₁ : Representation ℂ G V₁) (σ₂ : Representation ℂ G V₂),
      val (prodRep σ₁ σ₂) = val σ₁ + val σ₂)
    (ρ : Representation ℂ G W) : val ρ = 0 := by
  let e : ρ.Equiv (prodRep ρ ρ) :=
    { toLinearEquiv :=
        { toFun := fun w => (w, w)
          invFun := fun p => p.1
          left_inv := fun _ => rfl
          right_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      isIntertwining' := fun _ => by apply LinearMap.ext; intro _; exact Subsingleton.elim _ _ }
  have h1 : val ρ = val ρ + val ρ := (h_iso e).trans (h_prod ρ ρ)
  omega

/-- `val (directSumRep V ρ) = ∑ k : Fin n, val (ρ k)` proved by induction on `n`. -/
private lemma val_directSum_fin {G : Type} [Group G]
    (val : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Representation ℂ G V → ℤ)
    (h_iso : ∀ {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
      [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
      {σ₁ : Representation ℂ G V₁} {σ₂ : Representation ℂ G V₂},
      σ₁.Equiv σ₂ → val σ₁ = val σ₂)
    (h_prod : ∀ {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
      [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
      (σ₁ : Representation ℂ G V₁) (σ₂ : Representation ℂ G V₂),
      val (prodRep σ₁ σ₂) = val σ₁ + val σ₂)
    (n : ℕ) (V' : Fin n → Type) [∀ k, AddCommGroup (V' k)] [∀ k, Module ℂ (V' k)]
    [∀ k, FiniteDimensional ℂ (V' k)]
    (ρ' : ∀ k, Representation ℂ G (V' k)) :
    val (directSumRep V' ρ') = ∑ k : Fin n, val (ρ' k) := by
  induction n with
  | zero =>
    have : Subsingleton (∀ k : Fin 0, V' k) := inferInstance
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact val_zero_of_subsingleton val h_iso h_prod _
  | succ m ih =>
    let eSplit : (directSumRep V' ρ').Equiv
        (prodRep (ρ' 0) (directSumRep (fun k : Fin m => V' k.succ) (fun k => ρ' k.succ))) :=
      { toLinearEquiv :=
          { toFun := fun f => (f 0, fun k => f k.succ)
            invFun := fun p => Fin.cases p.1 p.2
            left_inv := fun f => by ext k; cases k using Fin.cases <;> rfl
            right_inv := fun ⟨a, b⟩ => Prod.ext rfl (by ext k; rfl)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        isIntertwining' := fun _ => by apply LinearMap.ext; intro _; rfl }
    rw [h_iso eSplit, h_prod, ih (fun k => V' k.succ) (fun k => ρ' k.succ), Fin.sum_univ_succ]

/-- `val (directSumRep V ρ) = ∑ i, val (ρ i)` for any finite index `ι`. -/
private lemma val_directSum {G ι : Type} [Group G] [Fintype ι]
    (val : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Representation ℂ G V → ℤ)
    (h_iso : ∀ {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
      [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
      {σ₁ : Representation ℂ G V₁} {σ₂ : Representation ℂ G V₂},
      σ₁.Equiv σ₂ → val σ₁ = val σ₂)
    (h_prod : ∀ {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
      [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
      (σ₁ : Representation ℂ G V₁) (σ₂ : Representation ℂ G V₂),
      val (prodRep σ₁ σ₂) = val σ₁ + val σ₂)
    (V : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) :
    val (directSumRep V ρ) = ∑ i : ι, val (ρ i) := by
  let eFin := Fintype.equivFin ι
  let V' : Fin (Fintype.card ι) → Type := fun k => V (eFin.symm k)
  let ρ' : ∀ k, Representation ℂ G (V' k) := fun k => ρ (eFin.symm k)
  let eIdx : (directSumRep V ρ).Equiv (directSumRep V' ρ') :=
    { toLinearEquiv := LinearEquiv.piCongrLeft' ℂ V eFin
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro f; ext k
        change ρ (eFin.symm k) g (f (eFin.symm k)) = ρ (eFin.symm k) g (f (eFin.symm k))
        rfl }
  rw [h_iso eIdx, val_directSum_fin val h_iso h_prod]
  exact Fintype.sum_equiv eFin.symm (fun k => val (ρ' k)) (fun i => val (ρ i)) (fun _ => rfl)

/-- `val (repPow k ρ) = (k : ℤ) * val ρ`. -/
private lemma val_repPow {G W : Type} [Group G]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (val : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Representation ℂ G V → ℤ)
    (h_iso : ∀ {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
      [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
      {σ₁ : Representation ℂ G V₁} {σ₂ : Representation ℂ G V₂},
      σ₁.Equiv σ₂ → val σ₁ = val σ₂)
    (h_prod : ∀ {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
      [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
      (σ₁ : Representation ℂ G V₁) (σ₂ : Representation ℂ G V₂),
      val (prodRep σ₁ σ₂) = val σ₁ + val σ₂)
    (k : ℕ) (ρ : Representation ℂ G W) :
    val (repPow k ρ) = (k : ℤ) * val ρ := by
  unfold repPow
  rw [val_directSum val h_iso h_prod]
  simp [Finset.sum_const]

/-- Core integral-relation transfer proved from Lemma 2.1 + Character Rigidity (`equiv_of_character_eq`):
whenever `(n : ℂ) * ρ.character g = ∑_c (a c : ℂ) * permChar C_c g` for all `g : G`, EVERY
isomorphism-invariant, direct-sum-additive `ℤ`-valued function `val` on `Rep ℂ G` satisfies
`(n : ℤ) * val ρ = ∑_c a c * val (ofMulAction ℂ G (G ⧸ C_c))`! -/
private lemma val_transfer_of_char_rel {G W : Type} [Group G] [Fintype G]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (val : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Representation ℂ G V → ℤ)
    (h_iso : ∀ {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
      [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
      {σ₁ : Representation ℂ G V₁} {σ₂ : Representation ℂ G V₂},
      σ₁.Equiv σ₂ → val σ₁ = val σ₂)
    (h_prod : ∀ {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
      [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
      (σ₁ : Representation ℂ G V₁) (σ₂ : Representation ℂ G V₂),
      val (prodRep σ₁ σ₂) = val σ₁ + val σ₂)
    (ρ : Representation ℂ G W) (n : ℕ) (a : CycConjClass G → ℤ)
    (hrel : ∀ g : G, (n : ℂ) * ρ.character g =
      ∑ c : CycConjClass G, (a c : ℂ) * (permChar (cycClassRep c).1 g : ℂ)) :
    (n : ℤ) * val ρ =
      ∑ c : CycConjClass G, a c * val (Representation.ofMulAction ℂ G (G ⧸ (cycClassRep c).1)) := by
  classical
  let pos : CycConjClass G → ℕ := fun c => (a c).toNat
  let neg : CycConjClass G → ℕ := fun c => (-a c).toNat
  have hsplit : ∀ c : CycConjClass G, (pos c : ℤ) - (neg c : ℤ) = a c := fun c => by
    simp only [pos, neg]
    omega
  let lhsRep := prodRep (repPow n ρ)
    (directSumRep (fun c : CycConjClass G => Fin (neg c) → MonoidAlgebra ℂ (G ⧸ (cycClassRep c).1))
      (fun c => repPow (neg c) (Representation.ofMulAction ℂ G (G ⧸ (cycClassRep c).1))))
  let rhsRep :=
    directSumRep (fun c : CycConjClass G => Fin (pos c) → MonoidAlgebra ℂ (G ⧸ (cycClassRep c).1))
      (fun c => repPow (pos c) (Representation.ofMulAction ℂ G (G ⧸ (cycClassRep c).1)))
  have hchar_eq : lhsRep.character = rhsRep.character := by
    funext g
    simp only [lhsRep, rhsRep, prodRep_character, directSumRep_character, repPow,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ofMulAction_character_eq_permChar]
    rw [hrel g, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have hc : (a c : ℂ) + (neg c : ℂ) = (pos c : ℂ) := by
      have h1 : a c + (neg c : ℤ) = (pos c : ℤ) := by linarith [hsplit c]
      exact_mod_cast h1
    rw [← add_mul, hc]
  obtain ⟨e⟩ := equiv_of_character_eq_proof lhsRep rhsRep hchar_eq
  have hval := h_iso e
  simp only [lhsRep, rhsRep, h_prod, val_directSum val h_iso h_prod,
    val_repPow val h_iso h_prod] at hval
  have hdiff : (n : ℤ) * val ρ =
      ∑ c : CycConjClass G, ((pos c : ℤ) - (neg c : ℤ)) *
        val (Representation.ofMulAction ℂ G (G ⧸ (cycClassRep c).1)) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith
  rw [hdiff]
  refine Finset.sum_congr rfl (fun c _ => by rw [hsplit c])

/-- Algebraic multiplicity `m(ρ) = (Module.finrank ℂ (IntertwiningMap ρ V) : ℤ)` is
isomorphism-invariant and direct-sum-additive. -/
private lemma mult_iso {G V V₁ V₂ : Type} [Group G]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρV : Representation ℂ G V}
    {σ₁ : Representation ℂ G V₁} {σ₂ : Representation ℂ G V₂}
    (e : σ₁.Equiv σ₂) :
    (Module.finrank ℂ (Representation.IntertwiningMap σ₁ ρV) : ℤ) =
      (Module.finrank ℂ (Representation.IntertwiningMap σ₂ ρV) : ℤ) := by
  congr 1
  refine LinearEquiv.finrank_eq
    { toFun := fun f =>
        { toLinearMap := f.toLinearMap.comp e.symm.toLinearEquiv.toLinearMap
          isIntertwining' := fun g => by
            apply LinearMap.ext; intro v₂
            have h1 := congrArg (fun l => l v₂) (e.symm.isIntertwining' g)
            have h2 := congrArg (fun l => l (e.symm.toLinearEquiv v₂)) (f.isIntertwining' g)
            change f (e.symm.toLinearEquiv (σ₂ g v₂)) = ρV g (f (e.symm.toLinearEquiv v₂))
            rw [show e.symm.toLinearEquiv (σ₂ g v₂) = σ₁ g (e.symm.toLinearEquiv v₂) from h1]
            exact h2 }
      invFun := fun f =>
        { toLinearMap := f.toLinearMap.comp e.toLinearEquiv.toLinearMap
          isIntertwining' := fun g => by
            apply LinearMap.ext; intro v₁
            have h1 := congrArg (fun l => l v₁) (e.isIntertwining' g)
            have h2 := congrArg (fun l => l (e.toLinearEquiv v₁)) (f.isIntertwining' g)
            change f (e.toLinearEquiv (σ₁ g v₁)) = ρV g (f (e.toLinearEquiv v₁))
            rw [show e.toLinearEquiv (σ₁ g v₁) = σ₂ g (e.toLinearEquiv v₁) from h1]
            exact h2 }
      left_inv := fun f => by
        apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v₁; simp
      right_inv := fun f => by
        apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v₂; simp
      map_add' := fun _ _ => by
        apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v₂; rfl
      map_smul' := fun _ _ => by
        apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v₂; rfl }

private lemma mult_prod {G V V₁ V₂ : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    {ρV : Representation ℂ G V}
    (σ₁ : Representation ℂ G V₁) (σ₂ : Representation ℂ G V₂) :
    (Module.finrank ℂ (Representation.IntertwiningMap (prodRep σ₁ σ₂) ρV) : ℤ) =
      (Module.finrank ℂ (Representation.IntertwiningMap σ₁ ρV) : ℤ) +
      (Module.finrank ℂ (Representation.IntertwiningMap σ₂ ρV) : ℤ) := by
  have heq : Module.finrank ℂ (Representation.IntertwiningMap (prodRep σ₁ σ₂) ρV) =
      Module.finrank ℂ (Representation.IntertwiningMap σ₁ ρV × Representation.IntertwiningMap σ₂ ρV) :=
    LinearEquiv.finrank_eq
      { toFun := fun f =>
          ({ toLinearMap := f.toLinearMap.comp (LinearMap.inl ℂ V₁ V₂)
             isIntertwining' := fun g => by
               apply LinearMap.ext; intro v₁
               simpa [prodRep] using congrArg (fun l => l (v₁, 0)) (f.isIntertwining' g) },
           { toLinearMap := f.toLinearMap.comp (LinearMap.inr ℂ V₁ V₂)
             isIntertwining' := fun g => by
               apply LinearMap.ext; intro v₂
               simpa [prodRep] using congrArg (fun l => l (0, v₂)) (f.isIntertwining' g) })
        invFun := fun p =>
          { toLinearMap := LinearMap.coprod p.1.toLinearMap p.2.toLinearMap
            isIntertwining' := fun g => by
              apply LinearMap.ext; intro ⟨v₁, v₂⟩
              change p.1 (σ₁ g v₁) + p.2 (σ₂ g v₂) = ρV g (p.1 v₁ + p.2 v₂)
              rw [map_add]
              congr 1
              · exact congrArg (fun l => l v₁) (p.1.isIntertwining' g)
              · exact congrArg (fun l => l v₂) (p.2.isIntertwining' g) }
        left_inv := fun f => by
          apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro ⟨v₁, v₂⟩
          change f (v₁, 0) + f (0, v₂) = f (v₁, v₂)
          rw [← map_add]; congr 1; ext <;> simp
        right_inv := fun ⟨f₁, f₂⟩ => Prod.ext
          (by apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v₁; simp)
          (by apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v₂; simp)
        map_add' := fun _ _ => Prod.ext
          (by apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro _; rfl)
          (by apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro _; rfl)
        map_smul' := fun _ _ => Prod.ext
          (by apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro _; rfl)
          (by apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro _; rfl) }
  rw [heq, Module.finrank_prod, Nat.cast_add]

/-- Dimension of `IntertwiningMap (ofMulAction ℂ G (G ⧸ H)) ρ` equals `dim (signEigenspace ρ H 1)`. -/
private lemma finrank_intertwining_ofMulAction {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (H : Subgroup G) :
    Module.finrank ℂ (Representation.IntertwiningMap (Representation.ofMulAction ℂ G (G ⧸ H)) ρ) =
      Module.finrank ℂ (signEigenspace ρ H 1) := by
  have h1 := mult_iso (ρV := ρ) (ofMulActionEquivIndTrivial H)
  have h2 : Module.finrank ℂ (Representation.IntertwiningMap (Representation.ofMulAction ℂ G (G ⧸ H)) ρ) =
      Module.finrank ℂ (Representation.IntertwiningMap (Representation.ind H.subtype (signRep (1 : H →* ℤˣ))) ρ) :=
    Int.ofNat.inj h1
  rw [h2, finrank_intertwining_ind_sign]

/-! ### Proposition 2.2 (`prop:base`) -/

/-- Proof of Proposition 2.2 (`base_bsd_rank_eq`): derives BOTH cyclic descent transfers from
Lemma 2.1 + Character Rigidity + `ordLRep_iso`/`ordLRep_prod` + Frobenius reciprocity! -/
theorem base_bsd_rank_eq_proof (I : BaseRankInputs) {F : I.Field} (E : I.Curve F)
    (hF : I.IsTotallyReal F ∨ I.IsImagQuadratic F) :
    I.ordL E = (I.rk E : ℤ) := by
  by_cases hCM : I.HasGeometricCM E
  · exact I.chandler_cm E hF hCM
  · rcases hF with hTR | hIQ
    · obtain ⟨R⟩ := I.goel_pm_realization E hTR hCM
      have htriv_rat : HasRationalChar (Representation.trivial ℂ R.G ℂ) := by
        intro g; refine ⟨1, ?_⟩
        rw [Representation.character]
        simp [Representation.trivial]
      obtain ⟨n, a, hn_pos, hrel⟩ :=
        rational_char_int_linear_comb_perm_proof (Representation.trivial ℂ R.G ℂ) htriv_rat
      -- Transfer 1: analytic order n * ordL E = ∑_c a c * ordL (baseChange c)
      have hord_trans := val_transfer_of_char_rel
        (fun {_} _ _ _ ρ => R.ordLRep ρ)
        (fun {_ _} _ _ _ _ _ _ {_ _} e => R.ordLRep_iso e)
        (fun {_ _} _ _ _ _ _ _ σ₁ σ₂ => R.ordLRep_prod σ₁ σ₂)
        (Representation.trivial ℂ R.G ℂ) n a hrel
      rw [← R.ordL_base_eq] at hord_trans
      -- Transfer 2: algebraic rank n * rk E = ∑_c a c * rk (baseChange c)
      have hrk_trans := val_transfer_of_char_rel
        (fun {_} _ _ _ ρ => (Module.finrank ℂ (Representation.IntertwiningMap ρ (complexifyRep R.mwRepQ)) : ℤ))
        (fun {_ _} _ _ _ _ _ _ {_ _} e => mult_iso e)
        (fun {_ _} _ _ _ _ _ _ σ₁ σ₂ => mult_prod σ₁ σ₂)
        (Representation.trivial ℂ R.G ℂ) n a hrel
      -- Identify trivial rep multiplicity with signEigenspace ⊤ 1 = rk E
      have htriv_equiv : (Representation.trivial ℂ R.G ℂ).Equiv
          (Representation.ind (⊤ : Subgroup R.G).subtype (signRep (1 : (⊤ : Subgroup R.G) →* ℤˣ))) := by
        -- Compare via characters (both equal 1 everywhere)
        apply Classical.choice
        apply equiv_of_character_eq_proof
        funext g
        have h1 : (Representation.trivial ℂ R.G ℂ).character g = 1 := by
          change LinearMap.trace ℂ ℂ LinearMap.id = 1; simp
        have h2 := congrFun (Representation.char_iso (ofMulActionEquivIndTrivial (⊤ : Subgroup R.G))) g
        rw [ofMulAction_character_eq_permChar] at h2
        rw [h1, ← h2]
        unfold permChar
        have hsub_top : ∀ q : R.G ⧸ (⊤ : Subgroup R.G), q = ((1 : R.G) : R.G ⧸ ⊤) := by
          intro q
          induction q using QuotientGroup.induction_on with
          | H x => exact QuotientGroup.eq.mpr trivial
        have hcard : Nat.card { q : R.G ⧸ (⊤ : Subgroup R.G) // g • q = q } = 1 := by
          have : Unique { q : R.G ⧸ (⊤ : Subgroup R.G) // g • q = q } :=
            { default := ⟨((1 : R.G) : R.G ⧸ ⊤), (hsub_top _).trans rfl⟩
              uniq := fun ⟨q, _⟩ => Subtype.ext (hsub_top q) }
          exact Nat.card_unique
        simp [hcard]
      have hbase_rk : (Module.finrank ℂ (Representation.IntertwiningMap (Representation.trivial ℂ R.G ℂ)
            (complexifyRep R.mwRepQ)) : ℤ) = (I.rk E : ℤ) := by
        rw [mult_iso htriv_equiv, finrank_intertwining_ind_sign, R.rk_base_eq]
      rw [hbase_rk] at hrk_trans
      have hsum_eq : (n : ℤ) * I.ordL E = (n : ℤ) * (I.rk E : ℤ) := by
        rw [hord_trans, hrk_trans]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        congr 1
        rw [← R.ordL_cyc_eq c, finrank_intertwining_ofMulAction, ← R.rk_cyc_eq c]
        exact I.chandler_modular (R.baseChange c) (Or.inl (R.fixedField_totallyReal c))
          (R.baseChange_modular c)
      have hn_ne : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      exact mul_left_cancel₀ hn_ne hsum_eq
    · exact I.chandler_modular E (Or.inr hIQ) (I.oai030_modular E hIQ hCM)

/-! ### Theorem 1.1 (`thm:main`) & Equation `(5)` (`eq:orbitformula`) -/

/-- Helper: for any `J ≥ S.s3Case.elemSubgroup`, `S.subFieldAboveA J hJ` satisfies
`IsTotallyReal ∨ IsImagQuadratic` (deduced via `complexConj_subset_elemSubgroup` in Case (1)
and `J = ⊤` in Case (2)!). -/
private lemma subFieldAboveA_valid_or_aux {G : Type} [Group G]
    (I : BaseRankInputs) (c : Section3Case G)
    (subField : ∀ J : Subgroup G, c.elemSubgroup ≤ J → I.Field)
    (hcrit : c.FixedFieldCriterion I subField)
    (J : Subgroup G) (hJ : c.elemSubgroup ≤ J) :
    I.IsTotallyReal (subField J hJ) ∨ I.IsImagQuadratic (subField J hJ) := by
  cases c with
  | totallyRealAbelian B₀ hB₀ complexConj hsq hmem hstab =>
    left
    apply hcrit J hJ
    intro σ hσ
    exact hJ (Section3Case.complexConj_subset_elemSubgroup hσ)
  | imagQuadMultiquadratic hG =>
    right
    exact hcrit J hJ (top_le_iff.mp hJ)

private lemma subFieldAboveA_valid_or {G : Type} [Group G] [Fintype G]
    (S : GaloisBSDSystem G) (J : Subgroup G) (hJ : S.s3Case.elemSubgroup ≤ J) :
    S.baseInputs.IsTotallyReal (S.subFieldAboveA J hJ) ∨
    S.baseInputs.IsImagQuadratic (S.subFieldAboveA J hJ) :=
  subFieldAboveA_valid_or_aux S.baseInputs S.s3Case S.subFieldAboveA S.subFieldAboveA_criterion J hJ

/-- Proof of Theorem 1.1 (Untwisted Rank Equality) & Equation `(5)` (`eq:orbitformula`). -/
theorem main_orbit_sum_and_untwisted_rank_proof {G : Type} [Group G] [Fintype G]
    (S : GaloisBSDSystem G) (H : Subgroup G) :
    S.ordLSubfield H = (S.rkSubfield H : ℤ) ∧
    S.rkSubfield H =
      ∑ o : SignOrbitClass S.s3Case.elemSubgroup H,
        S.baseInputs.rk
          (S.twistCurve
            (signOrbitSubgroup S.s3Case.elemSubgroup H (signOrbitRep o))
            le_sup_left
            (signCharExt S.s3Case.elemSubgroup H (signOrbitRep o))) := by
  obtain ⟨e⟩ := sign_orbit_perm_iso_proof S.s3Case.elemSubgroup H S.s3Case.elemSubgroup_elemAbelianTwo
  let : Module ℂ (∀ o : SignOrbitClass S.s3Case.elemSubgroup H,
      Representation.IndV
        (signOrbitSubgroup S.s3Case.elemSubgroup H (signOrbitRep o)).subtype
        (signRep (signCharExt S.s3Case.elemSubgroup H (signOrbitRep o)))) :=
    Pi.module _ _ ℂ
  have hmult_e :
      (Module.finrank ℂ (Representation.IntertwiningMap
        (Representation.ofMulAction ℂ G (G ⧸ H)) (complexifyRep S.mwRepQ)) : ℤ) =
      (Module.finrank ℂ (Representation.IntertwiningMap
        (signOrbitIndSum S.s3Case.elemSubgroup H) (complexifyRep S.mwRepQ)) : ℤ) :=
    mult_iso (V₁ := MonoidAlgebra ℂ (G ⧸ H))
      (V₂ := ∀ o : SignOrbitClass S.s3Case.elemSubgroup H,
        Representation.IndV
          (signOrbitSubgroup S.s3Case.elemSubgroup H (signOrbitRep o)).subtype
          (signRep (signCharExt S.s3Case.elemSubgroup H (signOrbitRep o)))) e
  have hord_e :
      S.ordLRep (Representation.ofMulAction ℂ G (G ⧸ H)) =
      S.ordLRep (signOrbitIndSum S.s3Case.elemSubgroup H) :=
    S.ordLRep_iso (W₁ := MonoidAlgebra ℂ (G ⧸ H))
      (W₂ := ∀ o : SignOrbitClass S.s3Case.elemSubgroup H,
        Representation.IndV
          (signOrbitSubgroup S.s3Case.elemSubgroup H (signOrbitRep o)).subtype
          (signRep (signCharExt S.s3Case.elemSubgroup H (signOrbitRep o)))) e
  -- Algebraic orbit sum (Equation (5))
  have hrk_orbit : (S.rkSubfield H : ℤ) =
      ∑ o : SignOrbitClass S.s3Case.elemSubgroup H,
        (S.baseInputs.rk
          (S.twistCurve
            (signOrbitSubgroup S.s3Case.elemSubgroup H (signOrbitRep o))
            le_sup_left
            (signCharExt S.s3Case.elemSubgroup H (signOrbitRep o))) : ℤ) := by
    rw [S.rkSubfield_eq_invariants H, ← finrank_intertwining_ofMulAction (complexifyRep S.mwRepQ) H,
      hmult_e]
    unfold signOrbitIndSum
    rw [val_directSum
      (fun {_} _ _ _ ρ => (Module.finrank ℂ (Representation.IntertwiningMap ρ (complexifyRep S.mwRepQ)) : ℤ))
      (fun {_ _} _ _ _ _ _ _ {_ _} e' => mult_iso e')
      (fun {_ _} _ _ _ _ _ _ σ₁ σ₂ => mult_prod σ₁ σ₂)]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    rw [finrank_intertwining_ind_sign]
    exact congrArg (Nat.cast (R := ℤ)) (S.rk_twist_eq_eigenspace _ le_sup_left _).symm
  -- Analytic orbit sum
  have hord_orbit : S.ordLSubfield H =
      ∑ o : SignOrbitClass S.s3Case.elemSubgroup H,
        S.baseInputs.ordL
          (S.twistCurve
            (signOrbitSubgroup S.s3Case.elemSubgroup H (signOrbitRep o))
            le_sup_left
            (signCharExt S.s3Case.elemSubgroup H (signOrbitRep o))) := by
    rw [S.ordLSubfield_eq_perm H, hord_e]
    unfold signOrbitIndSum
    rw [val_directSum
      (fun {_} _ _ _ ρ => S.ordLRep ρ)
      (fun {_ _} _ _ _ _ _ _ {_ _} e' => S.ordLRep_iso e')
      (fun {_ _} _ _ _ _ _ _ σ₁ σ₂ => S.ordLRep_prod σ₁ σ₂)]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    exact S.ordL_ind_sign _ le_sup_left _
  -- Apply Proposition 2.2 to every orbit summand!
  have hord_eq_rk : S.ordLSubfield H = (S.rkSubfield H : ℤ) := by
    rw [hord_orbit, hrk_orbit]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    exact base_bsd_rank_eq_proof S.baseInputs _ (subFieldAboveA_valid_or S _ le_sup_left)
  refine ⟨hord_eq_rk, ?_⟩
  rw [← Nat.cast_sum] at hrk_orbit
  exact Int.ofNat.inj hrk_orbit

/-- Proof of Theorem 1.1 (Twisted BSD-Deligne-Gross Multiplicity Formula). -/
theorem main_twisted_bsd_dg_multiplicity_proof {G : Type} [Group G] [Fintype G]
    (S : GaloisBSDSystem G) (H : Subgroup G)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W)
    (hτ : HasRationalRealPartChar (Representation.ind H.subtype τ)) :
    S.ordLOver H τ = (S.multOver H τ : ℤ) := by
  let ρ := Representation.ind H.subtype τ
  rw [S.ordLOver_eq_ind H τ]
  have hmult_eq : S.multOver H τ = S.multRep ρ := by
    unfold GaloisBSDSystem.multOver GaloisBSDSystem.multRep
    exact (frobeniusReciprocityEquiv H τ S.mwRepC).finrank_eq.symm
  rw [hmult_eq]
  -- Dual separation: σ = ρ ⊕ ρ^∨ has rational character 2 * Re(χ_ρ)
  let σ := prodRep ρ ρ.dual
  have hσ_rat : HasRationalChar σ := by
    intro g
    obtain ⟨q, hq⟩ := hτ g
    refine ⟨2 * q, ?_⟩
    rw [prodRep_character, Representation.char_dual, char_inv_eq_conj ρ g, Complex.add_conj, hq]
    push_cast; ring
  obtain ⟨n, a, hn_pos, hrel⟩ := rational_char_int_linear_comb_perm_proof σ hσ_rat
  have hord_trans := val_transfer_of_char_rel
    (fun {_} _ _ _ r => S.ordLRep r)
    (fun {_ _} _ _ _ _ _ _ {_ _} e => S.ordLRep_iso e)
    (fun {_ _} _ _ _ _ _ _ σ₁ σ₂ => S.ordLRep_prod σ₁ σ₂)
    σ n a hrel
  have hmult_trans := val_transfer_of_char_rel
    (fun {_} _ _ _ r => (S.multRep r : ℤ))
    (fun {_ _} _ _ _ _ _ _ {_ _} e => mult_iso e)
    (fun {_ _} _ _ _ _ _ _ σ₁ σ₂ => mult_prod σ₁ σ₂)
    σ n a hrel
  have hσ_eq : (n : ℤ) * S.ordLRep σ = (n : ℤ) * (S.multRep σ : ℤ) := by
    rw [hord_trans, hmult_trans]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    congr 1
    rw [← S.ordLSubfield_eq_perm (cycClassRep c).1]
    have hmain := (main_orbit_sum_and_untwisted_rank_proof S (cycClassRep c).1).1
    rw [hmain, S.rkSubfield_eq_invariants (cycClassRep c).1,
      ← finrank_intertwining_ofMulAction (complexifyRep S.mwRepQ) (cycClassRep c).1]
    rfl
  have hσ_eq' : S.ordLRep σ = (S.multRep σ : ℤ) :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne') hσ_eq
  -- Cancel factor of 2 using self-duality on both sides
  have hord_2 : S.ordLRep σ = 2 * S.ordLRep ρ := by
    change S.ordLRep (prodRep ρ ρ.dual) = 2 * S.ordLRep ρ
    rw [S.ordLRep_prod, S.ordLRep_dual]; ring
  have hmult_2 : (S.multRep σ : ℤ) = 2 * (S.multRep ρ : ℤ) := by
    change (Module.finrank ℂ (Representation.IntertwiningMap (prodRep ρ ρ.dual) (complexifyRep S.mwRepQ)) : ℤ) = _
    rw [mult_prod, finrank_intertwining_dual_eq S.mwRepQ ρ]
    change (S.multRep ρ : ℤ) + (S.multRep ρ : ℤ) = 2 * (S.multRep ρ : ℤ)
    ring
  rw [hord_2, hmult_2] at hσ_eq'
  change S.ordLRep ρ = (S.multRep ρ : ℤ)
  omega

/-- Proof of Section 3.3 specialization (`main_twisted_of_tau_rational_real_part`). -/
theorem main_twisted_of_tau_rational_real_part_proof {G : Type} [Group G] [Fintype G]
    (S : GaloisBSDSystem G) (H : Subgroup G)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W)
    (hτ : HasRationalRealPartChar τ) :
    S.ordLOver H τ = (S.multOver H τ : ℤ) :=
  main_twisted_bsd_dg_multiplicity_proof S H τ (ind_hasRationalRealPartChar H τ hτ)

/-- Proof of Theorem 1.1 Final Sentence (`main_nonnormal_subextension_untwisted`). -/
theorem main_nonnormal_subextension_untwisted_proof {G : Type} [Group G] [Fintype G]
    (N : NonnormalOverfieldSystem G) :
    N.ordLE_K = (N.rkE_K : ℤ) := by
  have hB : ∀ x ∈ N.B, ∀ y ∈ N.B, x * y = y * x := by
    intro x hx y hy
    let bx : N.B := ⟨x, hx⟩
    let by_ : N.B := ⟨y, hy⟩
    have hcomm : bx * by_ * bx⁻¹ * by_⁻¹ = 1 := by
      apply N.resHom_joint_faithful
      intro i
      simp only [map_mul, map_inv]
      rw [mul_comm (N.resHom i bx) (N.resHom i by_)]
      group
    have hval := congrArg Subtype.val hcomm
    change x * y * x⁻¹ * y⁻¹ = 1 at hval
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = 1 * (y * x) := by rw [hval]
      _ = y * x := one_mul _
  rcases N.toSystem hB with ⟨S, _, hord, hrk⟩
  rw [← hord, ← hrk]
  exact (main_orbit_sum_and_untwisted_rank_proof S N.H).1

/-! ### Section 3.4: Nonnormal Quartic Examples (`G = D_8`) -/

/-- Non-classical decidable helpers for `D_8` and `d8Eps2`. -/
private lemma d8_finset_card :
    ({DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.sr 0, DihedralGroup.sr 2} : Finset D8).card = 4 := by
  decide

private lemma d8Eps2_eq_one_of_mem {g : D8}
    (hg : g ∈ ({DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.sr 0, DihedralGroup.sr 2} : Finset D8)) :
    d8Eps2 ⟨g, Subgroup.mem_top g⟩ = 1 := by
  revert g hg; decide

private lemma d8Eps2_eq_neg_one_of_not_mem {g : D8}
    (hg : g ∉ ({DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.sr 0, DihedralGroup.sr 2} : Finset D8)) :
    d8Eps2 ⟨g, Subgroup.mem_top g⟩ = -1 := by
  revert g hg; decide

private lemma d8_mem_A_iff (x : D8) :
    x ∈ d8SubA ↔
      x ∈ ({DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.sr 0, DihedralGroup.sr 2} : Finset D8) := by
  constructor
  · exact mem_d8SubA_finset
  · intro hx
    have hcases : x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2 ∨
        x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 2 := by
      revert x hx; decide
    rcases hcases with rfl | rfl | rfl | rfl
    · exact d8SubA.one_mem
    · have hr2 : DihedralGroup.r (2 : ZMod 4) = d8Rot ^ 2 := by decide
      rw [hr2]
      exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp [d8Conj])
    · have hmul : DihedralGroup.sr (2 : ZMod 4) = d8Rot ^ 2 * d8Conj := by decide
      rw [hmul]
      exact d8SubA.mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp [d8Conj]))

/-- Helper: `ℂ[D_8 / A] ≃ 1 ⊕ ε_2` inside `D_8`, proving `rk E(R) = rk E(ℚ) + rk E^{(2)}(ℚ)`. -/
private lemma d8_A_decomp :
    Nonempty ((Representation.ofMulAction ℂ D8 (D8 ⧸ d8SubA)).Equiv
      (prodRep
        (Representation.ind (⊤ : Subgroup D8).subtype (signRep (1 : (⊤ : Subgroup D8) →* ℤˣ)))
        (Representation.ind (⊤ : Subgroup D8).subtype (signRep d8Eps2)))) := by
  classical
  apply equiv_of_character_eq_proof
  funext g
  rw [ofMulAction_character_eq_permChar, prodRep_character,
    ind_character_eq_sum, ind_character_eq_sum]
  have hsub_top : ∀ q : D8 ⧸ (⊤ : Subgroup D8), q = ((1 : D8) : D8 ⧸ ⊤) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x => exact QuotientGroup.eq.mpr trivial
  have htop_sum : ∀ (η : (⊤ : Subgroup D8) →* ℤˣ),
      (∑ q : D8 ⧸ (⊤ : Subgroup D8),
        if h : (Quotient.out q)⁻¹ * g * Quotient.out q ∈ (⊤ : Subgroup D8) then
          (signRep η).character ⟨(Quotient.out q)⁻¹ * g * Quotient.out q, h⟩ else 0) =
      ((η ⟨g, Subgroup.mem_top g⟩ : ℤ) : ℂ) := by
    intro η
    let : Unique (D8 ⧸ (⊤ : Subgroup D8)) :=
      { default := ((1 : D8) : D8 ⧸ ⊤)
        uniq := hsub_top }
    rw [Fintype.sum_unique]
    have hmem : (Quotient.out (default : D8 ⧸ (⊤ : Subgroup D8)))⁻¹ * g *
        Quotient.out (default : D8 ⧸ (⊤ : Subgroup D8)) ∈ (⊤ : Subgroup D8) :=
      Subgroup.mem_top _
    simp only [Subgroup.mem_top, ↓reduceDIte]
    change LinearMap.trace ℂ ℂ (((η ⟨_, hmem⟩ : ℤ) : ℂ) • LinearMap.id) =
      ((η ⟨g, Subgroup.mem_top g⟩ : ℤ) : ℂ)
    rw [map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]
    congr 2
    set u := Quotient.out (default : D8 ⧸ (⊤ : Subgroup D8))
    have hconj : (⟨u⁻¹ * g * u, hmem⟩ : (⊤ : Subgroup D8)) =
        ⟨u, Subgroup.mem_top u⟩⁻¹ * ⟨g, Subgroup.mem_top g⟩ * ⟨u, Subgroup.mem_top u⟩ := by
      ext; rfl
    rw [hconj, map_mul, map_mul, map_inv, mul_comm _ (η ⟨g, Subgroup.mem_top g⟩), mul_assoc,
      inv_mul_cancel, mul_one]
  rw [htop_sum 1, htop_sum d8Eps2]
  have hperm_val : (permChar d8SubA g : ℂ) = if g ∈ d8SubA then 2 else 0 := by
    unfold permChar
    have hnorm : d8SubA.Normal := d8_quartic_mixed_orbit_decomp_proof.2.1
    by_cases hg : g ∈ d8SubA
    · simp only [hg, ↓reduceIte]
      have hall : ∀ q : D8 ⧸ d8SubA, g • q = q := by
        intro q
        induction q using QuotientGroup.induction_on with
        | H x =>
          change ((g * x : D8) : D8 ⧸ d8SubA) = (x : D8 ⧸ d8SubA)
          rw [QuotientGroup.eq]
          have : (g * x)⁻¹ * x = x⁻¹ * g⁻¹ * x := by group
          rw [this]
          exact hnorm.conj_mem' g⁻¹ (d8SubA.inv_mem hg) x
      have hcard : Nat.card { q : D8 ⧸ d8SubA // g • q = q } = Nat.card (D8 ⧸ d8SubA) :=
        Nat.card_congr (Equiv.subtypeUnivEquiv hall)
      have hindex : Nat.card (D8 ⧸ d8SubA) = 2 := by
        have hlag := Subgroup.card_mul_index d8SubA
        have hd8 : Nat.card D8 = 8 := by rw [Nat.card_eq_fintype_card]; decide
        have hAcard : Nat.card d8SubA = 4 := by
          rw [Nat.card_eq_fintype_card]
          have : Fintype.card d8SubA =
              ({DihedralGroup.r 0, DihedralGroup.r 2, DihedralGroup.sr 0, DihedralGroup.sr 2} : Finset D8).card := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr
              { toFun := fun ⟨x, hx⟩ => ⟨x, (d8_mem_A_iff x).mp hx⟩
                invFun := fun ⟨x, hx⟩ => ⟨x, (d8_mem_A_iff x).mpr hx⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [this, d8_finset_card]
        rw [hd8, hAcard] at hlag
        have hidx : d8SubA.index = 2 := by omega
        rw [← Subgroup.index_eq_card, hidx]
      rw [hcard, hindex]; norm_num
    · simp only [hg, ↓reduceIte]
      have hnone : ∀ q : D8 ⧸ d8SubA, g • q ≠ q := by
        intro q hq
        induction q using QuotientGroup.induction_on with
        | H x =>
          change ((g * x : D8) : D8 ⧸ d8SubA) = (x : D8 ⧸ d8SubA) at hq
          rw [QuotientGroup.eq] at hq
          have hinv : (g * x)⁻¹ * x = x⁻¹ * g⁻¹ * x := by group
          rw [hinv] at hq
          have hg1 : g⁻¹ ∈ d8SubA := by
            have := hnorm.conj_mem (x⁻¹ * g⁻¹ * x) hq x
            have heq : x * (x⁻¹ * g⁻¹ * x) * x⁻¹ = g⁻¹ := by group
            rwa [heq] at this
          exact hg (by simpa using d8SubA.inv_mem hg1)
      have : IsEmpty { q : D8 ⧸ d8SubA // g • q = q } := ⟨fun ⟨q, hq⟩ => hnone q hq⟩
      simp
  rw [hperm_val]
  by_cases hg : g ∈ d8SubA
  · simp only [hg, ↓reduceIte, d8Eps2_eq_one_of_mem ((d8_mem_A_iff g).mp hg)]
    norm_num
  · simp only [hg, ↓reduceIte, d8Eps2_eq_neg_one_of_not_mem (fun h => hg ((d8_mem_A_iff g).mpr h))]
    norm_num

/-- Proof of Section 3.4 mixed-signature quartic formula (`quartic_mixed_bsd_rank_formula`). -/
theorem quartic_mixed_bsd_rank_formula_proof (Q : QuarticD8System) :
    Q.sys.ordLSubfield d8SubH_mixed = (Q.sys.rkSubfield d8SubH_mixed : ℤ) ∧
    Q.sys.rkSubfield d8SubH_mixed = Q.sys.rkSubfield d8SubA + Q.rkR_twistSqrt2 ∧
    Q.sys.rkSubfield d8SubH_mixed = Q.rkQ + Q.rkQ_twist2 + Q.rkR_twistSqrt2 := by
  have hord := (main_orbit_sum_and_untwisted_rank_proof Q.sys d8SubH_mixed).1
  obtain ⟨_, _, _, ⟨eMix⟩⟩ := d8_quartic_mixed_orbit_decomp_proof
  obtain ⟨eA⟩ := d8_A_decomp
  have hrk3 : (Q.sys.rkSubfield d8SubH_mixed : ℤ) =
      (Q.rkQ : ℤ) + (Q.rkQ_twist2 : ℤ) + (Q.rkR_twistSqrt2 : ℤ) := by
    rw [Q.sys.rkSubfield_eq_invariants d8SubH_mixed,
      ← finrank_intertwining_ofMulAction (complexifyRep Q.sys.mwRepQ) d8SubH_mixed,
      mult_iso eMix, mult_prod, mult_prod,
      finrank_intertwining_ind_sign, finrank_intertwining_ind_sign, finrank_intertwining_ind_sign,
      ← Q.sys.rk_twist_eq_eigenspace ⊤ (by simp) 1,
      ← Q.sys.rk_twist_eq_eigenspace ⊤ (by simp) d8Eps2,
      ← Q.sys.rk_twist_eq_eigenspace d8SubA (by rw [Q.hA_eq]) d8ChiSqrt2,
      ← Q.rkQ_eq, ← Q.rkQ_twist2_eq, ← Q.rkR_twistSqrt2_eq]
  have hrkA : (Q.sys.rkSubfield d8SubA : ℤ) = (Q.rkQ : ℤ) + (Q.rkQ_twist2 : ℤ) := by
    rw [Q.sys.rkSubfield_eq_invariants d8SubA,
      ← finrank_intertwining_ofMulAction (complexifyRep Q.sys.mwRepQ) d8SubA,
      mult_iso eA, mult_prod,
      finrank_intertwining_ind_sign, finrank_intertwining_ind_sign,
      ← Q.sys.rk_twist_eq_eigenspace ⊤ (by simp) 1,
      ← Q.sys.rk_twist_eq_eigenspace ⊤ (by simp) d8Eps2,
      ← Q.rkQ_eq, ← Q.rkQ_twist2_eq]
  refine ⟨hord, by omega, by omega⟩

/-- Proof of Section 3.4 totally imaginary quartic formula (`quartic_tot_imag_bsd_rank_formula`). -/
theorem quartic_tot_imag_bsd_rank_formula_proof (Q : QuarticD8System) :
    Q.sys.ordLSubfield d8SubH_totImag = (Q.sys.rkSubfield d8SubH_totImag : ℤ) ∧
    Q.sys.rkSubfield d8SubH_totImag = Q.rkQ + Q.rkQ_twistNeg2 + Q.rkR_twistSqrt2 := by
  have hord := (main_orbit_sum_and_untwisted_rank_proof Q.sys d8SubH_totImag).1
  obtain ⟨_, _, ⟨eImag⟩⟩ := d8_quartic_tot_imag_orbit_decomp_proof
  have hrk3 : (Q.sys.rkSubfield d8SubH_totImag : ℤ) =
      (Q.rkQ : ℤ) + (Q.rkQ_twistNeg2 : ℤ) + (Q.rkR_twistSqrt2 : ℤ) := by
    rw [Q.sys.rkSubfield_eq_invariants d8SubH_totImag,
      ← finrank_intertwining_ofMulAction (complexifyRep Q.sys.mwRepQ) d8SubH_totImag,
      mult_iso eImag, mult_prod, mult_prod,
      finrank_intertwining_ind_sign, finrank_intertwining_ind_sign, finrank_intertwining_ind_sign,
      ← Q.sys.rk_twist_eq_eigenspace ⊤ (by simp) 1,
      ← Q.sys.rk_twist_eq_eigenspace ⊤ (by simp) d8EpsNeg2,
      ← Q.sys.rk_twist_eq_eigenspace d8SubA (by rw [Q.hA_eq]) d8ChiSqrt2,
      ← Q.rkQ_eq, ← Q.rkQ_twistNeg2_eq, ← Q.rkR_twistSqrt2_eq]
  exact ⟨hord, by omega⟩

/-! ### Section 4: Corollaries 4.1 & 4.2 and CM Remark -/

/-- Proof of Corollary 4.1 (Quadratic-Twist Branch, `cor_quadratic_twists_over_cm_field`). -/
theorem cor_quadratic_twists_over_cm_field_proof {G : Type} [Group G] [Fintype G]
    (T : CMFieldQuadraticTwistSystem G) :
    T.ordLE_M = (T.rkE_M : ℤ) := by
  have hred := commuting_conjugations_elem_abelian_normal_proof T.B T.hB_elem T.c T.hc_sq T.hG_gen
  have hAComm : ∀ x ∈ commConjSubgroup T.B T.c, ∀ y ∈ commConjSubgroup T.B T.c, x * y = y * x :=
    fun x hx y hy => hred.2.1.mul_comm hx hy
  have hConj_sq : ∀ σ ∈ { g : G | ∃ b ∈ T.B, g = b * T.c ∧ g * g = 1 }, σ * σ = 1 :=
    fun _ ⟨_, _, _, hsq⟩ => hsq
  have hConj_mem : ∀ σ ∈ { g : G | ∃ b ∈ T.B, g = b * T.c ∧ g * g = 1 }, σ ∈ commConjSubgroup T.B T.c :=
    fun _ hσ => Subgroup.subset_closure hσ
  have hConj_stable : ∀ g : G, ∀ σ ∈ { g : G | ∃ b ∈ T.B, g = b * T.c ∧ g * g = 1 },
      g * σ * g⁻¹ ∈ { g : G | ∃ b ∈ T.B, g = b * T.c ∧ g * g = 1 } := by
    rintro g σ ⟨b, hb, rfl, hsq⟩
    have hg_decomp : ∃ b₁ ∈ T.B, g = b₁ ∨ g = b₁ * T.c := by
      have hmem : g ∈ T.B ⊔ Subgroup.zpowers T.c := by rw [T.hG_gen]; trivial
      rw [← SetLike.mem_coe, Subgroup.normal_mul T.B (Subgroup.zpowers T.c), Set.mem_mul] at hmem
      rcases hmem with ⟨b₁, hb₁, z, hz, rfl⟩
      rcases Subgroup.mem_zpowers_iff.mp hz with ⟨k, rfl⟩
      have hc2 : T.c ^ (2 : ℤ) = 1 := by rw [zpow_two, T.hc_sq]
      have hz_cases : T.c ^ k = 1 ∨ T.c ^ k = T.c := by
        have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
        have hdiv : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
        rcases hmod with h0 | h1
        · left; rw [hdiv, h0, add_zero, zpow_mul, hc2, one_zpow]
        · right; rw [hdiv, h1, zpow_add, zpow_mul, hc2, one_zpow, one_mul, zpow_one]
      rcases hz_cases with h1 | hc
      · exact ⟨b₁, hb₁, Or.inl (by rw [h1, mul_one])⟩
      · exact ⟨b₁, hb₁, Or.inr (by rw [hc])⟩
    have hsq' : (g * (b * T.c) * g⁻¹) * (g * (b * T.c) * g⁻¹) = 1 := by
      calc (g * (b * T.c) * g⁻¹) * (g * (b * T.c) * g⁻¹)
          = g * ((b * T.c) * (b * T.c)) * g⁻¹ := by group
        _ = g * 1 * g⁻¹ := by rw [hsq]
        _ = 1 := by group
    -- Check g * (b * c) * g⁻¹ ∈ B * c (since B ⊴ G and G/B is abelian of order ≤ 2!)
    have hcinv : T.c⁻¹ = T.c := inv_eq_of_mul_eq_one_right T.hc_sq
    rcases hg_decomp with ⟨b₁, hb₁, rfl | rfl⟩
    · -- g = b₁ ∈ B: g * (b * c) * g⁻¹ = (g * b * (c * g⁻¹ * c⁻¹)) * c
      have hcb1 : T.c * g⁻¹ * T.c⁻¹ ∈ T.B := Subgroup.Normal.conj_mem inferInstance g⁻¹ (T.B.inv_mem hb₁) T.c
      refine ⟨g * b * (T.c * g⁻¹ * T.c⁻¹), T.B.mul_mem (T.B.mul_mem hb₁ hb) hcb1, ?_, hsq'⟩
      group
    · -- g = b₁ * c: (b₁ * c) * (b * c) * (b₁ * c)⁻¹ = (b₁ * (c * b * c⁻¹) * (c * b₁⁻¹ * c⁻¹)) * c
      have hcb : T.c * b * T.c⁻¹ ∈ T.B := Subgroup.Normal.conj_mem inferInstance b hb T.c
      have hcb1 : T.c * b₁⁻¹ * T.c⁻¹ ∈ T.B :=
        Subgroup.Normal.conj_mem inferInstance b₁⁻¹ (T.B.inv_mem hb₁) T.c
      refine ⟨b₁ * (T.c * b * T.c⁻¹) * (T.c * b₁⁻¹ * T.c⁻¹),
        T.B.mul_mem (T.B.mul_mem hb₁ hcb) hcb1, ?_, hsq'⟩
      group
  rw [T.ordLE_M_eq hAComm hConj_sq hConj_mem hConj_stable,
    T.rkE_M_eq hAComm hConj_sq hConj_mem hConj_stable]
  have hsign_rat : HasRationalRealPartChar (signRep T.twistSign) := by
    intro h
    refine ⟨(T.twistSign h : ℤ), ?_⟩
    change (LinearMap.trace ℂ ℂ (((T.twistSign h : ℤ) : ℂ) • LinearMap.id)).re = _
    simp
  exact main_twisted_of_tau_rational_real_part_proof
    (T.sysE0 hAComm hConj_sq hConj_mem hConj_stable).1 T.HM (signRep T.twistSign) hsign_rat

/-- Proof of Corollary 4.1 (Real-`j` Branch, `cor_real_j_and_quadratic_twists`). -/
theorem cor_real_j_and_quadratic_twists_proof {G : Type} [Group G] [Fintype G]
    (C : CMFieldRealJSystem G) :
    C.ordLE_M = (C.rkE_M : ℤ) := by
  have : CharZero C.FSubfield := inferInstance
  have h2 : (2 : C.FSubfield) ≠ 0 := by norm_num
  have h3 : (3 : C.FSubfield) ≠ 0 := by norm_num
  have hj0 : (⟨C.jInv, C.hj_in_F⟩ : C.FSubfield) ≠ 0 := fun h =>
    C.hj_ne_zero (congrArg Subtype.val h)
  have hj1728 : (⟨C.jInv, C.hj_in_F⟩ : C.FSubfield) ≠ 1728 := fun h => by
    have hval : C.jInv = ((1728 : C.FSubfield) : C.KField) := congrArg Subtype.val h
    have h1728 : ((1728 : C.FSubfield) : C.KField) = 1728 := rfl
    exact C.hj_ne_1728 (hval.trans h1728)
  have hspec := weierstrass_j_invariant_model_spec_proof h2 h3 ⟨C.jInv, C.hj_in_F⟩ hj0 hj1728
  have hj_cast : (weierstrassJ (weierstrassJModel (⟨C.jInv, C.hj_in_F⟩ : C.FSubfield)).1
      (weierstrassJModel (⟨C.jInv, C.hj_in_F⟩ : C.FSubfield)).2 : C.KField) = C.jInv :=
    congrArg Subtype.val hspec.2
  rcases C.twistOfCanonicalModel hspec.1 hj_cast with ⟨T, hord, hrk⟩
  rw [← hord, ← hrk]
  exact cor_quadratic_twists_over_cm_field_proof T

/-- Proof of Section 4 CM Remark (`cor_cm_curves_over_cm_field`, via Sutherland [Corollary 21.2]). -/
theorem cor_cm_curves_over_cm_field_proof {G : Type} [Group G] [Fintype G]
    (R : CMRemarkSystem G) :
    R.jInv ∈ R.FSubfield ∧ R.ordLE_M = (R.rkE_M : ℤ) := by
  -- Step 1: Normalize classPoly to monic irreducible polynomial H_monic
  have hne0 : R.classPoly ≠ 0 := R.suth_classPoly_irred.ne_zero
  have hlc : R.classPoly.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne0
  let H_monic : Polynomial ℚ := Polynomial.C R.classPoly.leadingCoeff⁻¹ * R.classPoly
  have hmonic : H_monic.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc]
  have hirred : Irreducible H_monic := by
    have hu : IsUnit (Polynomial.C R.classPoly.leadingCoeff⁻¹) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc))
    exact (associated_unit_mul_left R.classPoly _ hu).symm.irreducible R.suth_classPoly_irred
  -- Step 2: Both minpoly ℚ R.jInv and minpoly ℚ (R.realRoot : ℂ) equal H_monic!
  have hj_root : Polynomial.aeval R.jInv H_monic = 0 := by
    simp [H_monic, R.jInv_root_classPoly]
  have hr_root : Polynomial.aeval (R.realRoot : ℂ) H_monic = 0 := by
    simp [H_monic, R.realRoot_root_classPoly]
  have hmin_j : minpoly ℚ R.jInv = H_monic :=
    (minpoly.eq_of_irreducible_of_monic hirred hj_root hmonic).symm
  have hmin_r : minpoly ℚ (R.realRoot : ℂ) = H_monic :=
    (minpoly.eq_of_irreducible_of_monic hirred hr_root hmonic).symm
  -- Step 3: Extend embedding to σ : KField →+* ℂ with σ jInv = realRoot, hence jInv ∈ FSubfield
  obtain ⟨σ, hσ⟩ := R.embed_of_minpoly_eq (R.realRoot : ℂ) (hmin_j.trans hmin_r.symm)
  have hj_in_F : R.jInv ∈ R.FSubfield := (R.cm_real_preimage σ R.jInv).mp (by rw [hσ]; simp)
  -- Step 4: Apply real-j branch of Corollary 4.1 to the SAME curve!
  let realJSys : CMFieldRealJSystem G :=
    { KField := R.KField
      FSubfield := R.FSubfield
      jInv := R.jInv
      hj_in_F := hj_in_F
      hj_ne_zero := R.hj_ne_zero
      hj_ne_1728 := R.hj_ne_1728
      ordLE_M := R.ordLE_M
      rkE_M := R.rkE_M
      twistOfCanonicalModel := R.twistOfCanonicalModel hj_in_F }
  exact ⟨hj_in_F, cor_real_j_and_quadratic_twists_proof realJSys⟩

/-! ### Corollary 4.2 (`cor:forms`) -/

/-- Proof of Corollary 4.2 (Twisted Multiplicity Formula, `cor_abelian_variety_twisted_bsd`). -/
theorem cor_abelian_variety_twisted_bsd_proof {G ι : Type} [Group G] [Fintype G]
    [Fintype ι] [DecidableEq ι]
    (A : AbelianVarietyFormsSystem G ι)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ A.H W)
    (hτ : HasRationalRealPartChar τ) :
    A.ordLB τ =
      (Module.finrank ℂ (Representation.IntertwiningMap τ (complexifyRep A.bRepQ)) : ℤ) := by
  classical
  -- Analytic side: derive H^1(B) ≃_Γ ⨁_i (W_{i,ℂ}^∨|_Γ ⊗ H^1(E_i)) from tateDecomp
  obtain ⟨eTate⟩ := dual_tate_equiv_directSum A.tateDecomp
  have hord : A.ordLB τ =
      ∑ i : ι, (A.sysE i).ordLOver A.H (Representation.tprod (complexifyRep (A.hom.WRep i)).dual τ) := by
    rw [A.ordLB_eq_H1 τ, A.ordLH1_iso_tate τ eTate, A.ordLH1_directSum_factors τ]
    refine Finset.sum_congr rfl (fun i _ => A.ordLH1_factor_eq i τ)
  -- Apply Theorem 1.1 to each elliptic curve factor E_i with twist W_{i,ℂ}^∨ ⊗ τ
  have hfactors : A.ordLB τ =
      ∑ i : ι,
        ((A.sysE i).multOver A.H (Representation.tprod (complexifyRep (A.hom.WRep i)).dual τ) : ℤ) := by
    rw [hord]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact main_twisted_of_tau_rational_real_part_proof (A.sysE i) A.H _
      (rat_dual_tensor_rat_real_part_proof (A.hom.WRep i) τ hτ)
  -- Algebraic side: Mordell-Weil evaluation isomorphism + tensor-Hom adjunction
  obtain ⟨eMW⟩ := isogeny_evaluation_equiv_proof A.mwDecomp
  let eMWC := complexifyEquiv eMW
  have halg : Module.finrank ℂ (Representation.IntertwiningMap τ (complexifyRep A.bRepQ)) =
      ∑ i : ι, (A.sysE i).multOver A.H (Representation.tprod (complexifyRep (A.hom.WRep i)).dual τ) := by
    -- Transfer codomain via eMWC
    have hcod : Module.finrank ℂ (Representation.IntertwiningMap τ (complexifyRep A.bRepQ)) =
        Module.finrank ℂ
          (Representation.IntertwiningMap τ
            (complexifyRep (directSumQRep (fun i => A.hom.WV i ⊗[ℚ] (A.sysE i).MWQ)
              (fun i => Representation.tprod (A.hom.WRep i) ((A.sysE i).mwRepQ.comp A.H.subtype))))) := by
      refine LinearEquiv.finrank_eq
        { toFun := fun f =>
            { toLinearMap := eMWC.symm.toLinearEquiv.toLinearMap.comp f.toLinearMap
              isIntertwining' := fun h => by
                apply LinearMap.ext; intro w
                have h1 := congrArg (fun l => l w) (f.isIntertwining' h)
                have h2 := congrArg (fun l => l (f w)) (eMWC.symm.isIntertwining' h)
                change eMWC.symm.toLinearEquiv (f (τ h w)) = _
                rw [show f (τ h w) = complexifyRep A.bRepQ h (f w) from h1]
                exact h2 }
          invFun := fun f =>
            { toLinearMap := eMWC.toLinearEquiv.toLinearMap.comp f.toLinearMap
              isIntertwining' := fun h => by
                apply LinearMap.ext; intro w
                have h1 := congrArg (fun l => l w) (f.isIntertwining' h)
                have h2 := congrArg (fun l => l (f w)) (eMWC.isIntertwining' h)
                change eMWC.toLinearEquiv (f (τ h w)) = _
                rw [show f (τ h w) = _ from h1]
                exact h2 }
          left_inv := fun f => by
            apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro w; simp
          right_inv := fun f => by
            apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro w; simp
          map_add' := fun _ _ => by
            apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro w; simp [map_add]
          map_smul' := fun _ _ => by
            apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro w; simp [map_smul] }
    rw [hcod, tensor_hom_multiplicity_sum_proof A.hom.WRep (fun i => (A.sysE i).mwRepQ.comp A.H.subtype) τ]
    rfl
  rw [hfactors, halg, Nat.cast_sum]

/-- Proof of Corollary 4.2 (Intermediate Fields, `cor_abelian_variety_intermediate_rank`). -/
theorem cor_abelian_variety_intermediate_rank_proof {G ι : Type} [Group G] [Fintype G]
    [Fintype ι] [DecidableEq ι]
    (A : AbelianVarietyFormsSystem G ι) (H' : Subgroup A.H) :
    A.ordLB_interm H' = (A.rkB_interm H' : ℤ) := by
  classical
  have hperm_rat : HasRationalRealPartChar (Representation.ofMulAction ℂ A.H (A.H ⧸ H')) := by
    intro h
    refine ⟨permChar H' h, ?_⟩
    rw [ofMulAction_character_eq_permChar]
    simp
  have htw := cor_abelian_variety_twisted_bsd_proof A (Representation.ofMulAction ℂ A.H (A.H ⧸ H')) hperm_rat
  rw [A.ordLB_interm_eq H', htw, finrank_intertwining_ofMulAction, ← A.rkB_interm_eq H']

end BSDRankTotallyReal
