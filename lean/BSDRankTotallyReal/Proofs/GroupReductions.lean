-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankTotallyReal.Defs.GroupReductions
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace BSDRankTotallyReal

/-- Section 3 Case (1) Reduction: If `B ⊴ G` is a normal abelian subgroup, then
`A = B[2] = {b ∈ B | b^2 = 1}` is normal in `G`, elementary abelian of exponent dividing `2`,
and contains every involution in `B`. -/
theorem twoTorsionSubgroup_normal_elem_abelian_proof {G : Type} [Group G]
    (B : Subgroup G) [B.Normal] (hB : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x) :
    (twoTorsionSubgroup B hB).Normal ∧
    IsElemAbelianTwo (twoTorsionSubgroup B hB) ∧
    ∀ c ∈ B, c * c = 1 → c ∈ twoTorsionSubgroup B hB := by
  refine ⟨⟨fun n hn g => ?_⟩, fun a ha => ha.2, fun c hc hcc => ⟨hc, hcc⟩⟩
  refine ⟨Subgroup.Normal.conj_mem ‹B.Normal› n hn.1 g, ?_⟩
  calc
    (g * n * g⁻¹) * (g * n * g⁻¹) = g * (n * n) * g⁻¹ := by group
    _ = g * 1 * g⁻¹ := by rw [hn.2]
    _ = 1 := by group

private lemma comm_of_invol_in_elem2 {G : Type} [Group G]
    {B : Subgroup G} (hB : IsElemAbelianTwo B)
    {c b : G} (hc : c * c = 1) (hb : b ∈ B) (hbc : (b * c) * (b * c) = 1) :
    b * c = c * b := by
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right (hB b hb)
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  have hbcinv : (b * c)⁻¹ = b * c := inv_eq_of_mul_eq_one_right hbc
  have hmul : (b * c)⁻¹ = c⁻¹ * b⁻¹ := mul_inv_rev b c
  rw [hbinv, hcinv] at hmul
  rw [← hbcinv, hmul]

private lemma comm_pair_invol {G : Type} [Group G]
    {B : Subgroup G} (hB : IsElemAbelianTwo B)
    {c b₁ b₂ : G} (hc : c * c = 1) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (h1 : (b₁ * c) * (b₁ * c) = 1) (h2 : (b₂ * c) * (b₂ * c) = 1) :
    (b₁ * c) * (b₂ * c) = (b₂ * c) * (b₁ * c) := by
  have hc1 : b₁ * c = c * b₁ := comm_of_invol_in_elem2 hB hc hb₁ h1
  have hc2 : b₂ * c = c * b₂ := comm_of_invol_in_elem2 hB hc hb₂ h2
  have hbb : b₁ * b₂ = b₂ * b₁ := hB.mul_comm hb₁ hb₂
  calc
    (b₁ * c) * (b₂ * c) = b₁ * (c * b₂) * c := by group
    _ = b₁ * (b₂ * c) * c := by rw [← hc2]
    _ = (b₁ * b₂) * (c * c) := by group
    _ = (b₂ * b₁) * (c * c) := by rw [hbb]
    _ = b₂ * (b₁ * c) * c := by group
    _ = b₂ * (c * b₁) * c := by rw [hc1]
    _ = (b₂ * c) * (b₁ * c) := by group

/-- Section 4 Corollary 4.1 Group Reduction: If `B ⊴ G` is an elementary abelian `2`-subgroup,
`c ∈ G` satisfies `c^2 = 1`, and `G = B ⊔ ⟨c⟩`, then every involution `b * c` (`b ∈ B`)
commutes with `c`, all such involutions commute pairwise, and the subgroup `commConjSubgroup B c`
they generate is normal and elementary abelian of exponent dividing `2` in `G`. -/
theorem commuting_conjugations_elem_abelian_normal_proof {G : Type} [Group G]
    (B : Subgroup G) [B.Normal] (hB : IsElemAbelianTwo B)
    (c : G) (hc : c * c = 1) (hG : B ⊔ Subgroup.zpowers c = ⊤) :
    (commConjSubgroup B c).Normal ∧
    IsElemAbelianTwo (commConjSubgroup B c) ∧
    (∀ b₁ ∈ B, ∀ b₂ ∈ B, (b₁ * c) * (b₁ * c) = 1 → (b₂ * c) * (b₂ * c) = 1 →
      (b₁ * c) * (b₂ * c) = (b₂ * c) * (b₁ * c)) := by
  set S : Set G := { g : G | ∃ b ∈ B, g = b * c ∧ g * g = 1 }
  have hpair : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ * s₂ = s₂ * s₁ := by
    rintro s₁ ⟨b₁, hb₁, rfl, h1⟩ s₂ ⟨b₂, hb₂, rfl, h2⟩
    exact comm_pair_invol hB hc hb₁ hb₂ h1 h2
  have hcomm_gen : ∀ x ∈ commConjSubgroup B c, ∀ s ∈ S, x * s = s * x := by
    intro x hx s hs
    refine Subgroup.closure_induction
      (p := fun x _ => x * s = s * x)
      (fun y hy => hpair y hy s hs)
      (by simp)
      (fun u v _ _ hu hv => by
        calc (u * v) * s = u * (v * s) := mul_assoc _ _ _
          _ = u * (s * v) := by rw [hv]
          _ = (u * s) * v := (mul_assoc _ _ _).symm
          _ = (s * u) * v := by rw [hu]
          _ = s * (u * v) := mul_assoc _ _ _)
      (fun u _ hu => by
        calc u⁻¹ * s = u⁻¹ * (s * u) * u⁻¹ := by group
          _ = u⁻¹ * (u * s) * u⁻¹ := by rw [← hu]
          _ = s * u⁻¹ := by group)
      hx
  have hcomm_all : ∀ x ∈ commConjSubgroup B c, ∀ y ∈ commConjSubgroup B c, x * y = y * x := by
    intro x hx y hy
    refine Subgroup.closure_induction
      (p := fun y _ => x * y = y * x)
      (fun s hs => hcomm_gen x hx s hs)
      (by simp)
      (fun u v _ _ hu hv => by
        calc x * (u * v) = (x * u) * v := (mul_assoc _ _ _).symm
          _ = (u * x) * v := by rw [hu]
          _ = u * (x * v) := mul_assoc _ _ _
          _ = u * (v * x) := by rw [hv]
          _ = (u * v) * x := (mul_assoc _ _ _).symm)
      (fun u _ hu => by
        calc x * u⁻¹ = u⁻¹ * (u * x) * u⁻¹ := by group
          _ = u⁻¹ * (x * u) * u⁻¹ := by rw [← hu]
          _ = u⁻¹ * x := by group)
      hy
  have helem : IsElemAbelianTwo (commConjSubgroup B c) := by
    intro x hx
    refine Subgroup.closure_induction
      (p := fun x _ => x * x = 1)
      (fun s hs => hs.choose_spec.2.2)
      (mul_one 1)
      (fun u v hu_mem hv_mem hu hv => by
        calc (u * v) * (u * v) = u * (v * u) * v := by group
          _ = u * (u * v) * v := by rw [hcomm_all v hv_mem u hu_mem]
          _ = (u * u) * (v * v) := by group
          _ = 1 := by rw [hu, hv, mul_one])
      (fun u _ hu => by
        have hinv : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu
        rw [hinv]; exact hu)
      hx
  -- Show conjugation by any element of `B` or `c` preserves `S`
  have hconjB : ∀ x ∈ B, ∀ s ∈ S, x * s * x⁻¹ ∈ S := by
    rintro x hx s ⟨b, hb, rfl, hsq⟩
    have hcx : c * x⁻¹ * c⁻¹ ∈ B := Subgroup.Normal.conj_mem ‹B.Normal› x⁻¹ (B.inv_mem hx) c
    refine ⟨x * b * (c * x⁻¹ * c⁻¹), B.mul_mem (B.mul_mem hx hb) hcx, ?_, ?_⟩
    · group
    · calc
        (x * (b * c) * x⁻¹) * (x * (b * c) * x⁻¹) = x * ((b * c) * (b * c)) * x⁻¹ := by group
        _ = x * 1 * x⁻¹ := by rw [hsq]
        _ = 1 := by group
  have hconjC : ∀ s ∈ S, c * s * c⁻¹ ∈ S := by
    rintro s ⟨b, hb, rfl, hsq⟩
    refine ⟨c * b * c⁻¹, Subgroup.Normal.conj_mem ‹B.Normal› b hb c, ?_, ?_⟩
    · group
    · calc
        (c * (b * c) * c⁻¹) * (c * (b * c) * c⁻¹) = c * ((b * c) * (b * c)) * c⁻¹ := by group
        _ = c * 1 * c⁻¹ := by rw [hsq]
        _ = 1 := by group
  -- The subgroup of elements normalizing `S` contains both `B` and `⟨c⟩`, hence is `⊤`
  let K : Subgroup G :=
    { carrier := { g : G | ∀ s ∈ S, g * s * g⁻¹ ∈ S ∧ g⁻¹ * s * g ∈ S }
      one_mem' := fun s hs => by simp [hs]
      mul_mem' := fun {u v} hu hv s hs => by
        refine ⟨?_, ?_⟩
        · have h1 : v * s * v⁻¹ ∈ S := (hv s hs).1
          have h2 : u * (v * s * v⁻¹) * u⁻¹ ∈ S := (hu _ h1).1
          simpa [mul_assoc] using h2
        · have h1 : u⁻¹ * s * u ∈ S := (hu s hs).2
          have h2 : v⁻¹ * (u⁻¹ * s * u) * v ∈ S := (hv _ h1).2
          simpa [mul_assoc] using h2
      inv_mem' := fun {u} hu s hs => by
        simpa using And.symm (hu s hs) }
  have hBK : B ≤ K := fun x hx s hs => ⟨hconjB x hx s hs, by
    simpa using hconjB x⁻¹ (B.inv_mem hx) s hs⟩
  have hcK : c ∈ K := fun s hs => ⟨hconjC s hs, by
    have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
    rw [hcinv]
    simpa [hcinv] using hconjC s hs⟩
  have hzcK : Subgroup.zpowers c ≤ K := Subgroup.zpowers_le.mpr hcK
  have hKtop : K = ⊤ := eq_top_iff.mpr (by rw [← hG]; exact sup_le hBK hzcK)
  have hnorm : (commConjSubgroup B c).Normal := by
    refine ⟨fun n hn g => ?_⟩
    have hg : g ∈ K := hKtop.symm ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction
      (p := fun n _ => g * n * g⁻¹ ∈ commConjSubgroup B c)
      (fun s hs => Subgroup.subset_closure (hg s hs).1)
      (by simp [(commConjSubgroup B c).one_mem])
      (fun u v _ _ hu hv => by
        have heq : g * (u * v) * g⁻¹ = (g * u * g⁻¹) * (g * v * g⁻¹) := by group
        rw [heq]
        exact (commConjSubgroup B c).mul_mem hu hv)
      (fun u _ hu => by
        have heq : g * u⁻¹ * g⁻¹ = (g * u * g⁻¹)⁻¹ := by group
        rw [heq]
        exact (commConjSubgroup B c).inv_mem hu)
      hn
  exact ⟨hnorm, helem, fun b₁ hb₁ b₂ hb₂ h1 h2 => comm_pair_invol hB hc hb₁ hb₂ h1 h2⟩

/-- Section 4 Corollary 4.1 Explicit Weierstrass Model: Over any field `K` with
`(2 : K) ≠ 0` and `(3 : K) ≠ 0`, for any `j ∈ K` with `j ≠ 0` and `j ≠ 1728`, the model
`y^2 = x^3 - 3 t x - 2 t` (`t = j / (j - 1728)`) has nonzero discriminant and `j`-invariant `j`. -/
theorem weierstrass_j_invariant_model_spec_proof {K : Type} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (j : K) (hj0 : j ≠ 0) (hj1728 : j ≠ 1728) :
    let ab := weierstrassJModel j
    weierstrassDisc ab.1 ab.2 ≠ 0 ∧ weierstrassJ ab.1 ab.2 = j := by
  dsimp only [weierstrassJModel, weierstrassDisc, weierstrassJ]
  have hj_sub : j - 1728 ≠ 0 := sub_ne_zero.mpr hj1728
  have h16 : (16 : K) ≠ 0 := by
    have : (16 : K) = (2 : K) ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  have h108 : (108 : K) ≠ 0 := by
    have : (108 : K) = (2 : K) ^ 2 * (3 : K) ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 3 h3)
  have h1728 : (1728 : K) ≠ 0 := by
    have : (1728 : K) = (2 : K) ^ 6 * (3 : K) ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)
  have hden : 4 * (-3 * (j / (j - 1728))) ^ 3 + 27 * (-2 * (j / (j - 1728))) ^ 2 =
      -(108 * 1728 * j ^ 2) / (j - 1728) ^ 3 := by
    field_simp [hj_sub]
    ring
  have hden_ne : 4 * (-3 * (j / (j - 1728))) ^ 3 + 27 * (-2 * (j / (j - 1728))) ^ 2 ≠ 0 := by
    rw [hden]
    refine div_ne_zero (neg_ne_zero.mpr ?_) (pow_ne_zero 3 hj_sub)
    exact mul_ne_zero (mul_ne_zero h108 h1728) (pow_ne_zero 2 hj0)
  refine ⟨?_, ?_⟩
  · exact mul_ne_zero (neg_ne_zero.mpr h16) hden_ne
  · rw [div_eq_iff hden_ne]
    field_simp [hj_sub]
    ring

end BSDRankTotallyReal
