-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BSDRankTotallyReal.Defs.SignOrbits
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

@[expose] public section

namespace BSDRankTotallyReal

/-- The dihedral group `D_8 = Gal(ℚ(⁴√2, i) / ℚ)` of order `8` (Section 3.4). -/
abbrev D8 := DihedralGroup 4

/-- Generator `r` of order `4` acting by `r(⁴√2) = i · ⁴√2`, `r(i) = i`. -/
def d8Rot : D8 := DihedralGroup.r 1

/-- Complex conjugation `c` of order `2` with `c r c = r⁻¹`. -/
def d8Conj : D8 := DihedralGroup.sr 0

/-- The normal elementary abelian subgroup `A = ⟨r^2, c⟩ ⊴ D_8` fixing `R = ℚ(√2)`. -/
def d8SubA : Subgroup D8 := Subgroup.closure {d8Rot ^ 2, d8Conj}

/-- Nonnormal subgroup `H = ⟨c⟩ ≤ D_8` fixing the mixed-signature quartic field `ℚ(⁴√2)`. -/
def d8SubH_mixed : Subgroup D8 := Subgroup.zpowers d8Conj

/-- Nonnormal subgroup `H' = ⟨r⁻¹ c⟩ ≤ D_8` fixing the totally imaginary quartic field
`ℚ(α)` with `α = (1 + i) / ⁴√2`, `α^4 = -2`. -/
def d8SubH_totImag : Subgroup D8 := Subgroup.zpowers (d8Rot⁻¹ * d8Conj)

/-- Exact carrier membership of `A = ⟨r^2, c⟩` in `D_8`. -/
theorem mem_d8SubA_finset {z : D8} (hz : z ∈ d8SubA) :
    z ∈ ({DihedralGroup.r 0, DihedralGroup.r 2,
      DihedralGroup.sr 0, DihedralGroup.sr 2} : Finset D8) := by
  refine Subgroup.closure_induction ?_ (by decide) ?_ ?_ hz
  · intro w hw
    rcases hw with rfl | rfl <;> decide
  · intro u v hu0 hv0 hu hv
    clear hu0 hv0
    revert u v hu hv; decide
  · intro u hu0 hu
    clear hu0
    revert u hu; decide

/-- Sign character `ε_2 : D_8 →* {±1}` cutting out `ℚ(√2)/ℚ` (`r ↦ -1`, `c ↦ 1`, kernel `A`). -/
def d8Eps2 : (⊤ : Subgroup D8) →* ℤˣ where
  toFun g :=
    match g.1 with
    | DihedralGroup.r k => if k.val % 2 = 0 then 1 else -1
    | DihedralGroup.sr k => if k.val % 2 = 0 then 1 else -1
  map_one' := by decide
  map_mul' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Subgroup.coe_mul]
    clear hx hy
    revert x y
    decide

/-- Sign character `ε_{-2} : D_8 →* {±1}` cutting out `ℚ(√(-2))/ℚ` (`r ↦ -1`, `c ↦ -1`,
killing `r^2` and `r⁻¹ c`). -/
def d8EpsNeg2 : (⊤ : Subgroup D8) →* ℤˣ where
  toFun g :=
    match g.1 with
    | DihedralGroup.r k => if k.val % 2 = 0 then 1 else -1
    | DihedralGroup.sr k => if k.val % 2 = 0 then -1 else 1
  map_one' := by decide
  map_mul' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Subgroup.coe_mul]
    clear hx hy
    revert x y
    decide

/-- Nontrivial sign character `χ_{√2} : A →* {±1}` cutting out `R(⁴√2)/R`
(`r^2 ↦ -1`, `c ↦ 1`, kernel `⟨c⟩`). -/
def d8ChiSqrt2 : d8SubA →* ℤˣ where
  toFun g :=
    match g.1 with
    | DihedralGroup.r k => if k = 0 then 1 else -1
    | DihedralGroup.sr k => if k = 0 then 1 else -1
  map_one' := by decide
  map_mul' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hx' := mem_d8SubA_finset hx
    have hy' := mem_d8SubA_finset hy
    simp only [Subgroup.coe_mul]
    clear hx hy
    revert x y hx' hy'
    decide

end BSDRankTotallyReal
