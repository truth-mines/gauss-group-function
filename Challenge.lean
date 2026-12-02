module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Sylow

/-!
# Group-Theoretical Gauss Function Below Three: Classification, Lower Bounds, and Witnesses

For a finite group `G`, the group-theoretical Gauss function is
`gaussFun G = (∑ H : Subgroup G, Nat.card (MulAut H)) / Fintype.card G`.

This challenge states 25 theorems targeting Problem 7.2 and Conjecture 7.1 (`conj:below-72`) of
Alejandro Rey Sanchez, *Accumulation points and small values of the group-theoretical Gauss
function* (`arXiv:2611.36760v1`, November 2026):

1. `GaussGroupFunction.pgroup_gaussFun_lt_three_classification`
2. `GaussGroupFunction.pgroup_gaussFun_not_three`
3. `GaussGroupFunction.odd_pgroup_noncyclic_gaussFun_ge_thirtyseven_ninths`
4. `GaussGroupFunction.twoGroup_normal_elemAb_three_gaussFun_ge_bound`
5. `GaussGroupFunction.nilpotent_gaussFun_lt_three_classification`
6. `GaussGroupFunction.nilpotent_gaussFun_values_below_three`
7. `GaussGroupFunction.allSylowCyclic_gaussFun_no_gap_lt_four`
8. `GaussGroupFunction.allSylowCyclic_gaussFun_lt_three_classification`
9. `GaussGroupFunction.allSylowCyclic_gaussFun_eq_two_classification`
10. `GaussGroupFunction.allSylowCyclic_gaussFun_eq_three_classification`
11. `GaussGroupFunction.coprime_semidirect_gaussFun_mono`
12. `GaussGroupFunction.coprime_semidirectProduct_gaussFun_mono`
13. `GaussGroupFunction.coprime_semidirect_nontrivial_action_gt_three`
14. `GaussGroupFunction.automatic_normal_two_complement_twoPowMulTwo_or_modular`
15. `GaussGroupFunction.no_normal_two_complement_cyclicMaximal_sylowTwo_ge_three`
16. `GaussGroupFunction.dihedral_quaternion_semidihedral_sylowTwo_ge_three`
17. `GaussGroupFunction.centerless_spectrum_ge_one_add_card`
18. `GaussGroupFunction.even_simple_subgroup_ge_three`
19. `GaussGroupFunction.even_nonabelian_simple_ge_three`
20. `GaussGroupFunction.witness_gaussFun_eq_two`
21. `GaussGroupFunction.witness_abelian_gaussFun_eq_three_sub_inv_two_pow`
22. `GaussGroupFunction.witness_modular_gaussFun_eq_three_sub_inv_two_pow`
23. `GaussGroupFunction.witness_zgroup_gaussFun_eq_three`
24. `GaussGroupFunction.witness_qeight_semidirect_gaussFun_eq_three`
25. `GaussGroupFunction.witness_vfour_semidirect_gaussFun_eq_seven_halves`
-/

set_option autoImplicit false

@[expose] public section

namespace GaussGroupFunction

open scoped BigOperators

section CoreDefinitions

/-- Total subgroup-automorphism sum `S(G) = ∑ H ≤ G, |Aut(H)|` of a finite group `G`. -/
noncomputable def gaussSum (G : Type*) [Group G] [Fintype G] : ℕ :=
  ∑ H : Subgroup G, Nat.card (MulAut H)

/-- The group-theoretical Gauss function `f(G) = S(G) / |G| ∈ ℚ`. -/
noncomputable def gaussFun (G : Type*) [Group G] [Fintype G] : ℚ :=
  (gaussSum G : ℚ) / (Fintype.card G : ℚ)

end CoreDefinitions

section ArithmeticHelpers

theorem pow_mul_pred_pred {p n : ℕ} (hn : 2 ≤ n) : p * p ^ (n - 2) = p ^ (n - 1) := by
  rw [← pow_succ', show n - 2 = n - 1 - 1 from rfl,
    Nat.sub_add_cancel (Nat.le_sub_of_add_le hn)]

theorem pow_mod_of_pow_eq_one_challenge {G : Type*} [Group G] {x : G} {m : ℕ}
    (hxm : x ^ m = 1) (k : ℕ) : x ^ (k % m) = x ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k m, pow_add, pow_mul, hxm, one_pow, mul_one]

theorem zmod_two_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have hlt : b.val < 2 := ZMod.val_lt b
  rw [← ZMod.natCast_zmod_val b]
  cases h : b.val with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ m =>
      exfalso
      rw [h] at hlt
      exact Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt))

theorem zmod_four_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have hlt : i.val < 4 := ZMod.val_lt i
  rw [← ZMod.natCast_zmod_val i]
  cases h : i.val with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr (Or.inl rfl)
    | succ k =>
      cases k with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ k =>
        cases k with
        | zero => exact Or.inr (Or.inr (Or.inr rfl))
        | succ m =>
          exfalso
          rw [h] at hlt
          exact Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt))))

theorem zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> rfl

theorem multiplicative_zmod_two_mul_self (a : Multiplicative (ZMod 2)) : a * a = 1 :=
  Multiplicative.toAdd.injective (zmod_two_add_self (Multiplicative.toAdd a))

end ArithmeticHelpers

section ModularPGroupDefs

/-- The modular `p`-group `M_{p^n}` of order `p^n` (`p` prime, `n ≥ 3`, with `n ≥ 4` if `p = 2`),
represented on `ZMod (p^(n-1)) × ZMod p` with `y x y⁻¹ = x^(1 + p^(n-2))`.
For degenerate parameters (`n < 3` or `p = 0`), the twist defaults to `1` so the `Group` instance
holds unconditionally. -/
structure ModularPGroup (p n : ℕ) where
  fst : ZMod (p ^ (n - 1))
  snd : ZMod p
  deriving DecidableEq

@[ext]
theorem ModularPGroup.ext {p n : ℕ} {x y : ModularPGroup p n}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h₁; cases h₂; rfl

/-- The twisting multiplier `1 + b * p^(n-2)` in `ZMod (p^(n-1))`. -/
def modTwist (p n : ℕ) (b : ZMod p) : ZMod (p ^ (n - 1)) :=
  if 3 ≤ n ∧ 0 < p then
    1 + (b.val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))
  else 1

theorem modTwist_zero (p n : ℕ) : modTwist p n 0 = 1 := by
  unfold modTwist
  split_ifs
  · rw [ZMod.val_zero, Nat.cast_zero, zero_mul, add_zero]
  · rfl

theorem pow_pred_pred_sq_eq_zero {p n : ℕ} (hn : 3 ≤ n) :
    (((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) = 0 := by
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← pow_add]
  have h1 : 1 ≤ n - 2 := Nat.le_sub_of_add_le hn
  have hsub : n - 1 = (n - 2) + 1 := by
    rw [show n - 2 = n - 1 - 1 from rfl,
      Nat.sub_add_cancel (Nat.le_sub_of_add_le (Nat.le_trans (Nat.le_succ 2) hn))]
  exact Nat.pow_dvd_pow p (hsub ▸ Nat.add_le_add_left h1 (n - 2))

theorem zmod_val_mul_pow_pred_pred {p n : ℕ} (hn : 3 ≤ n) (hp : 0 < p) (b₁ b₂ : ZMod p) :
    (((b₁ + b₂).val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) =
      ((b₁.val : ZMod (p ^ (n - 1))) + (b₂.val : ZMod (p ^ (n - 1)))) *
        ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) := by
  have : NeZero p := ⟨hp.ne'⟩
  rw [ZMod.val_add, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  have hdiv : (b₁.val + b₂.val) % p + p * ((b₁.val + b₂.val) / p) = b₁.val + b₂.val :=
    Nat.mod_add_div _ p
  have hmul : p * p ^ (n - 2) = p ^ (n - 1) :=
    pow_mul_pred_pred (Nat.le_trans (Nat.le_succ 2) hn)
  rw [Nat.ModEq]
  calc
    ((b₁.val + b₂.val) % p * p ^ (n - 2)) % p ^ (n - 1)
      = ((b₁.val + b₂.val) % p * p ^ (n - 2) +
          p ^ (n - 1) * ((b₁.val + b₂.val) / p)) % p ^ (n - 1) := by
        rw [Nat.add_mul_mod_self_left]
    _ = (((b₁.val + b₂.val) % p + p * ((b₁.val + b₂.val) / p)) * p ^ (n - 2)) % p ^ (n - 1) := by
        congr 1
        rw [Nat.add_mul, ← hmul, Nat.mul_comm (p * p ^ (n - 2)), ← Nat.mul_assoc,
          Nat.mul_comm ((b₁.val + b₂.val) / p) p, Nat.mul_assoc]
    _ = ((b₁.val + b₂.val) * p ^ (n - 2)) % p ^ (n - 1) := by rw [hdiv]

theorem modTwist_add (p n : ℕ) (b₁ b₂ : ZMod p) :
    modTwist p n (b₁ + b₂) = modTwist p n b₁ * modTwist p n b₂ := by
  unfold modTwist
  split_ifs with h
  · have hsq := pow_pred_pred_sq_eq_zero (p := p) h.1
    rw [zmod_val_mul_pow_pred_pred h.1 h.2 b₁ b₂]
    set a₁ : ZMod (p ^ (n - 1)) := (b₁.val : ZMod (p ^ (n - 1)))
    set a₂ : ZMod (p ^ (n - 1)) := (b₂.val : ZMod (p ^ (n - 1)))
    set t : ZMod (p ^ (n - 1)) := ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))
    have hcalc : (1 + a₁ * t) * (1 + a₂ * t) = 1 + (a₁ + a₂) * t + (a₁ * a₂) * (t * t) := by
      rw [add_mul, one_mul, mul_add, mul_one, ← add_assoc, add_assoc 1, ← add_mul, add_comm a₂ a₁,
        mul_mul_mul_comm]
    rw [hcalc, hsq, mul_zero, add_zero]
  · rw [mul_one]

theorem modularPGroup_mul_assoc (p n : ℕ) (g₁ g₂ g₃ : ModularPGroup p n) :
    ModularPGroup.mk
        ((g₁.fst + g₂.fst * modTwist p n g₁.snd) + g₃.fst * modTwist p n (g₁.snd + g₂.snd))
        ((g₁.snd + g₂.snd) + g₃.snd) =
      ModularPGroup.mk
        (g₁.fst + (g₂.fst + g₃.fst * modTwist p n g₂.snd) * modTwist p n g₁.snd)
        (g₁.snd + (g₂.snd + g₃.snd)) :=
  ModularPGroup.ext
    (by rw [modTwist_add, add_mul, add_assoc, mul_assoc,
      mul_comm (modTwist p n g₁.snd) (modTwist p n g₂.snd)])
    (add_assoc g₁.snd g₂.snd g₃.snd)

theorem modularPGroup_one_mul (p n : ℕ) (g : ModularPGroup p n) :
    ModularPGroup.mk (0 + g.fst * modTwist p n 0) (0 + g.snd) = g :=
  ModularPGroup.ext (by rw [modTwist_zero, mul_one, zero_add]) (zero_add g.snd)

theorem modularPGroup_mul_one (p n : ℕ) (g : ModularPGroup p n) :
    ModularPGroup.mk (g.fst + 0 * modTwist p n g.snd) (g.snd + 0) = g :=
  ModularPGroup.ext (by rw [zero_mul, add_zero]) (add_zero g.snd)

theorem modularPGroup_inv_mul_cancel (p n : ℕ) (g : ModularPGroup p n) :
    ModularPGroup.mk (-(g.fst * modTwist p n (-g.snd)) + g.fst * modTwist p n (-g.snd))
      (-g.snd + g.snd) = ⟨0, 0⟩ :=
  ModularPGroup.ext (neg_add_cancel _) (neg_add_cancel g.snd)

instance (p n : ℕ) : Group (ModularPGroup p n) where
  one := ⟨0, 0⟩
  mul g₁ g₂ := ⟨g₁.fst + g₂.fst * modTwist p n g₁.snd, g₁.snd + g₂.snd⟩
  inv g := ⟨-(g.fst * modTwist p n (-g.snd)), -g.snd⟩
  mul_assoc := modularPGroup_mul_assoc p n
  one_mul := modularPGroup_one_mul p n
  mul_one := modularPGroup_mul_one p n
  inv_mul_cancel := modularPGroup_inv_mul_cancel p n

/-- Equivalence between `ModularPGroup p n` and `ZMod (p^(n-1)) × ZMod p`. -/
def modularPGroupEquivProd (p n : ℕ) : ModularPGroup p n ≃ ZMod (p ^ (n - 1)) × ZMod p where
  toFun g := (g.fst, g.snd)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (p n : ℕ) [NeZero p] : Fintype (ModularPGroup p n) :=
  letI : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (NeZero.ne p)⟩
  Fintype.ofEquiv (ZMod (p ^ (n - 1)) × ZMod p) (modularPGroupEquivProd p n).symm

end ModularPGroupDefs

section SemidihedralGroupDefs

/-- The semidihedral `2`-group `SD_{2^n}` of order `2^n` (`n ≥ 4`), represented on
`ZMod (2^(n-1)) × ZMod 2` with `y x y⁻¹ = x^(2^(n-2) - 1)`.
For `n < 4`, the twist defaults to `1` so the `Group` instance holds unconditionally. -/
structure SemidihedralGroup (n : ℕ) where
  fst : ZMod (2 ^ (n - 1))
  snd : ZMod 2
  deriving DecidableEq

@[ext]
theorem SemidihedralGroup.ext {n : ℕ} {x y : SemidihedralGroup n}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h₁; cases h₂; rfl

/-- The twisting multiplier `sdTwist n b ∈ ZMod (2^(n-1))`: `1` if `b = 0`, and
`2^(n-2) - 1` if `b = 1` and `n ≥ 4`. -/
def sdTwist (n : ℕ) (b : ZMod 2) : ZMod (2 ^ (n - 1)) :=
  if b = 0 then 1
  else if 4 ≤ n then ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) - 1
  else 1

theorem sdTwist_zero (n : ℕ) : sdTwist n 0 = 1 :=
  ite_eq_left_iff.mpr (fun h => absurd rfl h)

theorem sdTwist_sq {n : ℕ} (hn : 4 ≤ n) :
    (((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) - 1) *
      (((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) - 1) = 1 := by
  have hn3 : 3 ≤ n := Nat.le_trans (Nat.le_succ 3) hn
  have hsq : ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) *
      ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) = 0 := pow_pred_pred_sq_eq_zero hn3
  have h2 : ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) +
      ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) = 0 := by
    have hmul : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) :=
      pow_mul_pred_pred (Nat.le_trans (Nat.le_succ 2) hn3)
    rw [← two_mul, show (2 : ZMod (2 ^ (n - 1))) = ((2 : ℕ) : ZMod (2 ^ (n - 1))) from rfl,
      ← Nat.cast_mul, hmul, ZMod.natCast_self]
  set t : ZMod (2 ^ (n - 1)) := ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1)))
  calc
    (t - 1) * (t - 1) = t * t - (t + t) + 1 := by
      rw [sub_mul, mul_sub, mul_one, one_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_assoc, ← add_assoc (-t) (-t) 1, ← neg_add]
    _ = 1 := by rw [hsq, h2, sub_zero, zero_add]

theorem sdTwist_add (n : ℕ) (b₁ b₂ : ZMod 2) :
    sdTwist n (b₁ + b₂) = sdTwist n b₁ * sdTwist n b₂ := by
  rcases zmod_two_eq_zero_or_one b₁ with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b₂ with rfl | rfl
  · change sdTwist n 0 = sdTwist n 0 * sdTwist n 0; rw [sdTwist_zero, mul_one]
  · change sdTwist n 1 = sdTwist n 0 * sdTwist n 1; rw [sdTwist_zero, one_mul]
  · change sdTwist n 1 = sdTwist n 1 * sdTwist n 0; rw [sdTwist_zero, mul_one]
  · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h11, sdTwist_zero]
    unfold sdTwist
    rw [ite_eq_right (fun h => absurd h one_ne_zero)]
    split_ifs with hn
    · exact (sdTwist_sq hn).symm
    · rw [mul_one]

theorem semidihedral_mul_assoc (n : ℕ) (g₁ g₂ g₃ : SemidihedralGroup n) :
    SemidihedralGroup.mk
        ((g₁.fst + g₂.fst * sdTwist n g₁.snd) + g₃.fst * sdTwist n (g₁.snd + g₂.snd))
        ((g₁.snd + g₂.snd) + g₃.snd) =
      SemidihedralGroup.mk
        (g₁.fst + (g₂.fst + g₃.fst * sdTwist n g₂.snd) * sdTwist n g₁.snd)
        (g₁.snd + (g₂.snd + g₃.snd)) :=
  SemidihedralGroup.ext
    (by rw [sdTwist_add, add_mul, add_assoc, mul_assoc,
      mul_comm (sdTwist n g₁.snd) (sdTwist n g₂.snd)])
    (add_assoc g₁.snd g₂.snd g₃.snd)

theorem semidihedral_one_mul (n : ℕ) (g : SemidihedralGroup n) :
    SemidihedralGroup.mk (0 + g.fst * sdTwist n 0) (0 + g.snd) = g :=
  SemidihedralGroup.ext (by rw [sdTwist_zero, mul_one, zero_add]) (zero_add g.snd)

theorem semidihedral_mul_one (n : ℕ) (g : SemidihedralGroup n) :
    SemidihedralGroup.mk (g.fst + 0 * sdTwist n g.snd) (g.snd + 0) = g :=
  SemidihedralGroup.ext (by rw [zero_mul, add_zero]) (add_zero g.snd)

theorem semidihedral_inv_mul_cancel (n : ℕ) (g : SemidihedralGroup n) :
    SemidihedralGroup.mk (-(g.fst * sdTwist n g.snd) + g.fst * sdTwist n g.snd)
      (g.snd + g.snd) = ⟨0, 0⟩ :=
  SemidihedralGroup.ext (neg_add_cancel _) (zmod_two_add_self g.snd)

instance (n : ℕ) : Group (SemidihedralGroup n) where
  one := ⟨0, 0⟩
  mul g₁ g₂ := ⟨g₁.fst + g₂.fst * sdTwist n g₁.snd, g₁.snd + g₂.snd⟩
  inv g := ⟨-(g.fst * sdTwist n g.snd), g.snd⟩
  mul_assoc := semidihedral_mul_assoc n
  one_mul := semidihedral_one_mul n
  mul_one := semidihedral_mul_one n
  inv_mul_cancel := semidihedral_inv_mul_cancel n

/-- Equivalence between `SemidihedralGroup n` and `ZMod (2^(n-1)) × ZMod 2`. -/
def semidihedralEquivProd (n : ℕ) : SemidihedralGroup n ≃ ZMod (2 ^ (n - 1)) × ZMod 2 where
  toFun g := (g.fst, g.snd)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : Fintype (SemidihedralGroup n) :=
  letI : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero (n - 1) two_ne_zero⟩
  Fintype.ofEquiv (ZMod (2 ^ (n - 1)) × ZMod 2) (semidihedralEquivProd n).symm

end SemidihedralGroupDefs

section CoprimeMetacyclicDefs

/-- Explicit split metacyclic group model `ℤ/uℤ ⋊_r ℤ/vℤ` with conjugation action
`b · a = r ^ b · a` when `r ^ v = 1` and `0 < v`, and trivial action otherwise so that the
`Group` instance holds unconditionally. -/
structure CoprimeMetacyclic (u v : ℕ) (r : (ZMod u)ˣ) where
  fst : ZMod u
  snd : ZMod v
  deriving DecidableEq

@[ext]
theorem CoprimeMetacyclic.ext {u v : ℕ} {r : (ZMod u)ˣ} {x y : CoprimeMetacyclic u v r}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h₁; cases h₂; rfl

/-- The twisting multiplier `r ^ b.val` in `(ZMod u)ˣ` when `r ^ v = 1` and `0 < v`, else `1`. -/
def metacyclicTwist (u v : ℕ) (r : (ZMod u)ˣ) (b : ZMod v) : (ZMod u)ˣ :=
  if r ^ v = 1 ∧ 0 < v then r ^ b.val else 1

theorem metacyclicTwist_zero (u v : ℕ) (r : (ZMod u)ˣ) : metacyclicTwist u v r 0 = 1 := by
  unfold metacyclicTwist
  split_ifs
  · rw [ZMod.val_zero, pow_zero]
  · rfl

theorem metacyclicTwist_add (u v : ℕ) (r : (ZMod u)ˣ) (b₁ b₂ : ZMod v) :
    metacyclicTwist u v r (b₁ + b₂) = metacyclicTwist u v r b₁ * metacyclicTwist u v r b₂ := by
  unfold metacyclicTwist
  split_ifs with h
  · have : NeZero v := ⟨h.2.ne'⟩
    rw [ZMod.val_add, pow_mod_of_pow_eq_one_challenge h.1, pow_add]
  · rw [mul_one]

theorem coprimeMetacyclic_mul_assoc (u v : ℕ) (r : (ZMod u)ˣ)
    (g₁ g₂ g₃ : CoprimeMetacyclic u v r) :
    (CoprimeMetacyclic.mk
        ((g₁.fst + (metacyclicTwist u v r g₁.snd : ZMod u) * g₂.fst) +
          (metacyclicTwist u v r (g₁.snd + g₂.snd) : ZMod u) * g₃.fst)
        ((g₁.snd + g₂.snd) + g₃.snd) : CoprimeMetacyclic u v r) =
      CoprimeMetacyclic.mk
        (g₁.fst + (metacyclicTwist u v r g₁.snd : ZMod u) *
          (g₂.fst + (metacyclicTwist u v r g₂.snd : ZMod u) * g₃.fst))
        (g₁.snd + (g₂.snd + g₃.snd)) :=
  CoprimeMetacyclic.ext
    (by rw [metacyclicTwist_add, Units.val_mul, mul_add, add_assoc, mul_assoc])
    (add_assoc g₁.snd g₂.snd g₃.snd)

theorem coprimeMetacyclic_one_mul (u v : ℕ) (r : (ZMod u)ˣ) (g : CoprimeMetacyclic u v r) :
    (CoprimeMetacyclic.mk (0 + (metacyclicTwist u v r 0 : ZMod u) * g.fst) (0 + g.snd) :
      CoprimeMetacyclic u v r) = g :=
  CoprimeMetacyclic.ext
    (by rw [metacyclicTwist_zero, Units.val_one, one_mul, zero_add]) (zero_add g.snd)

theorem coprimeMetacyclic_mul_one (u v : ℕ) (r : (ZMod u)ˣ) (g : CoprimeMetacyclic u v r) :
    (CoprimeMetacyclic.mk (g.fst + (metacyclicTwist u v r g.snd : ZMod u) * 0) (g.snd + 0) :
      CoprimeMetacyclic u v r) = g :=
  CoprimeMetacyclic.ext (by rw [mul_zero, add_zero]) (add_zero g.snd)

theorem coprimeMetacyclic_inv_mul_cancel (u v : ℕ) (r : (ZMod u)ˣ)
    (g : CoprimeMetacyclic u v r) :
    (CoprimeMetacyclic.mk
        (-((metacyclicTwist u v r (-g.snd) : ZMod u) * g.fst) +
          (metacyclicTwist u v r (-g.snd) : ZMod u) * g.fst)
        (-g.snd + g.snd) : CoprimeMetacyclic u v r) = ⟨0, 0⟩ :=
  CoprimeMetacyclic.ext (neg_add_cancel _) (neg_add_cancel g.snd)

instance (u v : ℕ) (r : (ZMod u)ˣ) : Group (CoprimeMetacyclic u v r) where
  one := ⟨0, 0⟩
  mul g₁ g₂ := ⟨g₁.fst + (metacyclicTwist u v r g₁.snd : ZMod u) * g₂.fst, g₁.snd + g₂.snd⟩
  inv g := ⟨-((metacyclicTwist u v r (-g.snd) : ZMod u) * g.fst), -g.snd⟩
  mul_assoc := coprimeMetacyclic_mul_assoc u v r
  one_mul := coprimeMetacyclic_one_mul u v r
  mul_one := coprimeMetacyclic_mul_one u v r
  inv_mul_cancel := coprimeMetacyclic_inv_mul_cancel u v r

/-- Underlying equivalence between `CoprimeMetacyclic u v r` and `ZMod u × ZMod v`. -/
def coprimeMetacyclicEquivProd (u v : ℕ) (r : (ZMod u)ˣ) :
    CoprimeMetacyclic u v r ≃ ZMod u × ZMod v where
  toFun g := (g.fst, g.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (u v : ℕ) (r : (ZMod u)ˣ) [NeZero u] [NeZero v] :
    Fintype (CoprimeMetacyclic u v r) :=
  Fintype.ofEquiv (ZMod u × ZMod v) (coprimeMetacyclicEquivProd u v r).symm

/-- Canonical unit `2 ∈ (ZMod 5)ˣ` of multiplicative order `4`. -/
def zmodFiveUnitTwo : (ZMod 5)ˣ := Units.mkOfMulEqOne 2 3 rfl

end CoprimeMetacyclicDefs

section VFourSemidirectDefs

/-- Underlying map of the order-`3` automorphism cycling the non-identity elements of `V₄`. -/
def vfourCycleFun (x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (x.2, x.1 * x.2)

/-- Inverse map of `vfourCycleFun` on `V₄`. -/
def vfourCycleInvFun (x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (x.1 * x.2, x.1)

theorem vfourCycle_left_inv : Function.LeftInverse vfourCycleInvFun vfourCycleFun := fun x =>
  Prod.ext (by change x.2 * (x.1 * x.2) = x.1
               rw [mul_comm x.1 x.2, ← mul_assoc, multiplicative_zmod_two_mul_self, one_mul]) rfl

theorem vfourCycle_right_inv : Function.RightInverse vfourCycleInvFun vfourCycleFun := fun x =>
  Prod.ext rfl (by change (x.1 * x.2) * x.1 = x.2
                   rw [mul_comm x.1 x.2, mul_assoc, multiplicative_zmod_two_mul_self, mul_one])

theorem vfourCycle_map_mul (x y : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    vfourCycleFun (x * y) = vfourCycleFun x * vfourCycleFun y :=
  Prod.ext rfl (mul_mul_mul_comm x.1 y.1 x.2 y.2)

/-- The canonical order-`3` automorphism of `V₄`. -/
def vfourCycle : MulAut (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) where
  toFun := vfourCycleFun
  invFun := vfourCycleInvFun
  left_inv := vfourCycle_left_inv
  right_inv := vfourCycle_right_inv
  map_mul' := vfourCycle_map_mul

theorem vfourCycle_pow_three : vfourCycle ^ 3 = 1 := by
  apply MulEquiv.ext; intro x
  change vfourCycleFun (vfourCycleFun (vfourCycleFun x)) = x
  apply Prod.ext
  · change x.2 * (x.1 * x.2) = x.1
    rw [mul_comm x.1 x.2, ← mul_assoc, multiplicative_zmod_two_mul_self, one_mul]
  · change (x.1 * x.2) * (x.2 * (x.1 * x.2)) = x.2
    rw [mul_comm x.1 x.2, ← mul_assoc x.2 x.2 x.1, multiplicative_zmod_two_mul_self, one_mul,
      mul_assoc, multiplicative_zmod_two_mul_self, mul_one]

/-- Explicit semidirect product `V₄ ⋊ Z_m` where the generator of `Z_m` acts by the `3`-cycle
`vfourCycle` on `V₄` whenever `3 ∣ m` and `0 < m` (and trivially otherwise). -/
structure VFourSemidirectOdd (m : ℕ) where
  fst : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  snd : Multiplicative (ZMod m)
  deriving DecidableEq

@[ext]
theorem VFourSemidirectOdd.ext {m : ℕ} {x y : VFourSemidirectOdd m}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h₁; cases h₂; rfl

/-- The sharp boundary family `V₄ ⋊ Z_{3^k}` (`k ≥ 1`) realizing `gaussFun = 7 / 2`. -/
abbrev VFourSemidirectThreePow (k : ℕ) := VFourSemidirectOdd (3 ^ k)

/-- Conjugation twist of `Z_m` on `V₄` inside `VFourSemidirectOdd m`. -/
def vfourTwist (m : ℕ) (b : Multiplicative (ZMod m)) :
    MulAut (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
  if 3 ∣ m ∧ 0 < m then vfourCycle ^ (Multiplicative.toAdd b).val else 1

theorem vfourTwist_one (m : ℕ) : vfourTwist m 1 = 1 := by
  unfold vfourTwist
  split_ifs
  · change vfourCycle ^ (0 : ZMod m).val = 1; rw [ZMod.val_zero, pow_zero]
  · rfl

theorem vfourTwist_mul (m : ℕ) (b₁ b₂ : Multiplicative (ZMod m)) :
    vfourTwist m (b₁ * b₂) = vfourTwist m b₁ * vfourTwist m b₂ := by
  unfold vfourTwist
  split_ifs with h
  · have : NeZero m := ⟨h.2.ne'⟩
    have hm_pow : vfourCycle ^ m = 1 := by
      rcases h.1 with ⟨t, ht⟩; rw [ht, pow_mul, vfourCycle_pow_three, one_pow]
    change vfourCycle ^ (Multiplicative.toAdd b₁ + Multiplicative.toAdd b₂).val = _
    rw [ZMod.val_add, pow_mod_of_pow_eq_one_challenge hm_pow, pow_add]
  · rw [mul_one]

theorem vfourSemidirectOdd_mul_assoc (m : ℕ) (g₁ g₂ g₃ : VFourSemidirectOdd m) :
    VFourSemidirectOdd.mk
        ((g₁.fst * vfourTwist m g₁.snd g₂.fst) * vfourTwist m (g₁.snd * g₂.snd) g₃.fst)
        ((g₁.snd * g₂.snd) * g₃.snd) =
      VFourSemidirectOdd.mk
        (g₁.fst * vfourTwist m g₁.snd (g₂.fst * vfourTwist m g₂.snd g₃.fst))
        (g₁.snd * (g₂.snd * g₃.snd)) :=
  VFourSemidirectOdd.ext (by rw [vfourTwist_mul, map_mul, mul_assoc]; rfl)
    (mul_assoc g₁.snd g₂.snd g₃.snd)

theorem vfourSemidirectOdd_one_mul (m : ℕ) (g : VFourSemidirectOdd m) :
    VFourSemidirectOdd.mk (1 * vfourTwist m 1 g.fst) (1 * g.snd) = g :=
  VFourSemidirectOdd.ext (by rw [vfourTwist_one, one_mul]; rfl) (one_mul g.snd)

theorem vfourSemidirectOdd_mul_one (m : ℕ) (g : VFourSemidirectOdd m) :
    VFourSemidirectOdd.mk (g.fst * vfourTwist m g.snd 1) (g.snd * 1) = g :=
  VFourSemidirectOdd.ext (by rw [map_one, mul_one]) (mul_one g.snd)

theorem vfourSemidirectOdd_inv_mul_cancel (m : ℕ) (g : VFourSemidirectOdd m) :
    VFourSemidirectOdd.mk (vfourTwist m g.snd⁻¹ g.fst⁻¹ * vfourTwist m g.snd⁻¹ g.fst)
      (g.snd⁻¹ * g.snd) = ⟨1, 1⟩ :=
  VFourSemidirectOdd.ext (by rw [← map_mul, inv_mul_cancel, map_one]) (inv_mul_cancel g.snd)

instance (m : ℕ) : Group (VFourSemidirectOdd m) where
  one := ⟨1, 1⟩
  mul g₁ g₂ := ⟨g₁.fst * vfourTwist m g₁.snd g₂.fst, g₁.snd * g₂.snd⟩
  inv g := ⟨vfourTwist m g.snd⁻¹ g.fst⁻¹, g.snd⁻¹⟩
  mul_assoc := vfourSemidirectOdd_mul_assoc m
  one_mul := vfourSemidirectOdd_one_mul m
  mul_one := vfourSemidirectOdd_mul_one m
  inv_mul_cancel := vfourSemidirectOdd_inv_mul_cancel m

/-- Underlying equivalence between `VFourSemidirectOdd m` and `V₄ × Multiplicative (ZMod m)`. -/
def vfourSemidirectOddEquivProd (m : ℕ) :
    VFourSemidirectOdd m ≃
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) × Multiplicative (ZMod m) where
  toFun g := (g.fst, g.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (m : ℕ) [NeZero m] : Fintype (VFourSemidirectOdd m) :=
  Fintype.ofEquiv
    ((Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) × Multiplicative (ZMod m))
    (vfourSemidirectOddEquivProd m).symm

end VFourSemidirectDefs

section QEightSemidirectDefs

/-- Underlying map of the order-`3` automorphism cycling `i ↦ j ↦ k ↦ i` in `QuaternionGroup 2`. -/
def q8CycleFun : QuaternionGroup 2 → QuaternionGroup 2
  | QuaternionGroup.a i =>
      if i = 0 then QuaternionGroup.a 0 else if i = 1 then QuaternionGroup.xa 0
      else if i = 2 then QuaternionGroup.a 2 else QuaternionGroup.xa 2
  | QuaternionGroup.xa j =>
      if j = 0 then QuaternionGroup.xa 3 else if j = 1 then QuaternionGroup.a 3
      else if j = 2 then QuaternionGroup.xa 1 else QuaternionGroup.a 1

/-- Inverse map of `q8CycleFun` on `QuaternionGroup 2`. -/
def q8CycleInvFun : QuaternionGroup 2 → QuaternionGroup 2
  | QuaternionGroup.a i =>
      if i = 0 then QuaternionGroup.a 0 else if i = 1 then QuaternionGroup.xa 3
      else if i = 2 then QuaternionGroup.a 2 else QuaternionGroup.xa 1
  | QuaternionGroup.xa j =>
      if j = 0 then QuaternionGroup.a 1 else if j = 1 then QuaternionGroup.xa 2
      else if j = 2 then QuaternionGroup.a 3 else QuaternionGroup.xa 0

theorem q8Cycle_left_inv : Function.LeftInverse q8CycleInvFun q8CycleFun := by
  intro x
  cases x with
  | a i => rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;> rfl
  | xa j => rcases zmod_four_cases j with rfl | rfl | rfl | rfl <;> rfl

theorem q8Cycle_right_inv : Function.RightInverse q8CycleInvFun q8CycleFun := by
  intro x
  cases x with
  | a i => rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;> rfl
  | xa j => rcases zmod_four_cases j with rfl | rfl | rfl | rfl <;> rfl

theorem q8Cycle_map_mul (x y : QuaternionGroup 2) :
    q8CycleFun (x * y) = q8CycleFun x * q8CycleFun y := by
  cases x with
  | a i => cases y with
    | a k => rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;>
        rcases zmod_four_cases k with rfl | rfl | rfl | rfl <;> rfl
    | xa k => rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;>
        rcases zmod_four_cases k with rfl | rfl | rfl | rfl <;> rfl
  | xa j => cases y with
    | a k => rcases zmod_four_cases j with rfl | rfl | rfl | rfl <;>
        rcases zmod_four_cases k with rfl | rfl | rfl | rfl <;> rfl
    | xa k => rcases zmod_four_cases j with rfl | rfl | rfl | rfl <;>
        rcases zmod_four_cases k with rfl | rfl | rfl | rfl <;> rfl

/-- The canonical order-`3` automorphism of `Q₈ = QuaternionGroup 2`. -/
def q8Cycle : MulAut (QuaternionGroup 2) where
  toFun := q8CycleFun
  invFun := q8CycleInvFun
  left_inv := q8Cycle_left_inv
  right_inv := q8Cycle_right_inv
  map_mul' := q8Cycle_map_mul

theorem q8Cycle_pow_three : q8Cycle ^ 3 = 1 := by
  apply MulEquiv.ext; intro x
  change q8CycleFun (q8CycleFun (q8CycleFun x)) = x
  cases x with
  | a i => rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;> rfl
  | xa j => rcases zmod_four_cases j with rfl | rfl | rfl | rfl <;> rfl

/-- Explicit semidirect product `Q₈ ⋊ Z_m` where the generator of `Z_m` acts by the order-`3`
automorphism `q8Cycle` on `Q₈` whenever `3 ∣ m` and `0 < m` (and trivially otherwise). -/
structure QEightSemidirectOdd (m : ℕ) where
  fst : QuaternionGroup 2
  snd : Multiplicative (ZMod m)
  deriving DecidableEq

@[ext]
theorem QEightSemidirectOdd.ext {m : ℕ} {x y : QEightSemidirectOdd m}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h₁; cases h₂; rfl

/-- The sharp boundary family `Q₈ ⋊ Z_{3^k}` (`k ≥ 1`) realizing `gaussFun = 3`. -/
abbrev QEightSemidirectThreePow (k : ℕ) := QEightSemidirectOdd (3 ^ k)

/-- Conjugation twist of `Z_m` on `Q₈` inside `QEightSemidirectOdd m`. -/
def q8Twist (m : ℕ) (b : Multiplicative (ZMod m)) : MulAut (QuaternionGroup 2) :=
  if 3 ∣ m ∧ 0 < m then q8Cycle ^ (Multiplicative.toAdd b).val else 1

theorem q8Twist_one (m : ℕ) : q8Twist m 1 = 1 := by
  unfold q8Twist
  split_ifs
  · change q8Cycle ^ (0 : ZMod m).val = 1; rw [ZMod.val_zero, pow_zero]
  · rfl

theorem q8Twist_mul (m : ℕ) (b₁ b₂ : Multiplicative (ZMod m)) :
    q8Twist m (b₁ * b₂) = q8Twist m b₁ * q8Twist m b₂ := by
  unfold q8Twist
  split_ifs with h
  · have : NeZero m := ⟨h.2.ne'⟩
    have hm_pow : q8Cycle ^ m = 1 := by
      rcases h.1 with ⟨t, ht⟩; rw [ht, pow_mul, q8Cycle_pow_three, one_pow]
    change q8Cycle ^ (Multiplicative.toAdd b₁ + Multiplicative.toAdd b₂).val = _
    rw [ZMod.val_add, pow_mod_of_pow_eq_one_challenge hm_pow, pow_add]
  · rw [mul_one]

theorem qeightSemidirectOdd_mul_assoc (m : ℕ) (g₁ g₂ g₃ : QEightSemidirectOdd m) :
    QEightSemidirectOdd.mk
        ((g₁.fst * q8Twist m g₁.snd g₂.fst) * q8Twist m (g₁.snd * g₂.snd) g₃.fst)
        ((g₁.snd * g₂.snd) * g₃.snd) =
      QEightSemidirectOdd.mk
        (g₁.fst * q8Twist m g₁.snd (g₂.fst * q8Twist m g₂.snd g₃.fst))
        (g₁.snd * (g₂.snd * g₃.snd)) :=
  QEightSemidirectOdd.ext (by rw [q8Twist_mul, map_mul, mul_assoc]; rfl)
    (mul_assoc g₁.snd g₂.snd g₃.snd)

theorem qeightSemidirectOdd_one_mul (m : ℕ) (g : QEightSemidirectOdd m) :
    QEightSemidirectOdd.mk (1 * q8Twist m 1 g.fst) (1 * g.snd) = g :=
  QEightSemidirectOdd.ext (by rw [q8Twist_one, one_mul]; rfl) (one_mul g.snd)

theorem qeightSemidirectOdd_mul_one (m : ℕ) (g : QEightSemidirectOdd m) :
    QEightSemidirectOdd.mk (g.fst * q8Twist m g.snd 1) (g.snd * 1) = g :=
  QEightSemidirectOdd.ext (by rw [map_one, mul_one]) (mul_one g.snd)

theorem qeightSemidirectOdd_inv_mul_cancel (m : ℕ) (g : QEightSemidirectOdd m) :
    QEightSemidirectOdd.mk (q8Twist m g.snd⁻¹ g.fst⁻¹ * q8Twist m g.snd⁻¹ g.fst)
      (g.snd⁻¹ * g.snd) = ⟨1, 1⟩ :=
  QEightSemidirectOdd.ext (by rw [← map_mul, inv_mul_cancel, map_one]) (inv_mul_cancel g.snd)

instance (m : ℕ) : Group (QEightSemidirectOdd m) where
  one := ⟨1, 1⟩
  mul g₁ g₂ := ⟨g₁.fst * q8Twist m g₁.snd g₂.fst, g₁.snd * g₂.snd⟩
  inv g := ⟨q8Twist m g.snd⁻¹ g.fst⁻¹, g.snd⁻¹⟩
  mul_assoc := qeightSemidirectOdd_mul_assoc m
  one_mul := qeightSemidirectOdd_one_mul m
  mul_one := qeightSemidirectOdd_mul_one m
  inv_mul_cancel := qeightSemidirectOdd_inv_mul_cancel m

/-- Underlying equivalence between `QEightSemidirectOdd m` and
`QuaternionGroup 2 × Multiplicative (ZMod m)`. -/
def qeightSemidirectOddEquivProd (m : ℕ) :
    QEightSemidirectOdd m ≃ QuaternionGroup 2 × Multiplicative (ZMod m) where
  toFun g := (g.fst, g.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (m : ℕ) [NeZero m] : Fintype (QEightSemidirectOdd m) :=
  Fintype.ofEquiv (QuaternionGroup 2 × Multiplicative (ZMod m))
    (qeightSemidirectOddEquivProd m).symm

end QEightSemidirectDefs

section HeadlineTheorems

/-! ### Finite `p`-groups and nilpotent groups -/

/-- Complete classification of finite `p`-groups with `gaussFun P < 3`. -/
theorem pgroup_gaussFun_lt_three_classification {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P) :
    gaussFun P < 3 ↔
      IsCyclic P ∨
      (p = 2 ∧ ∃ k ≥ 1, Nonempty (P ≃* Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2))) ∨
      (p = 2 ∧ ∃ n ≥ 4, Nonempty (P ≃* ModularPGroup 2 n)) := by
  sorry

/-- No finite `p`-group attains `gaussFun P = 3`. -/
theorem pgroup_gaussFun_not_three {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P) :
    gaussFun P ≠ 3 := by
  sorry

/-- Every noncyclic odd-order finite `p`-group satisfies `37 / 9 ≤ gaussFun P`. -/
theorem odd_pgroup_noncyclic_gaussFun_ge_thirtyseven_ninths {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P) (hnc : ¬ IsCyclic P) :
    (37 : ℚ) / 9 ≤ gaussFun P := by
  sorry

/-- Every finite `2`-group containing a normal elementary abelian subgroup of order `8`
satisfies `137 / 32 ≤ gaussFun P`. -/
theorem twoGroup_normal_elemAb_three_gaussFun_ge_bound {P : Type*} [Group P] [Fintype P]
    (hP : IsPGroup 2 P) (E : Subgroup P) [E.Normal]
    (hE : Nonempty (E ≃* (Fin 3 → Multiplicative (ZMod 2)))) :
    (137 : ℚ) / 32 ≤ gaussFun P := by
  sorry

/-- Complete classification of finite nilpotent groups with `gaussFun G < 3`. -/
theorem nilpotent_gaussFun_lt_three_classification {G : Type*} [Group G] [Fintype G]
    [Group.IsNilpotent G] :
    gaussFun G < 3 ↔
      IsCyclic G ∨
      (∃ k ≥ 1, ∃ m ≥ 1, Odd m ∧
        Nonempty (G ≃* (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)) ×
          Multiplicative (ZMod m))) ∨
      (∃ n ≥ 4, ∃ m ≥ 1, Odd m ∧
        Nonempty (G ≃* ModularPGroup 2 n × Multiplicative (ZMod m))) := by
  sorry

/-- Exact value set below `3` on finite nilpotent groups: every value is `1` or `3 - 1 / 2 ^ k`
for some `k ≥ 1`. -/
theorem nilpotent_gaussFun_values_below_three {G : Type*} [Group G] [Fintype G]
    [Group.IsNilpotent G] (hlt : gaussFun G < 3) :
    gaussFun G = 1 ∨ ∃ k ≥ 1, gaussFun G = 3 - 1 / (2 : ℚ) ^ k := by
  sorry

/-! ### All-Sylow-cyclic (`Z`-) groups -/

/-- No all-Sylow-cyclic finite group has Gauss function value in `(2, 3) ∪ (3, 4)`. -/
theorem allSylowCyclic_gaussFun_no_gap_lt_four {G : Type*} [Group G] [Fintype G]
    (hG : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) :
    gaussFun G = 1 ∨ gaussFun G = 2 ∨ gaussFun G = 3 ∨ (4 : ℚ) ≤ gaussFun G := by
  sorry

/-- Exact classification of all-Sylow-cyclic finite groups with `gaussFun G < 3`. -/
theorem allSylowCyclic_gaussFun_lt_three_classification {G : Type*} [Group G] [Fintype G]
    (hG : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) :
    gaussFun G < 3 ↔
      IsCyclic G ∨
        ∃ k ≥ 1, ∃ m ≥ 1, Nat.Coprime m 6 ∧
          Nonempty (G ≃* CoprimeMetacyclic 3 (2 ^ k) (-1) × Multiplicative (ZMod m)) := by
  sorry

/-- Exact characterization of all-Sylow-cyclic finite groups with `gaussFun G = 2`. -/
theorem allSylowCyclic_gaussFun_eq_two_classification {G : Type*} [Group G] [Fintype G]
    (hG : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) :
    gaussFun G = 2 ↔
      ∃ k ≥ 1, ∃ m ≥ 1, Nat.Coprime m 6 ∧
        Nonempty (G ≃* CoprimeMetacyclic 3 (2 ^ k) (-1) × Multiplicative (ZMod m)) := by
  sorry

/-- Exact characterization of all-Sylow-cyclic finite groups with `gaussFun G = 3`. -/
theorem allSylowCyclic_gaussFun_eq_three_classification {G : Type*} [Group G] [Fintype G]
    (hG : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) :
    gaussFun G = 3 ↔
      (∃ p q k m : ℕ, p.Prime ∧ q.Prime ∧ p = 2 * q + 1 ∧ 1 ≤ k ∧ 1 ≤ m ∧
        Nat.Coprime m (p * q) ∧
        ∃ r : (ZMod p)ˣ, orderOf r = q ∧
          Nonempty (G ≃* CoprimeMetacyclic p (q ^ k) r × Multiplicative (ZMod m))) ∨
      (∃ k m : ℕ, 2 ≤ k ∧ 1 ≤ m ∧ Nat.Coprime m 10 ∧
        Nonempty (G ≃* CoprimeMetacyclic 5 (2 ^ k) zmodFiveUnitTwo × Multiplicative (ZMod m))) := by
  sorry

/-! ### Coprime semidirect products -/

/-- Exact monotonicity of `gaussFun` for internal coprime semidirect products. -/
theorem coprime_semidirect_gaussFun_mono {G : Type*} [Group G] [Fintype G]
    (K P : Subgroup G) [K.Normal] [Fintype K] [Fintype P]
    (hinf : K ⊓ P = ⊥) (hsup : K ⊔ P = ⊤)
    (hcop : Nat.Coprime (Fintype.card K) (Fintype.card P)) :
    gaussFun P ≤ gaussFun G := by
  sorry

/-- Exact monotonicity of `gaussFun` for external coprime semidirect products. -/
theorem coprime_semidirectProduct_gaussFun_mono {N H : Type*}
    [Group N] [Fintype N] [Group H] [Fintype H]
    (φ : H →* MulAut N) [Fintype (SemidirectProduct N H φ)]
    (hcop : Nat.Coprime (Fintype.card N) (Fintype.card H)) :
    gaussFun H ≤ gaussFun (SemidirectProduct N H φ) := by
  sorry

/-- Strict lower bound `3 < gaussFun G` for coprime semidirect products `G = K ⋊ P` where
`P` is a noncyclic `p`-group acting nontrivially on `K`. -/
theorem coprime_semidirect_nontrivial_action_gt_three
    {G : Type*} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (K P : Subgroup G) [K.Normal] [Fintype K] [Fintype P]
    (hP : IsPGroup p P) (hPnc : ¬ IsCyclic P)
    (hinf : K ⊓ P = ⊥) (hsup : K ⊔ P = ⊤)
    (hcop : Nat.Coprime (Fintype.card K) (Fintype.card P))
    (hact : ¬ ∀ k ∈ K, ∀ x ∈ P, x * k = k * x) :
    (3 : ℚ) < gaussFun G := by
  sorry

/-! ### Cyclic-maximal Sylow `2`-subgroups -/

/-- Every finite group whose Sylow `2`-subgroup is `Z_{2^k} × Z_2` (`k ≥ 2`) or
`ModularPGroup 2 n` (`n ≥ 4`) admits a normal `2`-complement. -/
theorem automatic_normal_two_complement_twoPowMulTwo_or_modular
    {G : Type*} [Group G] [Fintype G] (P : Sylow 2 G)
    (hP : (∃ k : ℕ, 2 ≤ k ∧
            Nonempty (P ≃* (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)))) ∨
          (∃ n : ℕ, 4 ≤ n ∧ Nonempty (P ≃* ModularPGroup 2 n))) :
    ∃ K : Subgroup G, K.Normal ∧ K.IsComplement' (P : Subgroup G) ∧ Odd (Nat.card K) := by
  sorry

/-- Lower bound `3 ≤ gaussFun G` when `G` has no normal `2`-complement and its Sylow
`2`-subgroup is any cyclic-maximal noncyclic `2`-group. -/
theorem no_normal_two_complement_cyclicMaximal_sylowTwo_ge_three
    {G : Type*} [Group G] [Fintype G] (P : Sylow 2 G)
    (hno : ¬ ∃ K : Subgroup G, K.Normal ∧ K.IsComplement' (P : Subgroup G) ∧ Odd (Nat.card K))
    (hP : Nonempty (P ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∨
          (∃ k : ℕ, 2 ≤ k ∧
            Nonempty (P ≃* (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)))) ∨
          (∃ n : ℕ, 4 ≤ n ∧ Nonempty (P ≃* ModularPGroup 2 n)) ∨
          (∃ n : ℕ, 3 ≤ n ∧ Nonempty (P ≃* DihedralGroup (2 ^ (n - 1)))) ∨
          (∃ n : ℕ, 3 ≤ n ∧ Nonempty (P ≃* QuaternionGroup (2 ^ (n - 2)))) ∨
          (∃ n : ℕ, 4 ≤ n ∧ Nonempty (P ≃* SemidihedralGroup n))) :
    (3 : ℚ) ≤ gaussFun G := by
  sorry

/-- Unconditional lower bound `3 ≤ gaussFun G` whenever the Sylow `2`-subgroup of `G` is
dihedral (`n ≥ 3`), generalized quaternion (`n ≥ 3`), or semidihedral (`n ≥ 4`). -/
theorem dihedral_quaternion_semidihedral_sylowTwo_ge_three
    {G : Type*} [Group G] [Fintype G] (P : Sylow 2 G)
    (hP : (∃ n : ℕ, 3 ≤ n ∧ Nonempty (P ≃* DihedralGroup (2 ^ (n - 1)))) ∨
          (∃ n : ℕ, 3 ≤ n ∧ Nonempty (P ≃* QuaternionGroup (2 ^ (n - 2)))) ∨
          (∃ n : ℕ, 4 ≤ n ∧ Nonempty (P ≃* SemidihedralGroup n))) :
    (3 : ℚ) ≤ gaussFun G := by
  sorry

/-! ### Centerless spectrum and even-order non-abelian simple groups -/

/-- Universal centerless-spectrum lower bound: `k` pairwise non-isomorphic nontrivial centerless
subgroups force `1 + k ≤ gaussFun G`. -/
theorem centerless_spectrum_ge_one_add_card {G : Type*} [Group G] [Fintype G]
    (s : Finset (Subgroup G))
    (hne : ∀ H ∈ s, H ≠ ⊥)
    (hcenter : ∀ H ∈ s, Subgroup.center H = ⊥)
    (hni : ∀ H₁ ∈ s, ∀ H₂ ∈ s, H₁ ≠ H₂ → ¬ Nonempty (H₁ ≃* H₂)) :
    1 + (s.card : ℚ) ≤ gaussFun G := by
  sorry

/-- Every finite group containing an even-order non-abelian simple subgroup satisfies
`3 ≤ gaussFun G`. -/
theorem even_simple_subgroup_ge_three {G : Type*} [Group G] [Fintype G]
    (T : Subgroup G) [Fintype T] [IsSimpleGroup T]
    (hnonab : ¬ IsMulCommutative T) (heven : Even (Fintype.card T)) :
    (3 : ℚ) ≤ gaussFun G := by
  sorry

/-- Every finite even-order non-abelian simple group satisfies `3 ≤ gaussFun G`. -/
theorem even_nonabelian_simple_ge_three {G : Type*} [Group G] [Fintype G]
    [IsSimpleGroup G] (hnonab : ¬ IsMulCommutative G) (heven : Even (Fintype.card G)) :
    (3 : ℚ) ≤ gaussFun G := by
  sorry

/-! ### Explicit sharp witness families -/

/-- Infinite family attaining `gaussFun = 2`: `Z_3 ⋊ Z_{2^k}` (`k ≥ 1`). -/
theorem witness_gaussFun_eq_two {k : ℕ} (hk : 1 ≤ k) :
    gaussFun (CoprimeMetacyclic 3 (2 ^ k) (-1)) = 2 := by
  sorry

/-- Infinite abelian family attaining `gaussFun = 3 - 2 ^ (-k)`: `Z_{2^k} × Z_2` (`k ≥ 1`). -/
theorem witness_abelian_gaussFun_eq_three_sub_inv_two_pow {k : ℕ} (hk : 1 ≤ k) :
    gaussFun (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)) =
      3 - 1 / (2 : ℚ) ^ k := by
  sorry

/-- Infinite non-abelian `2`-group family attaining `gaussFun = 3 - 2 ^ (-(n - 1))`:
`ModularPGroup 2 n` (`n ≥ 4`). -/
theorem witness_modular_gaussFun_eq_three_sub_inv_two_pow {n : ℕ} (hn : 4 ≤ n) :
    gaussFun (ModularPGroup 2 n) = 3 - 1 / (2 : ℚ) ^ (n - 1) := by
  sorry

/-- Infinite `Z`-group family attaining `gaussFun = 3`: `Z_5 ⋊ Z_{2^k}` with order-`4` action
(`k ≥ 2`). -/
theorem witness_zgroup_gaussFun_eq_three {k : ℕ} (hk : 2 ≤ k) :
    gaussFun (CoprimeMetacyclic 5 (2 ^ k) zmodFiveUnitTwo) = 3 := by
  sorry

/-- Infinite non-`Z`-group boundary family attaining `gaussFun = 3`: `Q_8 ⋊ Z_{3^k}` (`k ≥ 1`). -/
theorem witness_qeight_semidirect_gaussFun_eq_three {k : ℕ} (hk : 1 ≤ k) :
    gaussFun (QEightSemidirectThreePow k) = 3 := by
  sorry

/-- Infinite boundary family attaining `gaussFun = 7 / 2`: `V_4 ⋊ Z_{3^k}` (`k ≥ 1`). -/
theorem witness_vfour_semidirect_gaussFun_eq_seven_halves {k : ℕ} (hk : 1 ≤ k) :
    gaussFun (VFourSemidirectThreePow k) = 7 / 2 := by
  sorry

end HeadlineTheorems

end GaussGroupFunction
