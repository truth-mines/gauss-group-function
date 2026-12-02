module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Transfer
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import GaussGroupFunction.Defs
public import GaussGroupFunction.ModularGroup
public import GaussGroupFunction.PGroupClassification
public import GaussGroupFunction.SemidirectMonotonicity
public import GaussGroupFunction.ZGroupFormula

/-!
# Cyclic-Maximal Sylow `2`-Subgroups, Coprime Semidirect Action, and Sharp Boundary Families

Proves:
1. `coprime_semidirect_nontrivial_action_gaussFun_gt_three`: for `G = K ⋊ P` with noncyclic
   `p`-group `P`, `gcd(|K|, |P|) = 1`, and nontrivial conjugation action of `P` on `K`, we have
   strictly `3 < gaussFun G`.
2. Explicit sharp boundary families `VFourSemidirectThreePow k` (`gaussFun = 7 / 2` for `k ≥ 1`)
   and `QEightSemidirectThreePow k` (`gaussFun = 3` for `k ≥ 1`), together with exact local
   normalizer-tower bounds for `V₄ ⋊ H` and `Q₈ ⋊ H` (`|H|` odd, nontrivial action).
3. Frobenius's normal `p`-complement theorem (via minimal counterexample, fusion, and transfer)
   and `exists_normal_two_complement_of_sylowTwo_twoPowMulTwo_or_modular`: any finite group whose
   Sylow `2`-subgroup is isomorphic to `Z_{2^k} × Z_2` (`k ≥ 2`) or `ModularPGroup 2 n` (`n ≥ 4`)
   automatically has a normal `2`-complement.
4. `no_normal_two_complement_cyclicMaximal_sylowTwo_gaussFun_ge_three` and the unconditional
   `dihedral_quaternion_semidihedral_sylowTwo_gaussFun_ge_three` (`3 ≤ gaussFun G`).
-/

set_option autoImplicit false

@[expose] public section

namespace GaussGroupFunction

open scoped BigOperators

/-! ### Common helpers -/

private theorem eq_one_of_pow_coprime_aux {G : Type*} [Group G] {g : G} {m n : ℕ}
    (hm : g ^ m = 1) (hn : g ^ n = 1) (hcop : Nat.Coprime m n) : g = 1 := by
  have hd1 : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hm
  have hd2 : orderOf g ∣ n := orderOf_dvd_of_pow_eq_one hn
  have h1 : orderOf g = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
  exact orderOf_eq_one_iff.mp h1

private theorem pow_mod_of_pow_eq_one_aux {G : Type*} [Group G] {x : G} {m : ℕ}
    (hxm : x ^ m = 1) (k : ℕ) : x ^ (k % m) = x ^ k := by
  have hdiv : k = k % m + m * (k / m) := (Nat.mod_add_div k m).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, hxm, one_pow, mul_one]

private theorem card_mulAut_prod_ge {A B : Type*} [Group A] [Finite A] [Group B] [Finite B] :
    Nat.card (MulAut A) * Nat.card (MulAut B) ≤ Nat.card (MulAut (A × B)) := by
  let Φ : MulAut A × MulAut B → MulAut (A × B) := fun p => MulEquiv.prodCongr p.1 p.2
  have hinj : Function.Injective Φ := by
    rintro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ h
    apply Prod.ext
    · ext a
      exact congrArg (fun f : MulAut (A × B) => (f (a, 1)).1) h
    · ext b
      exact congrArg (fun f : MulAut (A × B) => (f (1, b)).2) h
  have : Finite (MulAut (A × B)) :=
    Finite.of_injective (fun f : MulAut (A × B) => (f : A × B → A × B)) DFunLike.coe_injective
  have hle := Nat.card_le_card_of_injective Φ hinj
  rwa [Nat.card_prod] at hle

private theorem mem_sup_iff_mul_of_comm {G : Type*} [Group G]
    {A B : Subgroup G} (hcent : B ≤ Subgroup.centralizer (A : Set G)) {x : G} :
    x ∈ A ⊔ B ↔ ∃ a ∈ A, ∃ b ∈ B, x = a * b := by
  have hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := fun a ha b hb =>
    Subgroup.mem_centralizer_iff.mp (hcent hb) a ha
  let S : Subgroup G :=
    { carrier := {x : G | ∃ a ∈ A, ∃ b ∈ B, x = a * b}
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, A.mul_mem ha₁ ha₂, b₁ * b₂, B.mul_mem hb₁ hb₂, ?_⟩
        calc
          a₁ * b₁ * (a₂ * b₂) = a₁ * (b₁ * a₂) * b₂ := by group
          _ = a₁ * (a₂ * b₁) * b₂ := by rw [← hcomm a₂ ha₂ b₁ hb₁]
          _ = a₁ * a₂ * (b₁ * b₂) := by group
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, ?_⟩
        rw [mul_inv_rev, hcomm a⁻¹ (A.inv_mem ha) b⁻¹ (B.inv_mem hb)] }
  have hEq : A ⊔ B = S := by
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · intro a ha; exact ⟨a, ha, 1, B.one_mem, by simp⟩
      · intro b hb; exact ⟨1, A.one_mem, b, hb, by simp⟩
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)
  rw [hEq]
  rfl

private noncomputable def supEquivProdOfComm {G : Type*} [Group G]
    (A B : Subgroup G) (hinf : A ⊓ B = ⊥) (hcent : B ≤ Subgroup.centralizer (A : Set G)) :
    A × B ≃* (A ⊔ B : Subgroup G) := by
  have hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := fun a ha b hb =>
    Subgroup.mem_centralizer_iff.mp (hcent hb) a ha
  let φ : A × B →* (A ⊔ B : Subgroup G) :=
    { toFun := fun p => ⟨(p.1 : G) * (p.2 : G),
        Subgroup.mul_mem _ (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
        apply Subtype.ext
        change ((a₁ : G) * (a₂ : G)) * ((b₁ : G) * (b₂ : G)) =
          ((a₁ : G) * (b₁ : G)) * ((a₂ : G) * (b₂ : G))
        calc
          (a₁ : G) * (a₂ : G) * ((b₁ : G) * (b₂ : G)) =
              (a₁ : G) * ((a₂ : G) * (b₁ : G)) * (b₂ : G) := by group
          _ = (a₁ : G) * ((b₁ : G) * (a₂ : G)) * (b₂ : G) := by rw [hcomm a₂ a₂.2 b₁ b₁.2]
          _ = (a₁ : G) * (b₁ : G) * ((a₂ : G) * (b₂ : G)) := by group }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one']
    intro ⟨a, b⟩
    constructor
    · intro h
      have hval : (a : G) * (b : G) = 1 := congrArg Subtype.val h
      have hab : (a : G) = (b : G)⁻¹ := eq_inv_of_mul_eq_one_left hval
      have ha_mem : (a : G) ∈ A ⊓ B := ⟨a.2, hab.symm ▸ B.inv_mem b.2⟩
      rw [hinf, Subgroup.mem_bot] at ha_mem
      have hb_mem : (b : G) = 1 := by rw [ha_mem] at hval; simpa using hval
      exact Prod.ext (Subtype.ext ha_mem) (Subtype.ext hb_mem)
    · intro h; rw [h, map_one]
  have hsurj : Function.Surjective φ := by
    intro ⟨x, hx⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sup_iff_mul_of_comm hcent).mp hx
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  exact MulEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-! ### Section A: Coprime semidirect product with nontrivial action (`3 < gaussFun G`) -/

private theorem noncyclicGaussSum_eq_two_card_sub_two_of_gaussFun_lt_three
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup 2 P) (hnc : ¬ IsCyclic P)
    (hlt : gaussFun P < 3) :
    noncyclicGaussSum P + 2 = 2 * Fintype.card P := by
  have hformula : gaussFun P = 3 - 2 / (Fintype.card P : ℚ) := by
    rcases (pgroup_gaussFun_lt_three_iff Nat.prime_two hP).mp hlt with
      hcyc | ⟨-, k, hk, ⟨e⟩⟩ | ⟨-, n, hn, ⟨e⟩⟩
    · exact absurd hcyc hnc
    · have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
      have hcard : Fintype.card P = 2 ^ k * 2 := by
        rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_multiplicative,
          Fintype.card_multiplicative, ZMod.card, ZMod.card]
      rw [gaussFun_congr e, gaussFun_two_pow_mul_two hk, hcard]
      push_cast
      have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
      field_simp [h2k]
    · have hcard : Fintype.card P = 2 ^ n := by
        rw [Fintype.card_congr e.toEquiv, card_modularPGroup (by omega)]
      rw [gaussFun_congr e, gaussFun_modularTwoGroup hn, hcard]
      push_cast
      have hpow : (2 : ℚ) ^ n = 2 * (2 : ℚ) ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hpow]
      have hne : (2 : ℚ) ^ (n - 1) ≠ 0 := by positivity
      field_simp [hne]
  rw [gaussFun_eq_one_add] at hformula
  have hPpos : (Fintype.card P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq : (noncyclicGaussSum P : ℚ) + 2 = 2 * (Fintype.card P : ℚ) := by
    field_simp [hPpos] at hformula
    linarith
  exact_mod_cast hq

private theorem card_mulAut_ge_of_inversion_subgroup {G : Type*} [Group G]
    {x y : G} {q c : ℕ} (hq : q.Prime) (hqodd : Odd q) (hc : 1 ≤ c)
    (hy_ord : orderOf y = q) (hx_ord : orderOf x = 2 ^ c)
    (hconj : x * y * x⁻¹ = y⁻¹) :
    q * (q - 1) * 2 ^ (c - 1) ≤
      Nat.card (MulAut (Subgroup.zpowers y ⊔ Subgroup.zpowers x : Subgroup G)) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have h2c_pos : 0 < 2 ^ c := pow_pos (by decide) c
  have : NeZero (2 ^ c) := ⟨h2c_pos.ne'⟩
  have hy_pow : y ^ q = 1 := by rw [← hy_ord]; exact pow_orderOf_eq_one y
  have hx_pow : x ^ (2 ^ c) = 1 := by rw [← hx_ord]; exact pow_orderOf_eq_one x
  have hcop : Nat.Coprime q (2 ^ c) := by
    have h2q : Nat.Coprime q 2 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun he =>
        Nat.not_even_iff_odd.mpr hqodd (even_iff_two_dvd.mpr he)).symm
    exact h2q.pow_right c
  have hinf : Subgroup.zpowers y ⊓ Subgroup.zpowers x = ⊥ := by
    refine le_antisymm ?_ bot_le
    rintro g ⟨hyg, hxg⟩
    rw [Subgroup.mem_bot]
    have h1 : g ^ q = 1 := by
      rcases hyg with ⟨m, rfl⟩
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hy_pow, one_zpow]
    have h2 : g ^ (2 ^ c) = 1 := by
      rcases hxg with ⟨m, rfl⟩
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx_pow, one_zpow]
    exact eq_one_of_pow_coprime_aux h1 h2 hcop
  have hy_neg : ∀ a : ZMod q, (y ^ a.val)⁻¹ = y ^ (-a).val := by
    intro a
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← pow_add, ← pow_mod_of_pow_eq_one_aux hy_pow, ← ZMod.val_add, neg_add_cancel,
      ZMod.val_zero, pow_zero]
  have hxy_zmod : ∀ a : ZMod q, x * y ^ a.val = y ^ (-a).val * x := by
    have hstep : x * y = y⁻¹ * x := by
      calc x * y = (x * y * x⁻¹) * x := by group
        _ = y⁻¹ * x := by rw [hconj]
    have hpow_step : ∀ k : ℕ, x * y ^ k = (y⁻¹) ^ k * x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc x * y ^ (k + 1) = (x * y ^ k) * y := by rw [pow_succ, mul_assoc]
          _ = (y⁻¹) ^ k * (x * y) := by rw [ih, mul_assoc]
          _ = (y⁻¹) ^ k * (y⁻¹ * x) := by rw [hstep]
          _ = (y⁻¹) ^ (k + 1) * x := by rw [← mul_assoc, ← pow_succ]
    intro a
    rw [hpow_step a.val, inv_pow, hy_neg a]
  have hxb_y : ∀ (b : ℕ) (a : ZMod q),
      x ^ b * y ^ a.val = y ^ (((-1 : ZMod q) ^ b * a).val) * x ^ b := by
    intro b
    induction b with
    | zero => intro a; simp
    | succ b ih =>
      intro a
      calc
        x ^ (b + 1) * y ^ a.val = x ^ b * (x * y ^ a.val) := by rw [pow_succ, mul_assoc]
        _ = (x ^ b * y ^ (-a).val) * x := by rw [hxy_zmod a, mul_assoc]
        _ = (y ^ (((-1 : ZMod q) ^ b * (-a)).val) * x ^ b) * x := by rw [ih (-a)]
        _ = y ^ (((-1 : ZMod q) ^ (b + 1) * a).val) * x ^ (b + 1) := by
            rw [mul_assoc, ← pow_succ]
            congr 2
            exact congrArg ZMod.val (by ring)
  have hneg1_sq : (-1 : ZMod q) ^ 2 = 1 := by ring
  have hneg1_odd : ∀ u : (ZMod (2 ^ c))ˣ, (-1 : ZMod q) ^ (u : ZMod (2 ^ c)).val = -1 := by
    intro u
    have hcop_u : Nat.Coprime (u : ZMod (2 ^ c)).val (2 ^ c) := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact u.isUnit
    have hcop2 : Nat.Coprime (u : ZMod (2 ^ c)).val 2 :=
      hcop_u.coprime_dvd_right (dvd_pow_self 2 (by omega))
    have hodd_u : Odd (u : ZMod (2 ^ c)).val := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h2
      exact Nat.prime_two.not_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd h2 dvd_rfl)
    obtain ⟨m, hm⟩ := hodd_u
    rw [hm, pow_add, pow_mul, hneg1_sq, one_pow, one_mul, pow_one]
  -- Equivalence `H₀ ≃* CoprimeMetacyclic q (2^c) (-1)`
  let H₀ := Subgroup.zpowers y ⊔ Subgroup.zpowers x
  have hH₀_mem : ∀ g : G, g ∈ H₀ ↔ ∃ (a : ZMod q) (b : ZMod (2 ^ c)), g = y ^ a.val * x ^ b.val := by
    intro g
    constructor
    · intro hg
      let S : Subgroup G :=
        { carrier := {w : G | ∃ (a : ZMod q) (b : ZMod (2 ^ c)), w = y ^ a.val * x ^ b.val}
          one_mem' := ⟨0, 0, by simp⟩
          mul_mem' := by
            rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
            refine ⟨a₁ + (-1 : ZMod q) ^ b₁.val * a₂, b₁ + b₂, ?_⟩
            calc
              y ^ a₁.val * x ^ b₁.val * (y ^ a₂.val * x ^ b₂.val)
                  = y ^ a₁.val * (x ^ b₁.val * y ^ a₂.val) * x ^ b₂.val := by group
              _ = y ^ a₁.val * (y ^ (((-1 : ZMod q) ^ b₁.val * a₂).val) * x ^ b₁.val) *
                    x ^ b₂.val := by rw [hxb_y]
              _ = (y ^ a₁.val * y ^ (((-1 : ZMod q) ^ b₁.val * a₂).val)) *
                    (x ^ b₁.val * x ^ b₂.val) := by group
              _ = y ^ (a₁ + (-1 : ZMod q) ^ b₁.val * a₂).val * x ^ (b₁ + b₂).val := by
                    rw [← pow_add, ← pow_add, ZMod.val_add, ZMod.val_add,
                      pow_mod_of_pow_eq_one_aux hy_pow, pow_mod_of_pow_eq_one_aux hx_pow]
          inv_mem' := by
            rintro _ ⟨a, b, rfl⟩
            refine ⟨-((-1 : ZMod q) ^ (-b).val * a), -b, ?_⟩
            refine (eq_inv_of_mul_eq_one_left ?_).symm
            calc
              y ^ (-((-1 : ZMod q) ^ (-b).val * a)).val * x ^ (-b).val * (y ^ a.val * x ^ b.val)
                  = y ^ (-((-1 : ZMod q) ^ (-b).val * a)).val * (x ^ (-b).val * y ^ a.val) *
                      x ^ b.val := by group
              _ = (y ^ (-((-1 : ZMod q) ^ (-b).val * a)).val *
                    y ^ (((-1 : ZMod q) ^ (-b).val * a).val)) * (x ^ (-b).val * x ^ b.val) := by
                      rw [hxb_y]; group
              _ = y ^ (-((-1 : ZMod q) ^ (-b).val * a) + ((-1 : ZMod q) ^ (-b).val * a)).val *
                    x ^ (-b + b).val := by
                      rw [← pow_add, ← pow_add, ZMod.val_add, ZMod.val_add,
                        pow_mod_of_pow_eq_one_aux hy_pow, pow_mod_of_pow_eq_one_aux hx_pow]
              _ = 1 := by simp }
      have hle : H₀ ≤ S := by
        refine sup_le ?_ ?_
        · rw [Subgroup.zpowers_le]
          refine ⟨1, 0, ?_⟩
          have : Fact (1 < q) := ⟨hq.one_lt⟩
          simp [ZMod.val_one]
        · rw [Subgroup.zpowers_le]
          refine ⟨0, 1, ?_⟩
          have : Fact (1 < 2 ^ c) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
          simp [ZMod.val_one]
      exact hle hg
    · rintro ⟨a, b, rfl⟩
      exact H₀.mul_mem (H₀.pow_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers y)) _)
        (H₀.pow_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers x)) _)
  have hneg1_pow_2c : (-1 : (ZMod q)ˣ) ^ (2 ^ c) = 1 := by
    have h2 : 2 ∣ 2 ^ c := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨m, hm⟩
    rw [hm, pow_mul]
    have hsq : (-1 : (ZMod q)ˣ) ^ 2 = 1 := by ext; simp
    rw [hsq, one_pow]
  let e : CoprimeMetacyclic q (2 ^ c) (-1) ≃* H₀ := by
    let φ : CoprimeMetacyclic q (2 ^ c) (-1) →* H₀ :=
      { toFun := fun g => ⟨y ^ g.fst.val * x ^ g.snd.val, (hH₀_mem _).mpr ⟨g.fst, g.snd, rfl⟩⟩
        map_one' := by
          apply Subtype.ext
          change y ^ (0 : ZMod q).val * x ^ (0 : ZMod (2 ^ c)).val = 1
          simp
        map_mul' := fun g₁ g₂ => by
          apply Subtype.ext
          change y ^ (g₁.fst + (metacyclicTwist q (2 ^ c) (-1) g₁.snd : ZMod q) * g₂.fst).val *
              x ^ (g₁.snd + g₂.snd).val =
            (y ^ g₁.fst.val * x ^ g₁.snd.val) * (y ^ g₂.fst.val * x ^ g₂.snd.val)
          have htw : (metacyclicTwist q (2 ^ c) (-1) g₁.snd : ZMod q) = (-1 : ZMod q) ^ g₁.snd.val := by
            simp [metacyclicTwist, hneg1_pow_2c, h2c_pos]
          rw [htw]
          calc
            y ^ (g₁.fst + (-1 : ZMod q) ^ g₁.snd.val * g₂.fst).val * x ^ (g₁.snd + g₂.snd).val
                = (y ^ g₁.fst.val * y ^ (((-1 : ZMod q) ^ g₁.snd.val * g₂.fst).val)) *
                    (x ^ g₁.snd.val * x ^ g₂.snd.val) := by
                  rw [ZMod.val_add, ZMod.val_add, pow_mod_of_pow_eq_one_aux hy_pow,
                    pow_mod_of_pow_eq_one_aux hx_pow, pow_add, pow_add]
            _ = y ^ g₁.fst.val * (y ^ (((-1 : ZMod q) ^ g₁.snd.val * g₂.fst).val) * x ^ g₁.snd.val) *
                  x ^ g₂.snd.val := by group
            _ = y ^ g₁.fst.val * (x ^ g₁.snd.val * y ^ g₂.fst.val) * x ^ g₂.snd.val := by
                  rw [← hxb_y]
            _ = (y ^ g₁.fst.val * x ^ g₁.snd.val) * (y ^ g₂.fst.val * x ^ g₂.snd.val) := by group }
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_one']
      intro g
      constructor
      · intro h
        have hval : y ^ g.fst.val * x ^ g.snd.val = 1 := congrArg Subtype.val h
        have hyx : y ^ g.fst.val = (x ^ g.snd.val)⁻¹ := eq_inv_of_mul_eq_one_left hval
        have hmem : y ^ g.fst.val ∈ Subgroup.zpowers y ⊓ Subgroup.zpowers x :=
          ⟨Subgroup.pow_mem _ (Subgroup.mem_zpowers y) _,
            hyx ▸ Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _)⟩
        rw [hinf, Subgroup.mem_bot] at hmem
        have hx1 : x ^ g.snd.val = 1 := by rw [hmem, one_mul] at hval; exact hval
        have hfst0 : g.fst = 0 := by
          have hdvd : orderOf y ∣ g.fst.val := orderOf_dvd_of_pow_eq_one hmem
          rw [hy_ord] at hdvd
          have hv0 : g.fst.val = 0 := by
            rcases Nat.eq_zero_or_pos g.fst.val with h0 | hpos
            · exact h0
            · have := Nat.le_of_dvd hpos hdvd; have := g.fst.val_lt; omega
          exact (ZMod.val_eq_zero _).mp hv0
        have hsnd0 : g.snd = 0 := by
          have hdvd : orderOf x ∣ g.snd.val := orderOf_dvd_of_pow_eq_one hx1
          rw [hx_ord] at hdvd
          have hv0 : g.snd.val = 0 := by
            rcases Nat.eq_zero_or_pos g.snd.val with h0 | hpos
            · exact h0
            · have := Nat.le_of_dvd hpos hdvd; have := g.snd.val_lt; omega
          exact (ZMod.val_eq_zero _).mp hv0
        exact CoprimeMetacyclic.ext hfst0 hsnd0
      · intro h; rw [h, map_one]
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨g, hg⟩
      obtain ⟨a, b, rfl⟩ := (hH₀_mem g).mp hg
      exact ⟨⟨a, b⟩, rfl⟩
    exact MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  rw [← card_mulAut_congr e]
  -- Construct `(q - 1) * q * 2^(c - 1)` explicit automorphisms of `CoprimeMetacyclic q (2^c) (-1)`
  let Dom := (ZMod q)ˣ × ZMod q × (ZMod (2 ^ c))ˣ
  have hodd_pow_neg1 : ∀ (u : (ZMod (2 ^ c))ˣ) (k : ℕ),
      (-1 : ZMod q) ^ (k * (u : ZMod (2 ^ c)).val) = (-1 : ZMod q) ^ k := by
    intro u k
    rw [mul_comm, pow_mul, hneg1_odd u]
  let mkAut : Dom → MulAut (CoprimeMetacyclic q (2 ^ c) (-1)) := fun ⟨w, t, u⟩ =>
    let f : CoprimeMetacyclic q (2 ^ c) (-1) →* CoprimeMetacyclic q (2 ^ c) (-1) :=
      { toFun := fun g =>
          ⟨(w : ZMod q) * g.fst +
            (if g.snd.val % 2 = 0 then 0 else t),
           (u : ZMod (2 ^ c)) * g.snd⟩
        map_one' := by
          apply CoprimeMetacyclic.ext
          · change (w : ZMod q) * 0 + (if (0 : ZMod (2 ^ c)).val % 2 = 0 then 0 else t) = 0
            simp
          · change (u : ZMod (2 ^ c)) * 0 = 0
            simp
        map_mul' := fun g₁ g₂ => by
          have htw : ∀ b : ZMod (2 ^ c),
              (metacyclicTwist q (2 ^ c) (-1) b : ZMod q) = (-1 : ZMod q) ^ b.val := fun b => by
            simp [metacyclicTwist, hneg1_pow_2c, h2c_pos]
          have h2_dvd : 2 ∣ 2 ^ c := dvd_pow_self 2 (by omega)
          have hpar_add : ∀ a b : ZMod (2 ^ c), (a + b).val % 2 = (a.val + b.val) % 2 := fun a b => by
            rw [ZMod.val_add]
            exact Nat.mod_mod_of_dvd (a.val + b.val) h2_dvd
          have hpar_u : ∀ a : ZMod (2 ^ c), ((u : ZMod (2 ^ c)) * a).val % 2 = a.val % 2 := fun a => by
            have hcop_u : Nat.Coprime (u : ZMod (2 ^ c)).val (2 ^ c) := by
              rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact u.isUnit
            have hcop2 : Nat.Coprime (u : ZMod (2 ^ c)).val 2 := hcop_u.coprime_dvd_right h2_dvd
            have hu_mod : (u : ZMod (2 ^ c)).val % 2 = 1 := by
              have hne0 : (u : ZMod (2 ^ c)).val % 2 ≠ 0 := fun h0 =>
                Nat.prime_two.not_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl)
              have hlt := Nat.mod_lt (u : ZMod (2 ^ c)).val (by decide : 0 < 2)
              omega
            rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ h2_dvd, Nat.mul_mod, hu_mod, one_mul, Nat.mod_mod]
          have hpow_par : ∀ k : ℕ, (-1 : ZMod q) ^ k = if k % 2 = 0 then 1 else -1 := fun k => by
            have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
            conv_lhs => rw [hdiv, pow_add, pow_mul, hneg1_sq, one_pow, one_mul]
            rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
            · simp [h0]
            · simp [h1]
          apply CoprimeMetacyclic.ext
          · change (w : ZMod q) * (g₁.fst + (metacyclicTwist q (2 ^ c) (-1) g₁.snd : ZMod q) * g₂.fst) +
                (if (g₁.snd + g₂.snd).val % 2 = 0 then 0 else t) =
              ((w : ZMod q) * g₁.fst + (if g₁.snd.val % 2 = 0 then 0 else t)) +
                (metacyclicTwist q (2 ^ c) (-1) ((u : ZMod (2 ^ c)) * g₁.snd) : ZMod q) *
                  ((w : ZMod q) * g₂.fst + (if g₂.snd.val % 2 = 0 then 0 else t))
            rw [htw, htw, hpow_par, hpow_par, hpar_add, hpar_u]
            rcases Nat.mod_two_eq_zero_or_one g₁.snd.val with h1 | h1 <;>
              rcases Nat.mod_two_eq_zero_or_one g₂.snd.val with h2 | h2 <;>
              simp [Nat.add_mod, h1, h2] <;> ring
          · change (u : ZMod (2 ^ c)) * (g₁.snd + g₂.snd) =
              (u : ZMod (2 ^ c)) * g₁.snd + (u : ZMod (2 ^ c)) * g₂.snd
            ring }
    have hfinj : Function.Injective f := by
      rw [injective_iff_map_eq_one']
      intro g
      constructor
      · intro h
        have h1 : (w : ZMod q) * g.fst + (if g.snd.val % 2 = 0 then 0 else t) = 0 :=
          congrArg CoprimeMetacyclic.fst h
        have h2 : (u : ZMod (2 ^ c)) * g.snd = 0 := congrArg CoprimeMetacyclic.snd h
        have hsnd : g.snd = 0 := u.isUnit.mul_right_eq_zero.mp h2
        rw [hsnd, ZMod.val_zero] at h1
        simp only [Nat.zero_mod, ↓reduceIte, add_zero] at h1
        have hfst : g.fst = 0 := w.isUnit.mul_right_eq_zero.mp h1
        exact CoprimeMetacyclic.ext hfst hsnd
      · intro h; rw [h, map_one]
    MulEquiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hmk_inj : Function.Injective mkAut := by
    rintro ⟨w₁, t₁, u₁⟩ ⟨w₂, t₂, u₂⟩ h
    have hw : w₁ = w₂ := by
      have h1 := congrArg (fun φ : MulAut (CoprimeMetacyclic q (2 ^ c) (-1)) => (φ ⟨1, 0⟩).fst) h
      apply Units.ext
      simpa [mkAut] using h1
    have hu : u₁ = u₂ := by
      have h2 := congrArg (fun φ : MulAut (CoprimeMetacyclic q (2 ^ c) (-1)) => (φ ⟨0, 1⟩).snd) h
      apply Units.ext
      simpa [mkAut] using h2
    have ht : t₁ = t₂ := by
      have h3 := congrArg (fun φ : MulAut (CoprimeMetacyclic q (2 ^ c) (-1)) => (φ ⟨0, 1⟩).fst) h
      have : Fact (1 < 2 ^ c) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
      simpa [mkAut, ZMod.val_one] using h3
    simp [hw, ht, hu]
  have : Finite (MulAut (CoprimeMetacyclic q (2 ^ c) (-1))) :=
    Finite.of_injective (fun f => (f : _ → _)) DFunLike.coe_injective
  have hle := Nat.card_le_card_of_injective mkAut hmk_inj
  have hcard_dom : Nat.card Dom = q * (q - 1) * 2 ^ (c - 1) := by
    dsimp only [Dom]
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, ZMod.card, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
      Nat.totient_prime hq, Nat.totient_prime_pow Nat.prime_two hc]
    norm_num
    ring
  rwa [hcard_dom] at hle

/-- **Coprime Semidirect Nontrivial-Action Theorem:** if `G = K ⋊ P` with normal `K`,
noncyclic `p`-group `P`, `gcd(|K|, |P|) = 1`, and nontrivial conjugation action of `P` on `K`,
then strictly `3 < gaussFun G`. -/
theorem coprime_semidirect_nontrivial_action_gaussFun_gt_three
    {G : Type*} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (K P : Subgroup G) [hKnorm : K.Normal] [Fintype K] [Fintype P]
    (hP : IsPGroup p P) (hPnc : ¬ IsCyclic P)
    (hinf : K ⊓ P = ⊥) (hsup : K ⊔ P = ⊤)
    (hcop : Nat.Coprime (Fintype.card K) (Fintype.card P))
    (hact : ¬ ∀ k ∈ K, ∀ x ∈ P, x * k = k * x) :
    (3 : ℚ) < gaussFun G := by
  classical
  by_cases hP3 : (3 : ℚ) ≤ gaussFun P
  · exact lt_of_lt_of_le (pgroup_gaussFun_gt_three_of_ge_three hp hP hP3)
      (gaussFun_le_of_coprime_complement K P hinf hsup hcop)
  · push Not at hP3
    have hp2 : p = 2 := by
      rcases (pgroup_gaussFun_lt_three_iff hp hP).mp hP3 with hcyc | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd hcyc hPnc
      · rfl
      · rfl
    subst hp2
    have hPsum : noncyclicGaussSum P + 2 = 2 * Fintype.card P :=
      noncyclicGaussSum_eq_two_card_sub_two_of_gaussFun_lt_three hP hPnc hP3
    have hcardG : Fintype.card G = Fintype.card K * Fintype.card P :=
      card_eq_card_mul_card_of_complement K P hinf hsup
    have hK_odd : Odd (Fintype.card K) := by
      obtain ⟨e, he⟩ := IsPGroup.iff_card.mp hP
      rw [Nat.card_eq_fintype_card] at he
      have he1 : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := by omega
        rw [he0, pow_zero] at he
        have : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp he.le
        exact hPnc inferInstance
      have h2P : 2 ∣ Fintype.card P := he ▸ dvd_pow_self 2 (by omega)
      have hcop2 : Nat.Coprime (Fintype.card K) 2 := hcop.coprime_dvd_right h2P
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h2K
      exact Nat.prime_two.not_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd h2K dvd_rfl)
    -- Step 1: pick `x ∈ P` of minimal order not centralizing `K`, and `y ∈ K` of odd prime order `q`
    -- inverted by `x`.
    have hex_act : ∃ m : ℕ, ∃ x : P, orderOf (x : G) = m ∧ ∃ k ∈ K, (x : G) * k ≠ k * (x : G) := by
      push Not at hact
      obtain ⟨k, hk, x, hx, hne⟩ := hact
      exact ⟨orderOf x, ⟨x, hx⟩, rfl, k, hk, hne⟩
    let m₀ := Nat.find hex_act
    obtain ⟨xP, hx_ord_eq, k₀, hk₀K, hxk₀_ne⟩ := Nat.find_spec hex_act
    set x : G := (xP : G)
    have hxP : x ∈ P := xP.2
    have hx_ne1 : x ≠ 1 := fun h => hxk₀_ne (by simp [x, h])
    obtain ⟨c, hc_ord⟩ := IsPGroup.iff_orderOf.mp hP xP
    rw [← Subgroup.orderOf_coe xP] at hc_ord
    have hc1 : 1 ≤ c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      rw [hc0, pow_zero] at hc_ord
      exact hx_ne1 (orderOf_eq_one_iff.mp hc_ord)
    have hx2_cent : ∀ k ∈ K, x ^ 2 * k = k * x ^ 2 := by
      intro k hk
      by_contra hne
      have hord_x2 : orderOf (x ^ 2) < m₀ := by
        change orderOf (x ^ 2) < Nat.find hex_act
        rw [← hx_ord_eq, orderOf_pow' x (by decide : 2 ≠ 0), hc_ord]
        have h2c : 2 ∣ 2 ^ c := dvd_pow_self 2 (by omega)
        rw [Nat.gcd_eq_right h2c]
        exact Nat.div_lt_self (pow_pos (by decide) c) (by decide)
      exact Nat.find_min hex_act hord_x2 ⟨xP ^ 2, by simp [x], k, hk, hne⟩
    set w : G := k₀⁻¹ * (x * k₀ * x⁻¹)
    have hwK : w ∈ K := K.mul_mem (K.inv_mem hk₀K) (hKnorm.conj_mem k₀ hk₀K x)
    have hw_ne1 : w ≠ 1 := by
      intro hw1
      apply hxk₀_ne
      have h1 : x * k₀ * x⁻¹ = k₀ := (eq_of_inv_mul_eq_one hw1).symm
      calc x * k₀ = (x * k₀ * x⁻¹) * x := by group
        _ = k₀ * x := by rw [h1]
    have hxw_inv : x * w * x⁻¹ = w⁻¹ := by
      have hx2k : x ^ 2 * k₀ * (x ^ 2)⁻¹ = k₀ := by
        calc x ^ 2 * k₀ * (x ^ 2)⁻¹ = (k₀ * x ^ 2) * (x ^ 2)⁻¹ := by rw [hx2_cent k₀ hk₀K]
          _ = k₀ := by group
      calc
        x * w * x⁻¹ = x * (k₀⁻¹ * (x * k₀ * x⁻¹)) * x⁻¹ := rfl
        _ = (x * k₀⁻¹ * x⁻¹) * (x ^ 2 * k₀ * (x ^ 2)⁻¹) := by group
        _ = (x * k₀⁻¹ * x⁻¹) * k₀ := by rw [hx2k]
        _ = (k₀⁻¹ * (x * k₀ * x⁻¹))⁻¹ := by group
    have hw_ord_dvd : orderOf w ∣ Fintype.card K := by
      have h := orderOf_dvd_card (x := (⟨w, hwK⟩ : K))
      rwa [← Subgroup.orderOf_coe] at h
    have hw_ord_ne1 : orderOf w ≠ 1 := fun h => hw_ne1 (orderOf_eq_one_iff.mp h)
    set q := (orderOf w).minFac
    have hq_prime : q.Prime := Nat.minFac_prime hw_ord_ne1
    have hq_dvd_w : q ∣ orderOf w := Nat.minFac_dvd (orderOf w)
    have hq_odd : Odd q := by
      have hq_dvd_K : q ∣ Fintype.card K := hq_dvd_w.trans hw_ord_dvd
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h2q
      exact Nat.not_even_iff_odd.mpr hK_odd (even_iff_two_dvd.mpr (h2q.trans hq_dvd_K))
    set y : G := w ^ (orderOf w / q)
    have hyK : y ∈ K := K.pow_mem hwK _
    have hy_ord : orderOf y = q := by
      have hdiv_pos : 0 < orderOf w / q :=
        Nat.div_pos (Nat.le_of_dvd (orderOf_pos w) hq_dvd_w) hq_prime.pos
      rw [orderOf_pow' w hdiv_pos.ne']
      have hmul : q * (orderOf w / q) = orderOf w := Nat.mul_div_cancel' hq_dvd_w
      have hgcd : Nat.gcd (orderOf w) (orderOf w / q) = orderOf w / q :=
        Nat.gcd_eq_right ⟨q, (by rw [mul_comm, hmul] : orderOf w = orderOf w / q * q)⟩
      rw [hgcd]
      exact Nat.div_eq_of_eq_mul_right hdiv_pos (by rw [mul_comm, hmul])
    have hxy_inv : x * y * x⁻¹ = y⁻¹ := by
      calc
        x * y * x⁻¹ = x * w ^ (orderOf w / q) * x⁻¹ := rfl
        _ = (x * w * x⁻¹) ^ (orderOf w / q) := conj_pow.symm
        _ = (w⁻¹) ^ (orderOf w / q) := by rw [hxw_inv]
        _ = y⁻¹ := by rw [inv_pow]
    have hy_pow_q : y ^ q = 1 := by rw [← hy_ord]; exact pow_orderOf_eq_one y
    have hx_pow_2c : x ^ (2 ^ c) = 1 := by rw [← hc_ord]; exact pow_orderOf_eq_one x
    have hx_pow_P : x ^ Fintype.card P = 1 := by
      have h := congrArg Subtype.val (pow_card_eq_one (x := xP))
      rw [Subgroup.coe_pow] at h
      exact h
    -- Step 2: define `H₀ = ⟨y⟩ ⊔ ⟨x⟩`, `C₀ = C_K(H₀)`, `N₀ = N_K(H₀)`.
    let H₀ : Subgroup G := Subgroup.zpowers y ⊔ Subgroup.zpowers x
    let C₀ : Subgroup K := (Subgroup.centralizer (H₀ : Set G)).subgroupOf K
    let N₀ : Subgroup K := (Subgroup.normalizer (H₀ : Set G)).subgroupOf K
    have hH₀_aut : q * (q - 1) * 2 ^ (c - 1) ≤ Nat.card (MulAut H₀) :=
      card_mulAut_ge_of_inversion_subgroup hq_prime hq_odd hc1 hy_ord hc_ord hxy_inv
    have hH₀_inf_K : H₀ ⊓ K = Subgroup.zpowers y := by
      refine le_antisymm ?_ (le_inf (le_sup_left) (Subgroup.zpowers_le.mpr hyK))
      intro g ⟨hgH, hgK⟩
      have hxb_zpow : ∀ (m n : ℤ), x ^ m * y ^ n * (x ^ m)⁻¹ = y ^ ((-1 : ℤ) ^ m.natAbs * n) := by
        have hpos : ∀ r : ℕ, ∀ s : ℤ, x ^ r * y ^ s * (x ^ r)⁻¹ = y ^ ((-1 : ℤ) ^ r * s) := by
          intro r
          induction r with
          | zero => intro s; simp
          | succ r ihr =>
            intro s
            have h1 : x * y ^ s * x⁻¹ = y ^ (-s) := by
              rw [← conj_zpow, hxy_inv, inv_zpow, zpow_neg]
            calc
              x ^ (r + 1) * y ^ s * (x ^ (r + 1))⁻¹
                  = x ^ r * (x * y ^ s * x⁻¹) * (x ^ r)⁻¹ := by rw [pow_succ]; group
              _ = x ^ r * y ^ (-s) * (x ^ r)⁻¹ := by rw [h1]
              _ = y ^ ((-1 : ℤ) ^ r * (-s)) := ihr (-s)
              _ = y ^ ((-1 : ℤ) ^ (r + 1) * s) := by congr 1; ring
        have hinv_x : x⁻¹ * y * x = y⁻¹ := by
          have h1 := congrArg (fun z => x⁻¹ * z * x) hxy_inv
          have h2 : x⁻¹ * (x * y * x⁻¹) * x = y := by group
          rw [h2] at h1
          have h3 := congrArg Inv.inv h1
          simpa [mul_assoc] using h3.symm
        have hneg : ∀ r : ℕ, ∀ s : ℤ, (x⁻¹) ^ r * y ^ s * ((x⁻¹) ^ r)⁻¹ = y ^ ((-1 : ℤ) ^ r * s) := by
          intro r
          induction r with
          | zero => intro s; simp
          | succ r ihr =>
            intro s
            have h1 : x⁻¹ * y ^ s * (x⁻¹)⁻¹ = y ^ (-s) := by
              rw [← conj_zpow, inv_inv, hinv_x, inv_zpow, zpow_neg]
            calc
              (x⁻¹) ^ (r + 1) * y ^ s * ((x⁻¹) ^ (r + 1))⁻¹
                  = (x⁻¹) ^ r * (x⁻¹ * y ^ s * (x⁻¹)⁻¹) * ((x⁻¹) ^ r)⁻¹ := by rw [pow_succ]; group
              _ = (x⁻¹) ^ r * y ^ (-s) * ((x⁻¹) ^ r)⁻¹ := by rw [h1]
              _ = y ^ ((-1 : ℤ) ^ r * (-s)) := ihr (-s)
              _ = y ^ ((-1 : ℤ) ^ (r + 1) * s) := by congr 1; ring
        intro m n
        cases m with
        | ofNat r => simpa using hpos r n
        | negSucc r => simpa [zpow_negSucc, inv_pow] using hneg (r + 1) n
      have hg_fac : ∃ a b : ℤ, g = y ^ a * x ^ b := by
        let S : Subgroup G :=
          { carrier := {z : G | ∃ a b : ℤ, z = y ^ a * x ^ b}
            one_mem' := ⟨0, 0, by simp⟩
            mul_mem' := by
              rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
              refine ⟨a₁ + (-1 : ℤ) ^ b₁.natAbs * a₂, b₁ + b₂, ?_⟩
              have h1 := hxb_zpow b₁ a₂
              calc
                y ^ a₁ * x ^ b₁ * (y ^ a₂ * x ^ b₂)
                    = y ^ a₁ * (x ^ b₁ * y ^ a₂ * (x ^ b₁)⁻¹) * (x ^ b₁ * x ^ b₂) := by group
                _ = y ^ a₁ * y ^ ((-1 : ℤ) ^ b₁.natAbs * a₂) * (x ^ b₁ * x ^ b₂) := by rw [h1]
                _ = y ^ (a₁ + (-1 : ℤ) ^ b₁.natAbs * a₂) * x ^ (b₁ + b₂) := by rw [zpow_add, zpow_add]
            inv_mem' := by
              rintro _ ⟨a, b, rfl⟩
              refine ⟨(-1 : ℤ) ^ (-b).natAbs * (-a), -b, ?_⟩
              have h1 := hxb_zpow (-b) (-a)
              calc
                (y ^ a * x ^ b)⁻¹ = (x ^ b)⁻¹ * (y ^ a)⁻¹ := mul_inv_rev _ _
                _ = x ^ (-b) * y ^ (-a) := by rw [zpow_neg, zpow_neg]
                _ = (x ^ (-b) * y ^ (-a) * (x ^ (-b))⁻¹) * x ^ (-b) := by group
                _ = y ^ ((-1 : ℤ) ^ (-b).natAbs * (-a)) * x ^ (-b) := by rw [h1] }
        have hle : H₀ ≤ S := sup_le
          (Subgroup.zpowers_le.mpr ⟨1, 0, by simp⟩)
          (Subgroup.zpowers_le.mpr ⟨0, 1, by simp⟩)
        exact hle hgH
      rcases hg_fac with ⟨a, b, rfl⟩
      have hxbK : x ^ b ∈ K := by
        have h1 := K.mul_mem (K.inv_mem (K.zpow_mem hyK a)) hgK
        simpa [mul_assoc] using h1
      have hxbP : x ^ b ∈ P := P.zpow_mem hxP b
      have hxb1 : x ^ b = 1 := by
        have hmem : x ^ b ∈ K ⊓ P := ⟨hxbK, hxbP⟩
        rwa [hinf, Subgroup.mem_bot] at hmem
      rw [hxb1, mul_one]
      exact ⟨a, rfl⟩
    -- Step 3: normalizer bound `2 * Nat.card N₀ ≤ (q - 1) * q * Nat.card C₀`.
    have hN₀_bound : 2 * Nat.card N₀ ≤ (q - 1) * q * Nat.card C₀ := by
      let Y := Subgroup.zpowers y
      have hN₀_normY : ∀ k : N₀, ∀ z ∈ Y, (k.1 : G) * z * (k.1 : G)⁻¹ ∈ Y := by
        intro k z hz
        dsimp only [Y] at hz ⊢
        rw [← hH₀_inf_K] at hz ⊢
        refine ⟨?_, K.mul_mem (K.mul_mem k.1.2 hz.2) (K.inv_mem k.1.2)⟩
        exact (Subgroup.mem_normalizer_iff.mp k.2 z).mp hz.1
      let α : N₀ →* MulAut Y :=
        { toFun := fun k =>
            { toFun := fun z => ⟨(k.1 : G) * z.1 * (k.1 : G)⁻¹, hN₀_normY k z.1 z.2⟩
              invFun := fun z => ⟨(k.1 : G)⁻¹ * z.1 * (k.1 : G), by
                have h := hN₀_normY k⁻¹ z.1 z.2
                simpa using h⟩
              left_inv := fun z => Subtype.ext (by group)
              right_inv := fun z => Subtype.ext (by group)
              map_mul' := fun z₁ z₂ => Subtype.ext (by
                change (k.1 : G) * (z₁.1 * z₂.1) * (k.1 : G)⁻¹ =
                  ((k.1 : G) * z₁.1 * (k.1 : G)⁻¹) * ((k.1 : G) * z₂.1 * (k.1 : G)⁻¹); group) }
          map_one' := by ext z; change (1 : G) * z.1 * (1 : G)⁻¹ = z.1; simp
          map_mul' := fun k₁ k₂ => by
            ext z
            change ((k₁.1 : G) * (k₂.1 : G)) * z.1 * ((k₁.1 : G) * (k₂.1 : G))⁻¹ =
              (k₁.1 : G) * ((k₂.1 : G) * z.1 * (k₂.1 : G)⁻¹) * (k₁.1 : G)⁻¹
            group }
      have hα_range_odd : Odd (Nat.card α.range) := by
        have hd1 : Nat.card α.range ∣ Nat.card N₀ := by
          rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange α).toEquiv,
            ← Subgroup.index_eq_card]
          exact Subgroup.index_dvd_card α.ker
        have hd2 : Nat.card N₀ ∣ Fintype.card K := by
          rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card N₀
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        intro h2
        exact Nat.not_even_iff_odd.mpr hK_odd (even_iff_two_dvd.mpr (h2.trans (hd1.trans hd2)))
      have hα_range_dvd : Nat.card α.range ∣ q - 1 := by
        have hd : Nat.card α.range ∣ Nat.card (MulAut Y) := Subgroup.card_subgroup_dvd_card α.range
        have hYaut : Nat.card (MulAut Y) = q - 1 := by
          rw [IsCyclic.card_mulAut Y, Nat.card_zpowers, hy_ord, Nat.totient_prime hq_prime]
        rwa [hYaut] at hd
      have h2_range : 2 * Nat.card α.range ≤ q - 1 := by
        have h2_dvd : 2 ∣ q - 1 := by
          obtain ⟨t, ht⟩ := hq_odd
          exact ⟨t, by omega⟩
        have hcop_2r : Nat.Coprime 2 (Nat.card α.range) :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 =>
            Nat.not_even_iff_odd.mpr hα_range_odd (even_iff_two_dvd.mpr h2)
        have hmul_dvd : 2 * Nat.card α.range ∣ q - 1 := hcop_2r.mul_dvd_of_dvd_of_dvd h2_dvd hα_range_dvd
        have hq1_pos : 0 < q - 1 := by have := hq_prime.two_le; omega
        exact Nat.le_of_dvd hq1_pos hmul_dvd
      -- Homomorphism `ψ : α.ker →* Y` given by `k ↦ [k, x]`.
      have hker_comm_y : ∀ k : α.ker, ∀ z ∈ Y, (k.1.1 : G) * z = z * (k.1.1 : G) := by
        intro k z hz
        have h1 := congrArg (fun (f : MulAut Y) => (f ⟨z, hz⟩ : G)) k.2
        change (k.1.1 : G) * z * (k.1.1 : G)⁻¹ = z at h1
        calc (k.1.1 : G) * z = ((k.1.1 : G) * z * (k.1.1 : G)⁻¹) * (k.1.1 : G) := by group
          _ = z * (k.1.1 : G) := by rw [h1]
      have hcomm_memY : ∀ k : α.ker, (k.1.1 : G) * x * (k.1.1 : G)⁻¹ * x⁻¹ ∈ Y := by
        intro k
        suffices h : (k.1.1 : G) * x * (k.1.1 : G)⁻¹ * x⁻¹ ∈ H₀ ⊓ K by
          rwa [hH₀_inf_K] at h
        refine ⟨?_, ?_⟩
        · have hxH : x ∈ H₀ := Subgroup.mem_sup_right (Subgroup.mem_zpowers x)
          have hconjH : (k.1.1 : G) * x * (k.1.1 : G)⁻¹ ∈ H₀ :=
            (Subgroup.mem_normalizer_iff.mp k.1.2 x).mp hxH
          exact H₀.mul_mem hconjH (H₀.inv_mem hxH)
        · have hxk : x * (k.1.1 : G)⁻¹ * x⁻¹ ∈ K :=
            hKnorm.conj_mem (k.1.1 : G)⁻¹ (K.inv_mem k.1.1.2) x
          simpa [mul_assoc] using K.mul_mem k.1.1.2 hxk
      let ψ : α.ker →* Y :=
        { toFun := fun k => ⟨(k.1.1 : G) * x * (k.1.1 : G)⁻¹ * x⁻¹, hcomm_memY k⟩
          map_one' := by apply Subtype.ext; simp
          map_mul' := fun k₁ k₂ => by
            apply Subtype.ext
            set c₂ : G := (k₂.1.1 : G) * x * (k₂.1.1 : G)⁻¹ * x⁻¹
            have hc₂Y : c₂ ∈ Y := hcomm_memY k₂
            have hcomm : (k₁.1.1 : G) * c₂ = c₂ * (k₁.1.1 : G) := hker_comm_y k₁ c₂ hc₂Y
            have hYcomm : c₂ * ((k₁.1.1 : G) * x * (k₁.1.1 : G)⁻¹ * x⁻¹) =
                ((k₁.1.1 : G) * x * (k₁.1.1 : G)⁻¹ * x⁻¹) * c₂ := by
              have hc₁Y : (k₁.1.1 : G) * x * (k₁.1.1 : G)⁻¹ * x⁻¹ ∈ Y := hcomm_memY k₁
              have h := (inferInstance : IsMulCommutative Y).is_comm.comm
                ⟨c₂, hc₂Y⟩ ⟨_, hc₁Y⟩
              exact congrArg Subtype.val h
            change ((k₁.1.1 : G) * (k₂.1.1 : G)) * x * ((k₁.1.1 : G) * (k₂.1.1 : G))⁻¹ * x⁻¹ =
              ((k₁.1.1 : G) * x * (k₁.1.1 : G)⁻¹ * x⁻¹) * c₂
            calc
              ((k₁.1.1 : G) * (k₂.1.1 : G)) * x * ((k₁.1.1 : G) * (k₂.1.1 : G))⁻¹ * x⁻¹
                  = ((k₁.1.1 : G) * c₂) * ((k₁.1.1 : G)⁻¹ * ((k₁.1.1 : G) * x * (k₁.1.1 : G)⁻¹ * x⁻¹)) := by
                    simp only [c₂]; group
              _ = (c₂ * (k₁.1.1 : G)) * ((k₁.1.1 : G)⁻¹ * ((k₁.1.1 : G) * x * (k₁.1.1 : G)⁻¹ * x⁻¹)) := by
                    rw [hcomm]
              _ = c₂ * ((k₁.1.1 : G) * x * (k₁.1.1 : G)⁻¹ * x⁻¹) := by group
              _ = ((k₁.1.1 : G) * x * (k₁.1.1 : G)⁻¹ * x⁻¹) * c₂ := hYcomm }
      have hψ_ker_le : Nat.card ψ.ker ≤ Nat.card C₀ := by
        let ι : ψ.ker → C₀ := fun k =>
          ⟨k.1.1.1, by
            show (k.1.1.1 : G) ∈ Subgroup.centralizer (H₀ : Set G)
            rw [Subgroup.mem_centralizer_iff]
            have hx_comm : (k.1.1.1 : G) * x = x * (k.1.1.1 : G) := by
              have h1 : (k.1.1.1 : G) * x * (k.1.1.1 : G)⁻¹ * x⁻¹ = 1 := congrArg Subtype.val k.2
              calc (k.1.1.1 : G) * x = ((k.1.1.1 : G) * x * (k.1.1.1 : G)⁻¹ * x⁻¹) * (x * (k.1.1.1 : G)) := by group
                _ = x * (k.1.1.1 : G) := by rw [h1, one_mul]
            have hy_comm : (k.1.1.1 : G) * y = y * (k.1.1.1 : G) :=
              hker_comm_y k.1 y (Subgroup.mem_zpowers y)
            have hle : H₀ ≤ Subgroup.centralizer {(k.1.1.1 : G)} := by
              refine sup_le ?_ ?_
              · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
                intro g hg; rw [Set.mem_singleton_iff.mp hg]; exact hy_comm
              · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
                intro g hg; rw [Set.mem_singleton_iff.mp hg]; exact hx_comm
            intro h hh
            exact (Subgroup.mem_centralizer_iff.mp (hle hh) _ rfl).symm⟩
        have hι_inj : Function.Injective ι := fun k₁ k₂ h =>
          Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : C₀ => z.1) h)))
        exact Nat.card_le_card_of_injective ι hι_inj
      have hψ_range_le : Nat.card ψ.range ≤ q := by
        have hle := Subgroup.card_le_of_le (le_top : ψ.range ≤ ⊤)
        rw [Subgroup.card_top, Nat.card_zpowers, hy_ord] at hle
        exact hle
      have hker_le : Nat.card α.ker ≤ q * Nat.card C₀ := by
        have hlag := Subgroup.card_mul_index ψ.ker
        rw [Subgroup.index_eq_card,
          Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv] at hlag
        calc
          Nat.card α.ker = Nat.card ψ.ker * Nat.card ψ.range := hlag.symm
          _ ≤ Nat.card C₀ * q := Nat.mul_le_mul hψ_ker_le hψ_range_le
          _ = q * Nat.card C₀ := mul_comm _ _
      have hN₀_lag : Nat.card N₀ = Nat.card α.ker * Nat.card α.range := by
        have hlag := Subgroup.card_mul_index α.ker
        rw [Subgroup.index_eq_card,
          Nat.card_congr (QuotientGroup.quotientKerEquivRange α).toEquiv] at hlag
        exact hlag.symm
      calc
        2 * Nat.card N₀ = Nat.card α.ker * (2 * Nat.card α.range) := by rw [hN₀_lag]; ring
        _ ≤ (q * Nat.card C₀) * (q - 1) := Nat.mul_le_mul hker_le h2_range
        _ = (q - 1) * q * Nat.card C₀ := by ring
    -- Step 4: construct the disjoint extra family `M(q, J) = (H₀ ⊔ J)^(Quotient.out q)` for
    -- `q : K ⧸ N₀` and `J : Subgroup C₀`.
    let J_G : Subgroup C₀ → Subgroup G := fun J => (J.map C₀.subtype).map K.subtype
    have hJG_le_K : ∀ J : Subgroup C₀, J_G J ≤ K := fun J _ hx => by
      rcases hx with ⟨k, _, rfl⟩; exact k.2
    have hJG_le_cent : ∀ J : Subgroup C₀, J_G J ≤ Subgroup.centralizer (H₀ : Set G) := fun J _ hx => by
      rcases hx with ⟨_, ⟨c', _, rfl⟩, rfl⟩; exact c'.2
    have hH₀_inf_C₀ : H₀ ⊓ (C₀.map K.subtype) = ⊥ := by
      refine le_antisymm ?_ bot_le
      rintro g ⟨hgH, ⟨c', hc', rfl⟩⟩
      rw [Subgroup.mem_bot]
      have hgY : (c' : G) ∈ Subgroup.zpowers y := by
        rw [← hH₀_inf_K]; exact ⟨hgH, c'.2⟩
      obtain ⟨m, hm⟩ := hgY
      change y ^ m = (c' : G) at hm
      have hcomm_x : x * (c' : G) * x⁻¹ = (c' : G) := by
        have h1 : x * (c' : G) = (c' : G) * x :=
          Subgroup.mem_centralizer_iff.mp hc' x (Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
        calc x * (c' : G) * x⁻¹ = ((c' : G) * x) * x⁻¹ := by rw [h1]
          _ = (c' : G) := by group
      have hinv_c : x * (c' : G) * x⁻¹ = (c' : G)⁻¹ := by
        rw [← hm, ← conj_zpow, hxy_inv, inv_zpow]
      have hsq1 : (c' : G) ^ 2 = 1 := by
        have h1 : (c' : G) = (c' : G)⁻¹ := hcomm_x.symm.trans hinv_c
        calc (c' : G) ^ 2 = (c' : G) * (c' : G) := sq _
          _ = (c' : G) * (c' : G)⁻¹ := by conv_rhs => rw [← h1]
          _ = 1 := mul_inv_cancel _
      have hq1 : (c' : G) ^ q = 1 := by
        rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hy_pow_q, one_zpow]
      have hcop2q : Nat.Coprime 2 q :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 =>
          Nat.not_even_iff_odd.mpr hq_odd (even_iff_two_dvd.mpr h2)
      exact eq_one_of_pow_coprime_aux hsq1 hq1 hcop2q
    have hH₀_inf_JG : ∀ J : Subgroup C₀, H₀ ⊓ J_G J = ⊥ := fun J => by
      refine le_antisymm ?_ bot_le
      have hle : J_G J ≤ C₀.map K.subtype := by
        rintro _ ⟨k, ⟨c', _, rfl⟩, rfl⟩
        exact ⟨c'.1, c'.2, rfl⟩
      exact (inf_le_inf_left H₀ hle).trans hH₀_inf_C₀.le
    -- Recovering `H₀` from `H₀ ⊔ J_G J` via the subgroup generated by elements `g` with `g^|P| = 1`.
    let twoGen : Subgroup G → Subgroup G :=
      fun M => Subgroup.closure {g : G | g ∈ M ∧ g ^ Fintype.card P = 1}
    have htwoGen_conj : ∀ (M : Subgroup G) (t : G),
        twoGen (M.map (MulAut.conj t).toMonoidHom) = (twoGen M).map (MulAut.conj t).toMonoidHom := by
      intro M t
      dsimp only [twoGen]
      rw [MonoidHom.map_closure]
      congr 1
      ext z
      simp only [Set.mem_image, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨g, hgM, rfl⟩, hpow⟩
        refine ⟨g, ⟨hgM, ?_⟩, rfl⟩
        apply (MulAut.conj t).injective
        rw [map_pow, map_one]
        exact hpow
      · rintro ⟨g, ⟨hgM, hpow⟩, rfl⟩
        refine ⟨⟨g, hgM, rfl⟩, ?_⟩
        rw [← map_pow, hpow, map_one]
    have htwoGen_H₀J : ∀ J : Subgroup C₀, twoGen (H₀ ⊔ J_G J) = H₀ := by
      intro J
      refine le_antisymm ?_ ?_
      · rw [Subgroup.closure_le]
        rintro g ⟨hgM, hgpow⟩
        obtain ⟨h, hh, j, hj, rfl⟩ := (mem_sup_iff_mul_of_comm (hJG_le_cent J)).mp hgM
        have hcomm_hj : Commute h j := Subgroup.mem_centralizer_iff.mp (hJG_le_cent J hj) h hh
        have hpow_mul : h ^ Fintype.card P * j ^ Fintype.card P = 1 := by
          rw [← hcomm_hj.mul_pow]; exact hgpow
        have hhj_eq : h ^ Fintype.card P = (j ^ Fintype.card P)⁻¹ := eq_inv_of_mul_eq_one_left hpow_mul
        have hmem_inf : h ^ Fintype.card P ∈ H₀ ⊓ J_G J :=
          ⟨H₀.pow_mem hh _, hhj_eq ▸ (J_G J).inv_mem ((J_G J).pow_mem hj _)⟩
        rw [hH₀_inf_JG J, Subgroup.mem_bot] at hmem_inf
        have hj_powP : j ^ Fintype.card P = 1 := by rw [hmem_inf, one_mul] at hpow_mul; exact hpow_mul
        have hj_powK : j ^ Fintype.card K = 1 := by
          have h1 := congrArg Subtype.val (pow_card_eq_one (x := (⟨j, hJG_le_K J hj⟩ : K)))
          rw [Subgroup.coe_pow] at h1
          exact h1
        have hj1 : j = 1 := eq_one_of_pow_coprime_aux hj_powK hj_powP hcop
        rw [hj1, mul_one]
        exact hh
      · have hx_in : x ∈ twoGen (H₀ ⊔ J_G J) := Subgroup.subset_closure
          ⟨Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers x)), hx_pow_P⟩
        have hyx_pow2 : (y * x) ^ 2 = x ^ 2 := by
          calc (y * x) ^ 2 = y * (x * y * x⁻¹) * x ^ 2 := by rw [sq, sq]; group
            _ = y * y⁻¹ * x ^ 2 := by rw [hxy_inv]
            _ = x ^ 2 := by group
        have hyx_pow2c : (y * x) ^ (2 ^ c) = 1 := by
          have hmul : 2 * 2 ^ (c - 1) = 2 ^ c := by rw [← pow_succ', Nat.sub_add_cancel hc1]
          rw [← hmul, pow_mul, hyx_pow2, ← pow_mul, hmul, hx_pow_2c]
        have hyx_powP : (y * x) ^ Fintype.card P = 1 := by
          have hdvd : 2 ^ c ∣ Fintype.card P := by
            have h1 := orderOf_dvd_card (x := xP)
            rwa [← Subgroup.orderOf_coe, hc_ord] at h1
          obtain ⟨r, hr⟩ := hdvd
          rw [hr, pow_mul, hyx_pow2c, one_pow]
        have hyx_in : y * x ∈ twoGen (H₀ ⊔ J_G J) := Subgroup.subset_closure
          ⟨Subgroup.mem_sup_left (H₀.mul_mem
            (Subgroup.mem_sup_left (Subgroup.mem_zpowers y))
            (Subgroup.mem_sup_right (Subgroup.mem_zpowers x))), hyx_powP⟩
        have hy_in : y ∈ twoGen (H₀ ⊔ J_G J) := by
          have h1 := (twoGen (H₀ ⊔ J_G J)).mul_mem hyx_in ((twoGen (H₀ ⊔ J_G J)).inv_mem hx_in)
          simpa [mul_assoc] using h1
        exact sup_le (Subgroup.zpowers_le.mpr hy_in) (Subgroup.zpowers_le.mpr hx_in)
    -- Recovering `J_G J` from `H₀ ⊔ J_G J` as `{g ∈ H₀ ⊔ J_G J | g ∈ C_G(H₀) ∧ g ^ |K| = 1}`.
    have hrec_J : ∀ (J : Subgroup C₀) (g : G),
        g ∈ J_G J ↔ g ∈ H₀ ⊔ J_G J ∧ g ∈ Subgroup.centralizer (H₀ : Set G) ∧ g ^ Fintype.card K = 1 := by
      intro J g
      constructor
      · intro hg
        refine ⟨Subgroup.mem_sup_right hg, hJG_le_cent J hg, ?_⟩
        have h1 := congrArg Subtype.val (pow_card_eq_one (x := (⟨g, hJG_le_K J hg⟩ : K)))
        rw [Subgroup.coe_pow] at h1
        exact h1
      · rintro ⟨hgM, hgC, hgpowK⟩
        obtain ⟨h, hh, j, hj, rfl⟩ := (mem_sup_iff_mul_of_comm (hJG_le_cent J)).mp hgM
        have hcomm_hj : Commute h j := Subgroup.mem_centralizer_iff.mp (hJG_le_cent J hj) h hh
        have hj_powK : j ^ Fintype.card K = 1 := by
          have h1 := congrArg Subtype.val (pow_card_eq_one (x := (⟨j, hJG_le_K J hj⟩ : K)))
          rw [Subgroup.coe_pow] at h1
          exact h1
        have hh_powK : h ^ Fintype.card K = 1 := by
          rw [hcomm_hj.mul_pow, hj_powK, mul_one] at hgpowK
          exact hgpowK
        have hh1 : h = 1 := by
          have hhK : h ∈ K := by
            have hqK : (QuotientGroup.mk' K h) ^ Fintype.card K = 1 := by
              rw [← map_pow, hh_powK, map_one]
            have hqP : (QuotientGroup.mk' K h) ^ Fintype.card P = 1 := by
              have hcardQ : Fintype.card (G ⧸ K) = Fintype.card P := by
                have hlag := Subgroup.card_mul_index K
                rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
                  Nat.card_eq_fintype_card, hcardG] at hlag
                exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos hlag
              rw [← hcardQ]
              exact pow_card_eq_one
            exact (QuotientGroup.eq_one_iff h).mp (eq_one_of_pow_coprime_aux hqK hqP hcop)
          have hhC : h ∈ Subgroup.centralizer (H₀ : Set G) := by
            have h1 := (Subgroup.centralizer (H₀ : Set G)).mul_mem hgC
              ((Subgroup.centralizer (H₀ : Set G)).inv_mem (hJG_le_cent J hj))
            simpa [mul_assoc] using h1
          have hh_mem : h ∈ H₀ ⊓ (C₀.map K.subtype) := ⟨hh, ⟨⟨h, hhK⟩, hhC, rfl⟩⟩
          rwa [hH₀_inf_C₀, Subgroup.mem_bot] at hh_mem
        rw [hh1, one_mul]
        exact hj
    let DomExtra := (K ⧸ N₀) × Subgroup C₀
    let Ψ : DomExtra → Subgroup G := fun ⟨qK, J⟩ =>
      (H₀ ⊔ J_G J).map (MulAut.conj ((Quotient.out qK : K) : G)).toMonoidHom
    have hΨ_inj : Function.Injective Ψ := by
      rintro ⟨q₁, J₁⟩ ⟨q₂, J₂⟩ hEq
      set t₁ : K := Quotient.out q₁
      set t₂ : K := Quotient.out q₂
      have hconjH₀ : H₀.map (MulAut.conj (t₁ : G)).toMonoidHom =
          H₀.map (MulAut.conj (t₂ : G)).toMonoidHom := by
        have h := congrArg twoGen hEq
        simpa only [Ψ, htwoGen_conj, htwoGen_H₀J] using h
      have hq_eq : q₁ = q₂ := by
        have ht_norm : t₂⁻¹ * t₁ ∈ N₀ := by
          show ((t₂⁻¹ * t₁ : K) : G) ∈ Subgroup.normalizer (H₀ : Set G)
          rw [Subgroup.mem_normalizer_iff_map_conj_eq]
          change H₀.map (MulAut.conj ((t₂ : G)⁻¹ * (t₁ : G))).toMonoidHom = H₀
          calc
            H₀.map (MulAut.conj ((t₂ : G)⁻¹ * (t₁ : G))).toMonoidHom
                = (H₀.map (MulAut.conj (t₁ : G)).toMonoidHom).map
                    (MulAut.conj (t₂ : G)⁻¹).toMonoidHom := by
                  rw [Subgroup.map_map]; congr 1; ext z; simp [MulAut.conj_apply, mul_assoc]
            _ = (H₀.map (MulAut.conj (t₂ : G)).toMonoidHom).map
                    (MulAut.conj (t₂ : G)⁻¹).toMonoidHom := by rw [hconjH₀]
            _ = H₀ := by
                  rw [Subgroup.map_map]
                  have hid : (MulAut.conj (t₂ : G)⁻¹).toMonoidHom.comp
                      (MulAut.conj (t₂ : G)).toMonoidHom = MonoidHom.id G := by
                    ext z; simp [MulAut.conj_apply, mul_assoc]
                  rw [hid, Subgroup.map_id]
        have hmk : (QuotientGroup.mk t₁ : K ⧸ N₀) = QuotientGroup.mk t₂ := by
          rw [QuotientGroup.eq]
          simpa using N₀.inv_mem ht_norm
        rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
        exact hmk
      subst hq_eq
      have hsup_eq : H₀ ⊔ J_G J₁ = H₀ ⊔ J_G J₂ :=
        Subgroup.map_injective (MulAut.conj (t₁ : G)).injective hEq
      have hJG_eq : J_G J₁ = J_G J₂ := by
        ext z
        rw [hrec_J J₁ z, hrec_J J₂ z, hsup_eq]
      have hJ_eq : J₁ = J₂ :=
        Subgroup.map_injective C₀.subtype_injective (Subgroup.map_injective K.subtype_injective hJG_eq)
      exact Prod.ext rfl hJ_eq
    have hΨ_aut : ∀ d : DomExtra,
        Nat.card (MulAut H₀) * Nat.card (MulAut d.2) ≤ Nat.card (MulAut (Ψ d)) := by
      rintro ⟨qK, J⟩
      set t : K := Quotient.out qK
      have eJ : J ≃* J_G J :=
        (Subgroup.equivMapOfInjective J C₀.subtype C₀.subtype_injective).trans
          (Subgroup.equivMapOfInjective (J.map C₀.subtype) K.subtype K.subtype_injective)
      have eM : H₀ × J ≃* Ψ (qK, J) :=
        ((MulEquiv.prodCongr (MulEquiv.refl H₀) eJ).trans
          (supEquivProdOfComm H₀ (J_G J) (hH₀_inf_JG J) (hJG_le_cent J))).trans
          ((MulAut.conj (t : G)).subgroupMap (H₀ ⊔ J_G J))
      rw [← card_mulAut_congr eM]
      exact card_mulAut_prod_ge
    -- Step 5: every `Ψ d` is noncyclic and has cyclic quotient projection mod `K`.
    have hΨ_nc : ∀ d : DomExtra, ¬ IsCyclic (Ψ d) := by
      rintro ⟨qK, J⟩ hcyc
      have hcomm : IsMulCommutative (Ψ (qK, J)) := inferInstance
      set t : K := Quotient.out qK
      have hyM : (t : G) * y * (t : G)⁻¹ ∈ Ψ (qK, J) :=
        ⟨y, Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.mem_zpowers y)), rfl⟩
      have hxM : (t : G) * x * (t : G)⁻¹ ∈ Ψ (qK, J) :=
        ⟨x, Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers x)), rfl⟩
      have hxy_comm : x * y = y * x := by
        have h1 := congrArg Subtype.val (hcomm.is_comm.comm ⟨_, hxM⟩ ⟨_, hyM⟩)
        change ((t : G) * x * (t : G)⁻¹) * ((t : G) * y * (t : G)⁻¹) =
          ((t : G) * y * (t : G)⁻¹) * ((t : G) * x * (t : G)⁻¹) at h1
        have h2 : (MulAut.conj (t : G)) (x * y) = (MulAut.conj (t : G)) (y * x) := by
          simpa [MulAut.conj_apply, mul_assoc] using h1
        exact (MulAut.conj (t : G)).injective h2
      have hy_sq1 : y ^ 2 = 1 := by
        have h1 : y⁻¹ = y := by
          rw [← hxy_inv, hxy_comm]
          group
        calc y ^ 2 = y * y := sq y
          _ = y * y⁻¹ := by conv_rhs => rw [h1]
          _ = 1 := mul_inv_cancel y
      have hdvd : q ∣ 2 := hy_ord ▸ orderOf_dvd_of_pow_eq_one hy_sq1
      have hq_ge3 : 3 ≤ q := by
        have := hq_prime.two_le
        have hne2 : q ≠ 2 := fun h => by
          rw [h] at hq_odd
          exact Nat.not_even_iff_odd.mpr hq_odd even_two
        omega
      have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
      omega
    have hΨ_proj_cyc : ∀ d : DomExtra, IsCyclic ((Ψ d).map (QuotientGroup.mk' K)) := by
      rintro ⟨qK, J⟩
      set t : K := Quotient.out qK
      have hle : (Ψ (qK, J)).map (QuotientGroup.mk' K) ≤ Subgroup.zpowers (QuotientGroup.mk' K x) := by
        rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        have htK : QuotientGroup.mk' K (t : G) = 1 := (QuotientGroup.eq_one_iff (t : G)).mpr t.2
        have hconj_mk : QuotientGroup.mk' K ((t : G) * g * (t : G)⁻¹) = QuotientGroup.mk' K g := by
          simp [map_mul, map_inv, htK]
        change QuotientGroup.mk' K ((t : G) * g * (t : G)⁻¹) ∈ Subgroup.zpowers (QuotientGroup.mk' K x)
        rw [hconj_mk]
        obtain ⟨h, hh, j, hj, rfl⟩ := (mem_sup_iff_mul_of_comm (hJG_le_cent J)).mp hg
        have hjK : QuotientGroup.mk' K j = 1 := (QuotientGroup.eq_one_iff j).mpr (hJG_le_K J hj)
        rw [map_mul, hjK, mul_one]
        have hH₀_le : H₀ ≤ (Subgroup.zpowers (QuotientGroup.mk' K x)).comap (QuotientGroup.mk' K) := by
          refine sup_le ?_ ?_
          · rw [Subgroup.zpowers_le, Subgroup.mem_comap]
            have hyK' : QuotientGroup.mk' K y = 1 := (QuotientGroup.eq_one_iff y).mpr hyK
            rw [hyK']
            exact Subgroup.one_mem _
          · rw [Subgroup.zpowers_le, Subgroup.mem_comap]
            exact Subgroup.mem_zpowers _
        exact hH₀_le hh
      exact isCyclic_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
    -- Step 6: three pairwise disjoint subsets of `{M : Subgroup G | ¬ IsCyclic M}`.
    let S_dir : Finset (Subgroup G) :=
      Finset.univ.filter (fun M : Subgroup G => IsCoprimeDirectSubgroup K P M)
    let S_ext : Finset (Subgroup G) := Finset.univ.image Ψ
    let S_top : Finset (Subgroup G) := {(⊤ : Subgroup G)}
    have hdisj_de : Disjoint S_dir S_ext := by
      rw [Finset.disjoint_left]
      intro M hM₁ hM₂
      rw [Finset.mem_filter] at hM₁
      rcases Finset.mem_image.mp hM₂ with ⟨d, _, rfl⟩
      exact not_isCyclic_map_mk'_of_isCoprimeDirectSubgroup K P (Ψ d) hinf hM₁.2 (hΨ_proj_cyc d)
    have htop_not_dir : (⊤ : Subgroup G) ∉ S_dir := by
      intro hmem
      rw [Finset.mem_filter] at hmem
      obtain ⟨L, J, t, hLP, _, hJKC, htop_eq⟩ := hmem.2
      have hsup_top : L ⊔ J = ⊤ := by
        have h1 := congrArg (Subgroup.map (MulAut.conj (t : G)⁻¹).toMonoidHom) htop_eq
        rw [Subgroup.map_map] at h1
        have hid : (MulAut.conj (t : G)⁻¹).toMonoidHom.comp (MulAut.conj (t : G)).toMonoidHom =
            MonoidHom.id G := by ext z; simp [MulAut.conj_apply, mul_assoc]
        rw [hid, Subgroup.map_id] at h1
        have htop_map : (⊤ : Subgroup G).map (MulAut.conj (t : G)⁻¹).toMonoidHom = ⊤ :=
          Subgroup.map_top_of_surjective _ (MulAut.conj (t : G)⁻¹).surjective
        rw [htop_map] at h1
        exact h1.symm
      apply hact
      intro k hk z hz
      have hzk_fac : ∀ g : G, ∃ l ∈ L, ∃ j ∈ J, g = l * j := fun g =>
        (mem_sup_iff_mul_of_comm (hJKC.trans inf_le_right)).mp (hsup_top.symm ▸ Subgroup.mem_top g)
      obtain ⟨l₁, hl₁, j₁, hj₁, hz_eq⟩ := hzk_fac z
      obtain ⟨l₂, hl₂, j₂, hj₂, hk_eq⟩ := hzk_fac k
      have hj₁_1 : j₁ = 1 := by
        have h1 : l₁⁻¹ * z = j₁ := by rw [hz_eq]; group
        have hmem_inf : j₁ ∈ K ⊓ P :=
          ⟨(hJKC.trans inf_le_left) hj₁, h1 ▸ P.mul_mem (P.inv_mem (hLP hl₁)) hz⟩
        rwa [hinf, Subgroup.mem_bot] at hmem_inf
      have hl₂_1 : l₂ = 1 := by
        have h1 : k * j₂⁻¹ = l₂ := by rw [hk_eq]; group
        have hmem_inf : l₂ ∈ K ⊓ P :=
          ⟨h1 ▸ K.mul_mem hk (K.inv_mem ((hJKC.trans inf_le_left) hj₂)), hLP hl₂⟩
        rwa [hinf, Subgroup.mem_bot] at hmem_inf
      have hzL : z ∈ L := by rw [hz_eq, hj₁_1, mul_one]; exact hl₁
      have hkJ : k ∈ J := by rw [hk_eq, hl₂_1, one_mul]; exact hj₂
      exact Subgroup.mem_centralizer_iff.mp ((hJKC.trans inf_le_right) hkJ) z hzL
    have htop_not_ext : (⊤ : Subgroup G) ∉ S_ext := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨d, _, htop_eq⟩
      have hcyc_top : IsCyclic ((⊤ : Subgroup G).map (QuotientGroup.mk' K)) :=
        htop_eq ▸ hΨ_proj_cyc d
      have hP_cyc : IsCyclic P := by
        let φ : P →* (⊤ : Subgroup G).map (QuotientGroup.mk' K) :=
          { toFun := fun g => ⟨QuotientGroup.mk' K g.1, ⟨g.1, Subgroup.mem_top _, rfl⟩⟩
            map_one' := by apply Subtype.ext; simp
            map_mul' := fun a b => by apply Subtype.ext; simp }
        have hφ_inj : Function.Injective φ := by
          rw [injective_iff_map_eq_one']
          intro g
          constructor
          · intro h
            have h1 : (g : G) ∈ K := (QuotientGroup.eq_one_iff (g : G)).mp (congrArg Subtype.val h)
            have hmem_inf : (g : G) ∈ K ⊓ P := ⟨h1, g.2⟩
            rw [hinf, Subgroup.mem_bot] at hmem_inf
            exact Subtype.ext hmem_inf
          · intro h; rw [h, map_one]
        exact isCyclic_of_injective φ hφ_inj
      exact hPnc hP_cyc
    have hdisj_t : Disjoint (S_dir ∪ S_ext) S_top := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union]
      rintro (h | h)
      · exact htop_not_dir h
      · exact htop_not_ext h
    -- Step 7: bound each of the three sums.
    have hsum_dir : Fintype.card K * noncyclicGaussSum P ≤ ∑ M ∈ S_dir, Nat.card (MulAut M) :=
      card_mul_noncyclicGaussSum_le_sum_coprimeDirect K P hinf hcop
    have hsum_ext : 2 * Fintype.card K ≤ ∑ M ∈ S_ext, Nat.card (MulAut M) := by
      rw [Finset.sum_image (fun a _ b _ h => hΨ_inj h)]
      have hle1 : ∑ d : DomExtra, Nat.card (MulAut H₀) * Nat.card (MulAut d.2) ≤
          ∑ d : DomExtra, Nat.card (MulAut (Ψ d)) :=
        Finset.sum_le_sum (fun d _ => hΨ_aut d)
      refine le_trans ?_ hle1
      have hsum_eq : ∑ d : DomExtra, Nat.card (MulAut H₀) * Nat.card (MulAut d.2) =
          Fintype.card (K ⧸ N₀) * (Nat.card (MulAut H₀) * ∑ J : Subgroup C₀, Nat.card (MulAut J)) := by
        rw [Fintype.sum_prod_type]
        calc
          ∑ _q : K ⧸ N₀, ∑ J : Subgroup C₀, Nat.card (MulAut H₀) * Nat.card (MulAut J)
              = Fintype.card (K ⧸ N₀) *
                  ∑ J : Subgroup C₀, Nat.card (MulAut H₀) * Nat.card (MulAut J) := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ = Fintype.card (K ⧸ N₀) *
                  (Nat.card (MulAut H₀) * ∑ J : Subgroup C₀, Nat.card (MulAut J)) := by
                rw [← Finset.mul_sum]
      rw [hsum_eq]
      have hgauss_C₀ : Nat.card C₀ ≤ ∑ J : Subgroup C₀, Nat.card (MulAut J) := by
        change Nat.card C₀ ≤ gaussSum C₀
        rw [gaussSum_eq_card_add_noncyclic, Nat.card_eq_fintype_card]
        exact Nat.le_add_right _ _
      have hlag_N₀ : Fintype.card (K ⧸ N₀) * Nat.card N₀ = Fintype.card K := by
        have h1 := Subgroup.card_mul_index N₀
        rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card (α := K ⧸ N₀),
          Nat.card_eq_fintype_card (α := K), mul_comm] at h1
        exact h1
      have h2c_ge1 : 1 ≤ 2 ^ (c - 1) := Nat.one_le_pow _ 2 (by decide)
      calc
        2 * Fintype.card K = Fintype.card (K ⧸ N₀) * (2 * Nat.card N₀) := by
          rw [← hlag_N₀]; ring
        _ ≤ Fintype.card (K ⧸ N₀) * ((q - 1) * q * Nat.card C₀) :=
          Nat.mul_le_mul_left _ hN₀_bound
        _ = Fintype.card (K ⧸ N₀) * ((q * (q - 1) * 1) * Nat.card C₀) := by ring
        _ ≤ Fintype.card (K ⧸ N₀) * ((q * (q - 1) * 2 ^ (c - 1)) * Nat.card C₀) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2c_ge1))
        _ ≤ Fintype.card (K ⧸ N₀) * (Nat.card (MulAut H₀) * ∑ J : Subgroup C₀, Nat.card (MulAut J)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hH₀_aut hgauss_C₀)
    have hG_not_comm : ¬ IsMulCommutative G := by
      intro hcomm
      apply hact
      intro k _ z _
      exact hcomm.is_comm.comm z k
    have htop_nc : ¬ IsCyclic (⊤ : Subgroup G) := fun hc =>
      hG_not_comm (by
        have hcG : IsCyclic G := (isCyclic_iff_of_mulEquiv (Subgroup.topEquiv (G := G))).mp hc
        exact inferInstance)
    have hsum_top : 4 ≤ ∑ M ∈ S_top, Nat.card (MulAut M) := by
      simp only [S_top, Finset.sum_singleton]
      exact card_mulAut_noncyclic_ge_four htop_nc
    have hsub_nc : (S_dir ∪ S_ext) ∪ S_top ⊆ Finset.univ.filter (fun M : Subgroup G => ¬ IsCyclic M) := by
      intro M hM
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hM with h1 | h2
      · rcases Finset.mem_union.mp h1 with hdir | hext
        · rw [Finset.mem_filter] at hdir
          exact not_isCyclic_of_isCoprimeDirectSubgroup K P M hinf hdir.2
        · rcases Finset.mem_image.mp hext with ⟨d, _, rfl⟩
          exact hΨ_nc d
      · rw [Finset.mem_singleton.mp h2]
        exact htop_nc
    have htotal : 2 * Fintype.card G + 4 ≤ noncyclicGaussSum G := by
      have h1 : (∑ M ∈ S_dir, Nat.card (MulAut M)) + (∑ M ∈ S_ext, Nat.card (MulAut M)) +
          (∑ M ∈ S_top, Nat.card (MulAut M)) ≤ noncyclicGaussSum G := by
        rw [← Finset.sum_union hdisj_de, ← Finset.sum_union hdisj_t]
        unfold noncyclicGaussSum
        exact Finset.sum_le_sum_of_subset hsub_nc
      have h2 : Fintype.card K * noncyclicGaussSum P + 2 * Fintype.card K = 2 * Fintype.card G := by
        calc
          Fintype.card K * noncyclicGaussSum P + 2 * Fintype.card K
              = Fintype.card K * (noncyclicGaussSum P + 2) := by ring
          _ = Fintype.card K * (2 * Fintype.card P) := by rw [hPsum]
          _ = 2 * (Fintype.card K * Fintype.card P) := by ring
          _ = 2 * Fintype.card G := by rw [hcardG]
      omega
    rw [gaussFun_eq_one_add]
    have hGpos : (0 : ℚ) < (Fintype.card G : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    have hq : (2 : ℚ) * (Fintype.card G : ℚ) + 4 ≤ (noncyclicGaussSum G : ℚ) := by
      exact_mod_cast htotal
    have hdiv : 2 < (noncyclicGaussSum G : ℚ) / (Fintype.card G : ℚ) := by
      rw [lt_div_iff₀ hGpos]
      linarith
    linarith

/-! ### Section B: Sharp boundary families `V₄ ⋊ Z_{3^k}`, `Q₈ ⋊ Z_{3^k}`, and local `Φ₂` bounds -/

private abbrev KleinFour := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

private theorem card_unitsMap_fiber_three {m : ℕ} [NeZero m] (h3m : 3 ∣ m) (ε : (ZMod 3)ˣ) :
    2 * Nat.card {u : (ZMod m)ˣ // ZMod.unitsMap h3m u = ε} = Nat.totient m := by
  have hsurj : Function.Surjective (ZMod.unitsMap h3m) := ZMod.unitsMap_surjective h3m
  obtain ⟨u₀, hu₀⟩ := hsurj ε
  let eFib : (ZMod.unitsMap h3m).ker ≃ {u : (ZMod m)ˣ // ZMod.unitsMap h3m u = ε} :=
    { toFun := fun k => ⟨k.1 * u₀, by rw [map_mul, k.2, one_mul, hu₀]⟩
      invFun := fun u => ⟨u.1 * u₀⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, u.2, hu₀, mul_inv_cancel]⟩
      left_inv := fun k => Subtype.ext (by group)
      right_inv := fun u => Subtype.ext (by group) }
  rw [← Nat.card_congr eFib]
  have hquot : Nat.card ((ZMod m)ˣ ⧸ (ZMod.unitsMap h3m).ker) = 2 := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  have hlag := Subgroup.card_mul_index (ZMod.unitsMap h3m).ker
  rw [Subgroup.index_eq_card, hquot, Nat.card_eq_fintype_card (α := (ZMod m)ˣ),
    ZMod.card_units_eq_totient, mul_comm] at hlag
  exact hlag

private theorem zmod_three_units_val_eq (ε : (ZMod 3)ˣ) :
    (ε : ZMod 3).val = 1 ∨ (ε : ZMod 3).val = 2 := by
  have h : ∀ x : (ZMod 3)ˣ, x = 1 ∨ x = -1 := by decide
  rcases h ε with rfl | rfl
  · left; decide
  · right; decide

private theorem unitsMap_three_mod_eq {m : ℕ} [NeZero m] (h3m : 3 ∣ m) (u : (ZMod m)ˣ) :
    (u : ZMod m).val % 3 = ((ZMod.unitsMap h3m u : (ZMod 3)ˣ) : ZMod 3).val := by
  have h1 : ((ZMod.unitsMap h3m u : (ZMod 3)ˣ) : ZMod 3) =
      ZMod.castHom h3m (ZMod 3) (u : ZMod m) := rfl
  have h2 : (u : ZMod m) = ((u : ZMod m).val : ZMod m) := (ZMod.natCast_zmod_val _).symm
  rw [h1]
  conv_rhs => rw [h2, map_natCast, ZMod.val_natCast]

private theorem isCyclic_of_coprime_prod {A B : Type*} [Group A] [Fintype A]
    [Group B] [Fintype B] (hA : IsCyclic A) (hB : IsCyclic B)
    (hcop : Nat.Coprime (Fintype.card A) (Fintype.card B)) :
    IsCyclic (A × B) := by
  obtain ⟨a, ha⟩ := hA.exists_generator
  obtain ⟨b, hb⟩ := hB.exists_generator
  have hord_a : orderOf a = Fintype.card A := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ha, Nat.card_eq_fintype_card]
  have hord_b : orderOf b = Fintype.card B := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hb, Nat.card_eq_fintype_card]
  have htop : Subgroup.zpowers (a, b) = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by
      rw [Nat.card_zpowers, Prod.orderOf_mk, hord_a, hord_b, hcop.lcm_eq_mul,
        Nat.card_eq_fintype_card, Fintype.card_prod])
  exact ⟨⟨(a, b), fun x => by rw [← Subgroup.mem_zpowers_iff, htop]; trivial⟩⟩

private theorem isCyclic_of_normal_card_two_quot_odd_cyclic {M : Type*} [Group M] [Fintype M]
    (N : Subgroup M) [hN : N.Normal] (hN2 : Nat.card N = 2)
    (hQcyc : IsCyclic (M ⧸ N)) (hQodd : Odd (Nat.card (M ⧸ N))) :
    IsCyclic M := by
  classical
  have hN_cent : N ≤ Subgroup.center M := by
    intro n hn
    rw [Subgroup.mem_center_iff]
    intro g
    have hconj : g * n * g⁻¹ ∈ N := hN.conj_mem n hn g
    by_cases hn1 : n = 1
    · simp [hn1]
    · have hconj_ne1 : g * n * g⁻¹ ≠ 1 := fun h => by
        apply hn1
        have h1 := congrArg (fun z => g⁻¹ * z * g) h
        simpa [mul_assoc] using h1
      have hcard_eq : Fintype.card N = 2 := by rw [← Nat.card_eq_fintype_card]; exact hN2
      have hEq : g * n * g⁻¹ = n := by
        by_contra hne
        let f : Fin 3 → N := ![1, ⟨n, hn⟩, ⟨g * n * g⁻¹, hconj⟩]
        have hfinj : Function.Injective f := by
          intro i j hij
          have hval := congrArg Subtype.val hij
          fin_cases i <;> fin_cases j <;> simp [f] at hval ⊢
          all_goals first
            | exact absurd hval.symm hn1 | exact absurd hval.symm hconj_ne1
            | exact absurd hval hn1
            | exact absurd hval hne | exact absurd hval.symm hne
        have hle := Fintype.card_le_of_injective f hfinj
        rw [Fintype.card_fin, hcard_eq] at hle
        omega
      calc g * n = (g * n * g⁻¹) * g := by group
        _ = n * g := by rw [hEq]
  have hcop : Nat.Coprime (Nat.card N) N.index := by
    rw [hN2, Subgroup.index_eq_card]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 =>
      Nat.not_even_iff_odd.mpr hQodd (even_iff_two_dvd.mpr h2)
  obtain ⟨H, hNH⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hH_cent : H ≤ Subgroup.centralizer (N : Set M) := fun h _ n hn =>
    (Subgroup.mem_center_iff.mp (hN_cent hn) h).symm
  have hinf : N ⊓ H = ⊥ := hNH.disjoint.eq_bot
  have hsup : N ⊔ H = ⊤ := hNH.sup_eq_top
  let e : N × H ≃* M := (supEquivProdOfComm N H hinf hH_cent).trans
    ((MulEquiv.subgroupCongr hsup).trans Subgroup.topEquiv)
  have hNcyc : IsCyclic N := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact isCyclic_of_prime_card hN2
  have hHcyc : IsCyclic H := (isCyclic_iff_of_mulEquiv hNH.symm.QuotientMulEquiv).mp hQcyc
  have hcop_NH : Nat.Coprime (Fintype.card N) (Fintype.card H) := by
    have hHcard : Nat.card H = N.index := hNH.card_right
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hHcard]
    exact hcop
  exact (isCyclic_iff_of_mulEquiv e).mp (isCyclic_of_coprime_prod hNcyc hHcyc hcop_NH)

/-! #### Explicit model `VFourSemidirectOdd m` and `VFourSemidirectThreePow k` -/

private theorem vfourCycle_orbit_prod (x : KleinFour) :
    x * vfourCycle x * (vfourCycle ^ 2) x = 1 := by
  revert x; decide

private theorem vfourCycle_sq_orbit_prod (x : KleinFour) :
    x * (vfourCycle ^ 2) x * vfourCycle x = 1 := by
  revert x; decide

private def v2OfKF (x : KleinFour) : ZMod 2 × ZMod 2 :=
  (Multiplicative.toAdd x.1, Multiplicative.toAdd x.2)

private def kfOfV2 (v : ZMod 2 × ZMod 2) : KleinFour :=
  (Multiplicative.ofAdd v.1, Multiplicative.ofAdd v.2)

private def v2Apply (p : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) (x : ZMod 2 × ZMod 2) :
    ZMod 2 × ZMod 2 :=
  (if x.1 = 0 then (0, 0) else p.1) + (if x.2 = 0 then (0, 0) else p.2)

private def v2Cycle (x : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 := (x.2, x.1 + x.2)
private def v2CycleInv (x : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 := (x.1 + x.2, x.1)

private def vfourApplyPair (p : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) (x : KleinFour) : KleinFour :=
  kfOfV2 (v2Apply p (v2OfKF x))

private abbrev V4AutData :=
  {p : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) // p.1 ≠ (0, 0) ∧ p.2 ≠ (0, 0) ∧ p.1 ≠ p.2}

private noncomputable def vfourAutOfData (d : V4AutData) : MulAut KleinFour :=
  let f : KleinFour →* KleinFour :=
    { toFun := vfourApplyPair d.1
      map_one' := by simp [vfourApplyPair, v2OfKF, v2Apply, kfOfV2]
      map_mul' := by
        have h : ∀ p : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2),
            p.1 ≠ (0, 0) ∧ p.2 ≠ (0, 0) ∧ p.1 ≠ p.2 →
            ∀ x y : ZMod 2 × ZMod 2, v2Apply p (x + y) = v2Apply p x + v2Apply p y := by
          decide
        intro x y
        exact congrArg kfOfV2 (h d.1 d.2 (v2OfKF x) (v2OfKF y)) }
  have hbij : Function.Bijective f := by
    have hinj : Function.Injective f := by
      have h : ∀ p : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2),
          p.1 ≠ (0, 0) ∧ p.2 ≠ (0, 0) ∧ p.1 ≠ p.2 →
          ∀ x y : ZMod 2 × ZMod 2, v2Apply p x = v2Apply p y → x = y := by
        decide
      intro x y hxy
      have hv := h d.1 d.2 (v2OfKF x) (v2OfKF y) (congrArg v2OfKF hxy)
      exact Prod.ext (Multiplicative.toAdd.injective (congrArg Prod.fst hv))
        (Multiplicative.toAdd.injective (congrArg Prod.snd hv))
    exact Finite.injective_iff_bijective.mp hinj
  MulEquiv.ofBijective f hbij

private noncomputable def mulAutKleinFourEquivData : MulAut KleinFour ≃ V4AutData where
  toFun φ :=
    ⟨(v2OfKF (φ (Multiplicative.ofAdd 1, 1)), v2OfKF (φ (1, Multiplicative.ofAdd 1))),
      ⟨fun h => by
        have h1 : φ (Multiplicative.ofAdd 1, 1) = 1 :=
          Prod.ext (Multiplicative.toAdd.injective (congrArg Prod.fst h))
            (Multiplicative.toAdd.injective (congrArg Prod.snd h))
        exact absurd (φ.injective (h1.trans (map_one φ).symm)) (by decide),
       fun h => by
        have h1 : φ (1, Multiplicative.ofAdd 1) = 1 :=
          Prod.ext (Multiplicative.toAdd.injective (congrArg Prod.fst h))
            (Multiplicative.toAdd.injective (congrArg Prod.snd h))
        exact absurd (φ.injective (h1.trans (map_one φ).symm)) (by decide),
       fun h => by
        have h1 : φ (Multiplicative.ofAdd 1, 1) = φ (1, Multiplicative.ofAdd 1) :=
          Prod.ext (Multiplicative.toAdd.injective (congrArg Prod.fst h))
            (Multiplicative.toAdd.injective (congrArg Prod.snd h))
        exact absurd (φ.injective h1) (by decide)⟩⟩
  invFun := vfourAutOfData
  left_inv φ := by
    apply MulEquiv.ext
    intro x
    have hx : ∀ z : KleinFour, z = 1 ∨ z = (Multiplicative.ofAdd 1, 1) ∨
        z = (1, Multiplicative.ofAdd 1) ∨
        z = (Multiplicative.ofAdd 1, 1) * (1, Multiplicative.ofAdd 1) := by decide
    rcases hx x with rfl | rfl | rfl | rfl
    · simp [vfourAutOfData, vfourApplyPair, v2OfKF, v2Apply, kfOfV2]
    · simp [vfourAutOfData, vfourApplyPair, v2OfKF, v2Apply, kfOfV2]
    · simp [vfourAutOfData, vfourApplyPair, v2OfKF, v2Apply, kfOfV2]
    · change kfOfV2 (v2OfKF (φ (Multiplicative.ofAdd 1, 1)) + v2OfKF (φ (1, Multiplicative.ofAdd 1))) =
        φ ((Multiplicative.ofAdd 1, 1) * (1, Multiplicative.ofAdd 1))
      rw [map_mul]; rfl
  right_inv d := by
    apply Subtype.ext
    apply Prod.ext
    · change v2OfKF (vfourApplyPair d.1 (Multiplicative.ofAdd 1, 1)) = d.1.1
      simp [vfourApplyPair, v2OfKF, v2Apply, kfOfV2]
    · change v2OfKF (vfourApplyPair d.1 (1, Multiplicative.ofAdd 1)) = d.1.2
      simp [vfourApplyPair, v2OfKF, v2Apply, kfOfV2]

private theorem card_mulAut_kleinFour : Nat.card (MulAut KleinFour) = 6 := by
  rw [Nat.card_congr mulAutKleinFourEquivData, Nat.card_eq_fintype_card]
  decide

private theorem vfourAut_conj_cycle_unique (β : MulAut KleinFour) :
    ∃! ε : (ZMod 3)ˣ, β * vfourCycle * β⁻¹ = vfourCycle ^ (ε : ZMod 3).val := by
  have hdata : ∀ p : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2),
      p.1 ≠ (0, 0) ∧ p.2 ≠ (0, 0) ∧ p.1 ≠ p.2 →
      ∃ b : Bool,
        (∀ x : ZMod 2 × ZMod 2,
          v2Apply p (v2Cycle x) = (if b then v2CycleInv else v2Cycle) (v2Apply p x)) ∧
        ∀ b' : Bool,
          (∀ x : ZMod 2 × ZMod 2,
            v2Apply p (v2Cycle x) = (if b' then v2CycleInv else v2Cycle) (v2Apply p x)) →
          b' = b := by
    decide
  set d := mulAutKleinFourEquivData β
  have hβ_eq : ∀ x : KleinFour, β x = kfOfV2 (v2Apply d.1 (v2OfKF x)) := fun x =>
    (congrArg (fun f : MulAut KleinFour => f x) (mulAutKleinFourEquivData.left_inv β)).symm
  have hpow_eq : ∀ (b : Bool) (x : KleinFour),
      (vfourCycle ^ (if b then 2 else 1)) x =
        kfOfV2 ((if b then v2CycleInv else v2Cycle) (v2OfKF x)) := by
    intro b x; cases b <;> revert x <;> decide
  obtain ⟨b₀, hb₀, huniq⟩ := hdata d.1 d.2
  let ε₀ : (ZMod 3)ˣ := if b₀ then -1 else 1
  have hval_b : ∀ b : Bool, ((if b then (-1 : (ZMod 3)ˣ) else 1 : (ZMod 3)ˣ) : ZMod 3).val =
      if b then 2 else 1 := by decide
  refine ⟨ε₀, ?_, ?_⟩
  · apply MulEquiv.ext; intro x
    change β (vfourCycle (β.symm x)) = (vfourCycle ^ (ε₀ : ZMod 3).val) x
    rw [hval_b b₀, hpow_eq b₀, hβ_eq]
    have hinv : v2Apply d.1 (v2OfKF (β.symm x)) = v2OfKF x := by
      have h := congrArg v2OfKF (hβ_eq (β.symm x))
      rw [β.apply_symm_apply] at h
      exact h.symm
    exact congrArg kfOfV2 ((hb₀ (v2OfKF (β.symm x))).trans (by rw [hinv]))
  · intro ε hε
    have hcases : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by decide
    let b : Bool := decide (ε = -1)
    have hε_eq : ε = if b then -1 else 1 := by
      rcases hcases ε with rfl | rfl <;> decide
    have hb : ∀ x : ZMod 2 × ZMod 2,
        v2Apply d.1 (v2Cycle x) = (if b then v2CycleInv else v2Cycle) (v2Apply d.1 x) := by
      intro x
      have h1 := congrArg (fun f : MulAut KleinFour => v2OfKF (f (β (kfOfV2 x)))) hε
      change v2OfKF (β (vfourCycle (β.symm (β (kfOfV2 x))))) =
        v2OfKF ((vfourCycle ^ (ε : ZMod 3).val) (β (kfOfV2 x))) at h1
      rw [β.symm_apply_apply, hε_eq, hval_b b, hpow_eq b, hβ_eq, hβ_eq] at h1
      exact h1
    rw [hε_eq, huniq b hb]

private def vfourSwap : MulAut KleinFour where
  toFun x := (x.2, x.1)
  invFun x := (x.2, x.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private theorem vfourAut_order3_conj (σ : MulAut KleinFour) (hord : orderOf σ = 3) :
    ∃ γ : MulAut KleinFour, γ * σ * γ⁻¹ = vfourCycle := by
  have hdata : ∀ p : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2),
      p.1 ≠ (0, 0) ∧ p.2 ≠ (0, 0) ∧ p.1 ≠ p.2 ∧
      v2Apply p (v2Apply p (v2Apply p (1, 0))) = (1, 0) ∧
      v2Apply p (v2Apply p (v2Apply p (0, 1))) = (0, 1) ∧
      (v2Apply p (1, 0) ≠ (1, 0) ∨ v2Apply p (0, 1) ≠ (0, 1)) →
      p = ((0, 1), (1, 1)) ∨ p = ((1, 1), (1, 0)) := by
    decide
  set d := mulAutKleinFourEquivData σ
  have hσ_eq : ∀ x : KleinFour, σ x = kfOfV2 (v2Apply d.1 (v2OfKF x)) := fun x =>
    (congrArg (fun f : MulAut KleinFour => f x) (mulAutKleinFourEquivData.left_inv σ)).symm
  have hσ3 : σ ^ 3 = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
  have hσne1 : σ ≠ 1 := fun h => by rw [h, orderOf_one] at hord; omega
  have hcube : ∀ x : ZMod 2 × ZMod 2, v2Apply d.1 (v2Apply d.1 (v2Apply d.1 x)) = x := by
    intro x
    have h1 := congrArg (fun f : MulAut KleinFour => v2OfKF (f (kfOfV2 x))) hσ3
    simpa [pow_succ, hσ_eq, v2OfKF, kfOfV2] using h1
  have hne : v2Apply d.1 (1, 0) ≠ (1, 0) ∨ v2Apply d.1 (0, 1) ≠ (0, 1) := by
    by_contra h
    push Not at h
    apply hσne1
    apply MulEquiv.ext; intro x
    rw [hσ_eq x]
    have hd1 : d.1 = ((1, 0), (0, 1)) := by
      have h10 : v2Apply d.1 (1, 0) = d.1.1 := by simp [v2Apply]
      have h01 : v2Apply d.1 (0, 1) = d.1.2 := by simp [v2Apply]
      exact Prod.ext (h10.symm.trans h.1) (h01.symm.trans h.2)
    rw [hd1]
    revert x; decide
  rcases hdata d.1 ⟨d.2.1, d.2.2.1, d.2.2.2, hcube (1, 0), hcube (0, 1), hne⟩ with h1 | h2
  · refine ⟨1, ?_⟩
    apply MulEquiv.ext; intro x
    change σ x = vfourCycle x
    rw [hσ_eq x, h1]
    revert x; decide
  · refine ⟨vfourSwap, ?_⟩
    apply MulEquiv.ext; intro x
    change vfourSwap (σ (vfourSwap.symm x)) = vfourCycle x
    rw [hσ_eq, h2]
    revert x; decide

private theorem vfourTwist_inv (m : ℕ) (b : Multiplicative (ZMod m)) :
    vfourTwist m b⁻¹ = (vfourTwist m b)⁻¹ := by
  apply mul_right_cancel (b := vfourTwist m b)
  rw [← vfourTwist_mul, inv_mul_cancel, vfourTwist_one, inv_mul_cancel]

@[simp] private theorem vfourSemidirectOdd_one_fst (m : ℕ) :
    (1 : VFourSemidirectOdd m).fst = 1 := rfl
@[simp] private theorem vfourSemidirectOdd_one_snd (m : ℕ) :
    (1 : VFourSemidirectOdd m).snd = 1 := rfl
@[simp] private theorem vfourSemidirectOdd_mul_fst {m : ℕ} (g₁ g₂ : VFourSemidirectOdd m) :
    (g₁ * g₂).fst = g₁.fst * vfourTwist m g₁.snd g₂.fst := rfl
@[simp] private theorem vfourSemidirectOdd_mul_snd {m : ℕ} (g₁ g₂ : VFourSemidirectOdd m) :
    (g₁ * g₂).snd = g₁.snd * g₂.snd := rfl

theorem card_vfourSemidirectOdd {m : ℕ} [NeZero m] :
    Fintype.card (VFourSemidirectOdd m) = 4 * m := by
  rw [Fintype.card_congr (vfourSemidirectOddEquivProd m), Fintype.card_prod,
    Fintype.card_multiplicative, ZMod.card]
  have h4 : Fintype.card KleinFour = 4 := by decide
  rw [h4]

private theorem vfourSemidirectOdd_pow_snd {m : ℕ} (g : VFourSemidirectOdd m) (n : ℕ) :
    (g ^ n).snd = g.snd ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, vfourSemidirectOdd_mul_snd, ih]

private theorem vfourSemidirectOdd_pow_fst_one {m : ℕ} (x : KleinFour) (n : ℕ) :
    (⟨x, 1⟩ : VFourSemidirectOdd m) ^ n = ⟨x ^ n, 1⟩ := by
  induction n with
  | zero => apply VFourSemidirectOdd.ext <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    apply VFourSemidirectOdd.ext
    · simp [vfourTwist_one]
    · simp

private theorem vfourSemidirectOdd_pow_snd_one {m : ℕ} (b : Multiplicative (ZMod m)) (n : ℕ) :
    (⟨1, b⟩ : VFourSemidirectOdd m) ^ n = ⟨1, b ^ n⟩ := by
  induction n with
  | zero => apply VFourSemidirectOdd.ext <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    apply VFourSemidirectOdd.ext
    · simp
    · simp

private theorem card_mulAut_vfourSemidirectOdd {m : ℕ} (hodd : Odd m) (h3m : 3 ∣ m) :
    have : NeZero m := ⟨by rintro rfl; exact Nat.not_even_iff_odd.mpr hodd ⟨0, rfl⟩⟩
    Nat.card (MulAut (VFourSemidirectOdd m)) = 12 * Nat.totient m := by
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact absurd ⟨0, rfl⟩ (Nat.not_even_iff_odd.mpr hodd)
    · exact hpos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hcop4m : Nat.Coprime 4 m := by
    have h2m : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 =>
      Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2)
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2m.pow_left 2
  have hV4_pow4 : ∀ x : KleinFour, x ^ 4 = 1 := by decide
  have hsnd_one_iff : ∀ g : VFourSemidirectOdd m, g.snd = 1 ↔ g ^ 4 = 1 := by
    intro g
    constructor
    · intro hg
      have heq : g = ⟨g.fst, 1⟩ := VFourSemidirectOdd.ext rfl hg
      rw [heq, vfourSemidirectOdd_pow_fst_one, hV4_pow4]
      rfl
    · intro h4
      have hs4 : g.snd ^ 4 = 1 := by rw [← vfourSemidirectOdd_pow_snd, h4]; rfl
      have hsm : g.snd ^ m = 1 := by
        have h := pow_card_eq_one (x := g.snd)
        simpa [Fintype.card_multiplicative, ZMod.card] using h
      exact eq_one_of_pow_coprime_aux hs4 hsm hcop4m
  have htw_eq : ∀ b : Multiplicative (ZMod m),
      vfourTwist m b = vfourCycle ^ (Multiplicative.toAdd b).val := fun b => by
    simp [vfourTwist, h3m, hm_pos]
  let εOf : MulAut KleinFour → (ZMod 3)ˣ := fun β => Classical.choose (vfourAut_conj_cycle_unique β)
  have hεOf_spec : ∀ β : MulAut KleinFour,
      β * vfourCycle * β⁻¹ = vfourCycle ^ (εOf β : ZMod 3).val := fun β =>
    (Classical.choose_spec (vfourAut_conj_cycle_unique β)).1
  have hεOf_uniq : ∀ (β : MulAut KleinFour) (ε : (ZMod 3)ˣ),
      β * vfourCycle * β⁻¹ = vfourCycle ^ (ε : ZMod 3).val → ε = εOf β := fun β ε h =>
    (Classical.choose_spec (vfourAut_conj_cycle_unique β)).2 ε h
  let Data := Σ β : MulAut KleinFour,
    KleinFour × {u : (ZMod m)ˣ // ZMod.unitsMap h3m u = εOf β}
  have hφ_fst : ∀ (φ : MulAut (VFourSemidirectOdd m)) (x : KleinFour), (φ ⟨x, 1⟩).snd = 1 := by
    intro φ x
    rw [hsnd_one_iff, ← map_pow, vfourSemidirectOdd_pow_fst_one, hV4_pow4]
    exact map_one φ
  have hφ_snd : ∀ (φ : MulAut (VFourSemidirectOdd m)) (g : VFourSemidirectOdd m),
      Multiplicative.toAdd (φ g).snd =
        Multiplicative.toAdd (φ ⟨1, Multiplicative.ofAdd 1⟩).snd * Multiplicative.toAdd g.snd := by
    intro φ g
    have hg : g = ⟨g.fst, 1⟩ * ⟨1, Multiplicative.ofAdd 1⟩ ^ (Multiplicative.toAdd g.snd).val := by
      rw [vfourSemidirectOdd_pow_snd_one]
      apply VFourSemidirectOdd.ext
      · simp [vfourTwist_one]
      · simp only [vfourSemidirectOdd_mul_snd, one_mul]
        apply Multiplicative.toAdd.injective
        simp [nsmul_eq_mul]
    conv_lhs => rw [hg]
    rw [map_mul, map_pow, vfourSemidirectOdd_mul_snd, hφ_fst φ g.fst, one_mul,
      vfourSemidirectOdd_pow_snd]
    simp [nsmul_eq_mul, mul_comm]
  let hGen : VFourSemidirectOdd m := ⟨1, Multiplicative.ofAdd 1⟩
  have hGen_tw : vfourTwist m hGen.snd = vfourCycle := by
    have : Fact (1 < m) := ⟨by obtain ⟨t, ht⟩ := h3m; omega⟩
    simp [hGen, htw_eq, ZMod.val_one]
  have hGen_conj : ∀ x : KleinFour, hGen * ⟨x, 1⟩ * hGen⁻¹ = ⟨vfourCycle x, 1⟩ := fun x => by
    apply VFourSemidirectOdd.ext
    · change (1 * vfourTwist m hGen.snd x) *
          vfourTwist m (hGen.snd * 1) (vfourTwist m hGen.snd⁻¹ 1⁻¹) = vfourCycle x
      simp [hGen_tw]
    · change hGen.snd * 1 * hGen.snd⁻¹ = 1; group
  let toData : MulAut (VFourSemidirectOdd m) → Data := fun φ =>
    let β : MulAut KleinFour :=
      { toFun := fun x => (φ ⟨x, 1⟩).fst
        invFun := fun x => (φ.symm ⟨x, 1⟩).fst
        left_inv := fun x => by
          have h1 : φ ⟨x, 1⟩ = ⟨(φ ⟨x, 1⟩).fst, 1⟩ := VFourSemidirectOdd.ext rfl (hφ_fst φ x)
          have h2 := congrArg (fun g : VFourSemidirectOdd m => (φ.symm g).fst) h1
          simpa using h2.symm
        right_inv := fun x => by
          have h1 : φ.symm ⟨x, 1⟩ = ⟨(φ.symm ⟨x, 1⟩).fst, 1⟩ :=
            VFourSemidirectOdd.ext rfl (hφ_fst φ.symm x)
          have h2 := congrArg (fun g : VFourSemidirectOdd m => (φ g).fst) h1
          simpa using h2.symm
        map_mul' := fun x y => by
          have hxy : (⟨x * y, 1⟩ : VFourSemidirectOdd m) = ⟨x, 1⟩ * ⟨y, 1⟩ := by
            apply VFourSemidirectOdd.ext <;> simp [vfourTwist_one]
          rw [hxy, map_mul, vfourSemidirectOdd_mul_fst, hφ_fst φ x, vfourTwist_one]
          rfl }
    have hu_inv : Multiplicative.toAdd (φ hGen).snd * Multiplicative.toAdd (φ.symm hGen).snd = 1 := by
      have h1 := congrArg (fun g : VFourSemidirectOdd m => Multiplicative.toAdd g.snd)
        (φ.apply_symm_apply hGen)
      rw [hφ_snd φ (φ.symm hGen)] at h1
      simpa [hGen] using h1
    let u : (ZMod m)ˣ := Units.mkOfMulEqOne _ _ hu_inv
    have hu_map : ZMod.unitsMap h3m u = εOf β := by
      refine hεOf_uniq β (ZMod.unitsMap h3m u) ?_
      apply MulEquiv.ext; intro x
      have hphi := congrArg (fun g : VFourSemidirectOdd m => (φ g).fst) (hGen_conj (β.symm x))
      rw [map_mul, map_mul, map_inv] at hphi
      have hβx : φ ⟨β.symm x, 1⟩ = ⟨x, 1⟩ :=
        VFourSemidirectOdd.ext (β.apply_symm_apply x) (hφ_fst φ _)
      rw [hβx] at hphi
      have hlhs : (φ hGen * ⟨x, 1⟩ * (φ hGen)⁻¹).fst = vfourTwist m (φ hGen).snd x := by
        change ((φ hGen).fst * vfourTwist m (φ hGen).snd x) *
            vfourTwist m ((φ hGen).snd * 1) (vfourTwist m (φ hGen).snd⁻¹ (φ hGen).fst⁻¹) = _
        rw [mul_one, ← MulAut.mul_apply, ← vfourTwist_mul, mul_inv_cancel, vfourTwist_one]
        change (φ hGen).fst * vfourTwist m (φ hGen).snd x * (φ hGen).fst⁻¹ = _
        have hcomm : Commute ((φ hGen).fst) (vfourTwist m (φ hGen).snd x) := mul_comm _ _
        rw [hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]
      rw [hlhs, htw_eq] at hphi
      have hmod : (Multiplicative.toAdd (φ hGen).snd).val % 3 =
          ((ZMod.unitsMap h3m u : (ZMod 3)ˣ) : ZMod 3).val := unitsMap_three_mod_eq h3m u
      have hpow_eq : vfourCycle ^ (Multiplicative.toAdd (φ hGen).snd).val =
          vfourCycle ^ ((ZMod.unitsMap h3m u : (ZMod 3)ˣ) : ZMod 3).val := by
        rw [← pow_mod_of_pow_eq_one_aux vfourCycle_pow_three, hmod]
      rw [hpow_eq] at hphi
      exact hphi.symm
    ⟨β, (φ hGen).fst, ⟨u, hu_map⟩⟩
  let ofData : Data → MulAut (VFourSemidirectOdd m) := fun ⟨β, q, ⟨u, hu⟩⟩ =>
    let g_u : VFourSemidirectOdd m := ⟨q, Multiplicative.ofAdd (u : ZMod m)⟩
    have htw_gu : vfourTwist m g_u.snd = β * vfourCycle * β⁻¹ := by
      rw [htw_eq, ← pow_mod_of_pow_eq_one_aux vfourCycle_pow_three]
      change vfourCycle ^ ((u : ZMod m).val % 3) = _
      rw [unitsMap_three_mod_eq h3m u, hu, hεOf_spec β]
    have hgu_pow3 : g_u ^ 3 = ⟨1, g_u.snd ^ 3⟩ := by
      have hstep : g_u ^ 3 = g_u * (g_u * g_u) := by rw [pow_succ, pow_succ, pow_one, mul_assoc]
      rw [hstep]
      apply VFourSemidirectOdd.ext
      · simp only [vfourSemidirectOdd_mul_fst, map_mul]
        have hmod : (u : ZMod m).val % 3 = (εOf β : ZMod 3).val := by
          rw [unitsMap_three_mod_eq h3m u, hu]
        have htw_cyc : vfourTwist m g_u.snd = vfourCycle ^ (εOf β : ZMod 3).val := by
          rw [htw_eq, ← pow_mod_of_pow_eq_one_aux vfourCycle_pow_three]
          change vfourCycle ^ ((u : ZMod m).val % 3) = _
          rw [hmod]
        rcases zmod_three_units_val_eq (εOf β) with h1 | h2
        · rw [h1, pow_one] at htw_cyc
          have htw_sq : vfourTwist m g_u.snd (vfourTwist m g_u.snd q) = (vfourCycle ^ 2) q := by
            rw [htw_cyc, sq]; rfl
          change q * (vfourTwist m g_u.snd q * vfourTwist m g_u.snd (vfourTwist m g_u.snd q)) = 1
          rw [htw_sq, htw_cyc, ← mul_assoc]
          exact vfourCycle_orbit_prod q
        · rw [h2] at htw_cyc
          have htw_sq : vfourTwist m g_u.snd (vfourTwist m g_u.snd q) = vfourCycle q := by
            rw [htw_cyc, ← MulAut.mul_apply, ← pow_add, show 2 + 2 = 3 + 1 by norm_num,
              pow_add, vfourCycle_pow_three, one_mul, pow_one]
          change q * (vfourTwist m g_u.snd q * vfourTwist m g_u.snd (vfourTwist m g_u.snd q)) = 1
          rw [htw_sq, htw_cyc, ← mul_assoc]
          exact vfourCycle_sq_orbit_prod q
      · simp only [vfourSemidirectOdd_mul_snd]
        rw [pow_succ, pow_succ, pow_one, mul_assoc]
    have hgu_pow_m : g_u ^ m = 1 := by
      rcases h3m with ⟨t, ht⟩
      have hpow : g_u ^ m = (g_u ^ 3) ^ t := by
        calc g_u ^ m = g_u ^ (3 * t) := by congr 1
          _ = (g_u ^ 3) ^ t := pow_mul g_u 3 t
      rw [hpow, hgu_pow3, vfourSemidirectOdd_pow_snd_one, ← pow_mul]
      have hsnd_m : g_u.snd ^ (3 * t) = 1 := by
        have h := pow_card_eq_one (x := g_u.snd)
        rw [Fintype.card_multiplicative, ZMod.card] at h
        calc g_u.snd ^ (3 * t) = g_u.snd ^ m := by congr 1; exact ht.symm
          _ = 1 := h
      exact VFourSemidirectOdd.ext rfl hsnd_m
    have hgu_conj : ∀ (k : ℕ) (x : KleinFour),
        g_u ^ k * ⟨β x, 1⟩ = ⟨β ((vfourCycle ^ k) x), 1⟩ * g_u ^ k := by
      have h1 : ∀ x : KleinFour, g_u * ⟨β x, 1⟩ = ⟨β (vfourCycle x), 1⟩ * g_u := fun x => by
        apply VFourSemidirectOdd.ext
        · simp only [vfourSemidirectOdd_mul_fst, vfourTwist_one, MulAut.one_apply, htw_gu]
          change q * (β (vfourCycle (β.symm (β x)))) = β (vfourCycle x) * q
          rw [β.symm_apply_apply]
          exact mul_comm q _
        · simp
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        calc
          g_u ^ (k + 1) * ⟨β x, 1⟩ = g_u ^ k * (g_u * ⟨β x, 1⟩) := by rw [pow_succ, mul_assoc]
          _ = (g_u ^ k * ⟨β (vfourCycle x), 1⟩) * g_u := by rw [h1 x, mul_assoc]
          _ = (⟨β ((vfourCycle ^ k) (vfourCycle x)), 1⟩ * g_u ^ k) * g_u := by rw [ih]
          _ = ⟨β ((vfourCycle ^ (k + 1)) x), 1⟩ * g_u ^ (k + 1) := by
              rw [mul_assoc, ← pow_succ, pow_succ']; rfl
    let f : VFourSemidirectOdd m →* VFourSemidirectOdd m :=
      { toFun := fun g => ⟨β g.fst, 1⟩ * g_u ^ (Multiplicative.toAdd g.snd).val
        map_one' := by simp; rfl
        map_mul' := fun g₁ g₂ => by
          have h1 : g_u ^ (Multiplicative.toAdd (g₁.snd * g₂.snd)).val =
              g_u ^ (Multiplicative.toAdd g₁.snd).val * g_u ^ (Multiplicative.toAdd g₂.snd).val := by
            change g_u ^ (Multiplicative.toAdd g₁.snd + Multiplicative.toAdd g₂.snd).val = _
            rw [ZMod.val_add, pow_mod_of_pow_eq_one_aux hgu_pow_m, pow_add]
          have h2 : (⟨β (g₁.fst * vfourTwist m g₁.snd g₂.fst), 1⟩ : VFourSemidirectOdd m) =
              ⟨β g₁.fst, 1⟩ * ⟨β ((vfourCycle ^ (Multiplicative.toAdd g₁.snd).val) g₂.fst), 1⟩ := by
            apply VFourSemidirectOdd.ext
            · simp [htw_eq, map_mul]
            · simp
          change ⟨β (g₁.fst * vfourTwist m g₁.snd g₂.fst), 1⟩ *
              g_u ^ (Multiplicative.toAdd (g₁.snd * g₂.snd)).val = _
          rw [h1, h2]
          calc
            ⟨β g₁.fst, 1⟩ * ⟨β ((vfourCycle ^ (Multiplicative.toAdd g₁.snd).val) g₂.fst), 1⟩ *
                (g_u ^ (Multiplicative.toAdd g₁.snd).val * g_u ^ (Multiplicative.toAdd g₂.snd).val)
                = ⟨β g₁.fst, 1⟩ *
                  (⟨β ((vfourCycle ^ (Multiplicative.toAdd g₁.snd).val) g₂.fst), 1⟩ *
                    g_u ^ (Multiplicative.toAdd g₁.snd).val) *
                  g_u ^ (Multiplicative.toAdd g₂.snd).val := by group
            _ = ⟨β g₁.fst, 1⟩ * (g_u ^ (Multiplicative.toAdd g₁.snd).val * ⟨β g₂.fst, 1⟩) *
                  g_u ^ (Multiplicative.toAdd g₂.snd).val := by rw [← hgu_conj]
            _ = _ := by group }
    have hfinj : Function.Injective f := by
      rw [injective_iff_map_eq_one']
      intro g
      constructor
      · intro hf
        have hsnd : Multiplicative.toAdd (f g).snd = 0 := by rw [hf]; rfl
        have hsnd_eq : (u : ZMod m) * Multiplicative.toAdd g.snd = 0 := by
          simpa [f, g_u, vfourSemidirectOdd_pow_snd, nsmul_eq_mul, mul_comm] using hsnd
        have hg_snd0 : Multiplicative.toAdd g.snd = 0 := u.isUnit.mul_right_eq_zero.mp hsnd_eq
        have hg_snd1 : g.snd = 1 := Multiplicative.toAdd.injective hg_snd0
        have hfst : β g.fst = 1 := by
          have h1 := congrArg VFourSemidirectOdd.fst hf
          simpa [f, hg_snd1] using h1
        exact VFourSemidirectOdd.ext (β.injective (hfst.trans (map_one β).symm)) hg_snd1
      · intro h; rw [h, map_one]
    MulEquiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have eAut : MulAut (VFourSemidirectOdd m) ≃ Data :=
    { toFun := toData
      invFun := ofData
      left_inv := fun φ => by
        apply MulEquiv.ext
        intro g
        have hg : g = ⟨g.fst, 1⟩ * hGen ^ (Multiplicative.toAdd g.snd).val := by
          rw [vfourSemidirectOdd_pow_snd_one]
          apply VFourSemidirectOdd.ext
          · simp [vfourTwist_one]
          · simp only [vfourSemidirectOdd_mul_snd, one_mul]
            apply Multiplicative.toAdd.injective
            simp [nsmul_eq_mul]
        conv_rhs => rw [hg, map_mul, map_pow]
        have h1 : (⟨(φ ⟨g.fst, 1⟩).fst, 1⟩ : VFourSemidirectOdd m) = φ ⟨g.fst, 1⟩ :=
          VFourSemidirectOdd.ext rfl (hφ_fst φ g.fst).symm
        have h2 : (⟨(φ hGen).fst, Multiplicative.ofAdd (Multiplicative.toAdd (φ hGen).snd)⟩ :
            VFourSemidirectOdd m) = φ hGen := rfl
        change ⟨(φ ⟨g.fst, 1⟩).fst, 1⟩ *
            (⟨(φ hGen).fst, Multiplicative.ofAdd (Multiplicative.toAdd (φ hGen).snd)⟩ :
              VFourSemidirectOdd m) ^ (Multiplicative.toAdd g.snd).val = _
        rw [h1, h2]
      right_inv := fun ⟨β, q, ⟨u, hu⟩⟩ => by
        have hβ : (toData (ofData ⟨β, q, ⟨u, hu⟩⟩)).1 = β := by
          apply MulEquiv.ext; intro x; simp [toData, ofData]
        have : Fact (1 < m) := ⟨by obtain ⟨t, ht⟩ := h3m; omega⟩
        have hq : (toData (ofData ⟨β, q, ⟨u, hu⟩⟩)).2.1 = q := by
          simp [toData, ofData, hGen, ZMod.val_one, vfourTwist_one]
        have hu' : ((toData (ofData ⟨β, q, ⟨u, hu⟩⟩)).2.2.1 : ZMod m) = (u : ZMod m) := by
          simp [toData, ofData, hGen, ZMod.val_one]
        rcases h : toData (ofData ⟨β, q, ⟨u, hu⟩⟩) with ⟨β', q', ⟨u', hu''⟩⟩
        rw [h] at hβ hq hu'
        dsimp only at hβ hq hu'
        subst hβ
        subst hq
        have hu_eq : u' = u := Units.ext hu'
        subst hu_eq
        rfl }
  -- Compute `Nat.card Data = 12 * Nat.totient m`
  classical
  let : Fintype (MulAut KleinFour) := Fintype.ofFinite _
  have hcard_Data : Nat.card Data = 12 * Nat.totient m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ β : MulAut KleinFour,
        2 * Fintype.card (KleinFour × {u : (ZMod m)ˣ // ZMod.unitsMap h3m u = εOf β}) =
          4 * Nat.totient m := fun β => by
      rw [Fintype.card_prod, show Fintype.card KleinFour = 4 by decide,
        ← Nat.card_eq_fintype_card]
      have hf := card_unitsMap_fiber_three h3m (εOf β)
      linarith
    have h2sum : 2 * ∑ β : MulAut KleinFour,
        Fintype.card (KleinFour × {u : (ZMod m)ˣ // ZMod.unitsMap h3m u = εOf β}) =
        2 * (12 * Nat.totient m) := by
      rw [Finset.mul_sum]
      simp_rw [hfib]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
        card_mulAut_kleinFour]
      ring
    omega
  rw [Nat.card_congr eAut, hcard_Data]

/-- **Sharp Boundary Value (`7 / 2`):** for every `k ≥ 1`, `gaussFun (VFourSemidirectThreePow k) = 7 / 2`. -/
theorem gaussFun_vfour_semidirect_three_pow {k : ℕ} (hk : 1 ≤ k) :
    gaussFun (VFourSemidirectThreePow k) = 7 / 2 := by
  classical
  let G := VFourSemidirectThreePow k
  let H := Multiplicative (ZMod (3 ^ k))
  have h3k_pos : 0 < 3 ^ k := pow_pos (by decide) k
  have h3_dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have h3k_odd : Odd (3 ^ k) := (by decide : Odd 3).pow
  let sndHom : G →* H :=
    { toFun := fun g => g.snd
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let V : Subgroup G := sndHom.ker
  have eV : KleinFour ≃* V :=
    { toFun := fun x => ⟨⟨x, 1⟩, rfl⟩
      invFun := fun g => g.1.fst
      left_inv := fun _ => rfl
      right_inv := fun g => Subtype.ext (VFourSemidirectOdd.ext rfl g.2.symm)
      map_mul' := fun x y => Subtype.ext (VFourSemidirectOdd.ext
        (by change x * y = x * vfourTwist (3 ^ k) 1 y; rw [vfourTwist_one]; rfl)
        (by change (1 : H) = 1 * 1; simp)) }
  have hV_nc : ¬ IsCyclic V := by
    intro hcyc
    have hKcyc : IsCyclic KleinFour := (isCyclic_iff_of_mulEquiv eV).mpr hcyc
    have hle := IsCyclic.card_pow_eq_one_le (α := KleinFour) (by decide : 0 < 2)
    have h4 : Fintype.card {x : KleinFour // x ^ 2 = 1} = 4 := by decide
    have hle' : Fintype.card {x : KleinFour // x ^ 2 = 1} ≤ 2 := by
      simpa [Fintype.card_subtype] using hle
    omega
  have hV_card : Nat.card V = 4 := by
    rw [← Nat.card_congr eV.toEquiv, Nat.card_eq_fintype_card]; decide
  have hnc_iff : ∀ M : Subgroup G, ¬ IsCyclic M ↔ V ≤ M := by
    intro M
    constructor
    · intro hMnc
      by_contra hnot
      apply hMnc
      let N : Subgroup M := V.subgroupOf M
      have hNnorm : N.Normal := inferInstance
      have hNlt : Nat.card N < 4 := by
        have hle : Nat.card N ≤ Nat.card V := by
          rw [Nat.card_congr (Subgroup.equivMapOfInjective N M.subtype M.subtype_injective).toEquiv]
          exact Subgroup.card_le_of_le (by rintro _ ⟨x, hx, rfl⟩; exact hx)
        have hne : Nat.card N ≠ 4 := fun h4 => by
          apply hnot
          have heq : N.map M.subtype = V :=
            Subgroup.eq_of_le_of_card_ge (by rintro _ ⟨x, hx, rfl⟩; exact hx) (by
              rw [← Nat.card_congr (Subgroup.equivMapOfInjective N M.subtype M.subtype_injective).toEquiv,
                h4, hV_card])
          rw [← heq]
          rintro _ ⟨x, _, rfl⟩; exact x.2
        omega
      have hNdvd : Nat.card N ∣ 4 := by
        rw [← hV_card,
          Nat.card_congr (Subgroup.equivMapOfInjective N M.subtype M.subtype_injective).toEquiv]
        exact Subgroup.card_dvd_of_le (by rintro _ ⟨x, hx, rfl⟩; exact hx)
      let πM : M →* H := sndHom.comp M.subtype
      have hker : πM.ker = N := rfl
      have eQ : (M ⧸ N) ≃* πM.range :=
        (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange πM)
      have hQcyc : IsCyclic (M ⧸ N) := (isCyclic_iff_of_mulEquiv eQ).mpr inferInstance
      have hQodd : Odd (Nat.card (M ⧸ N)) := by
        have hdvd : Nat.card (M ⧸ N) ∣ 3 ^ k := by
          rw [Nat.card_congr eQ.toEquiv]
          have h1 := Subgroup.card_subgroup_dvd_card πM.range
          simpa [H, Nat.card_eq_fintype_card, ZMod.card] using h1
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        intro h2
        exact Nat.not_even_iff_odd.mpr h3k_odd (even_iff_two_dvd.mpr (h2.trans hdvd))
      have hNpos : 0 < Nat.card N := Nat.card_pos
      have hN12 : Nat.card N = 1 ∨ Nat.card N = 2 := by
        have : Nat.card N ≤ 3 := by omega
        interval_cases h : Nat.card N
        · left; rfl
        · right; rfl
        · exact absurd hNdvd (by decide)
      rcases hN12 with h1 | h2
      · have hNbot : N = ⊥ := Subgroup.eq_bot_of_card_eq N h1
        have hπ_inj : Function.Injective πM := (MonoidHom.ker_eq_bot_iff πM).mp (hker.trans hNbot)
        exact isCyclic_of_injective πM hπ_inj
      · exact isCyclic_of_normal_card_two_quot_odd_cyclic N h2 hQcyc hQodd
    · intro hVM hMcyc
      exact hV_nc (isCyclic_of_injective (Subgroup.inclusion hVM) (Subgroup.inclusion_injective hVM))
  -- Correspondence `Subgroup H ≃ {M : Subgroup G // V ≤ M}` via `L ↦ L.comap sndHom`.
  have hsum_nc : noncyclicGaussSum G =
      ∑ L : Subgroup H, Nat.card (MulAut (L.comap sndHom)) := by
    unfold noncyclicGaussSum
    symm
    refine Finset.sum_bij (fun (L : Subgroup H) _ => L.comap sndHom) ?_ ?_ ?_ ?_
    · intro L _
      rw [Finset.mem_filter, hnc_iff]
      refine ⟨Finset.mem_univ _, fun g hg => ?_⟩
      change sndHom g ∈ L
      rw [show sndHom g = 1 from hg]
      exact L.one_mem
    · intro L₁ _ L₂ _ hEq
      ext b
      have h := SetLike.ext_iff.mp hEq ⟨1, b⟩
      simpa [Subgroup.mem_comap, sndHom] using h
    · intro M hM
      rw [Finset.mem_filter, hnc_iff] at hM
      refine ⟨M.map sndHom, Finset.mem_univ _, ?_⟩
      ext g
      simp only [Subgroup.mem_comap, Subgroup.mem_map]
      constructor
      · rintro ⟨m, hm, hmg⟩
        have hgm : g * m⁻¹ ∈ V := by
          change sndHom (g * m⁻¹) = 1
          rw [map_mul, map_inv, hmg, mul_inv_cancel]
        have h1 := M.mul_mem (hM.2 hgm) hm
        simpa [mul_assoc] using h1
      · intro hg; exact ⟨g, hg, rfl⟩
    · intro _ _; rfl
  -- Evaluate `Nat.card (MulAut (L.comap sndHom))` for `L ≠ ⊤` vs `L = ⊤`.
  have hne_top : ∀ L : Subgroup H, L ≠ ⊤ →
      Nat.card (MulAut (L.comap sndHom)) = 6 * Nat.card (MulAut L) := by
    intro L hLne
    have hL_dvd3 : ∀ b ∈ L, 3 ∣ (Multiplicative.toAdd b).val := by
      intro b hb
      by_contra hndvd
      have hcop3 : Nat.Coprime (Multiplicative.toAdd b).val (3 ^ k) :=
        ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hndvd).symm.pow_right k
      have hunit : IsUnit (Multiplicative.toAdd b) := by
        rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd b), ZMod.isUnit_iff_coprime]
        exact hcop3
      apply hLne
      refine top_unique fun y _ => ?_
      obtain ⟨u, hu⟩ := hunit
      have hy : y = b ^ ((((u⁻¹ : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) * Multiplicative.toAdd y).val) := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val,
          mul_comm _ (Multiplicative.toAdd b), ← mul_assoc, ← hu, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, one_mul]
      rw [hy]
      exact L.pow_mem hb _
    have htw_triv : ∀ b ∈ L, vfourTwist (3 ^ k) b = 1 := fun b hb => by
      simp only [vfourTwist, h3_dvd, h3k_pos, and_self, ↓reduceIte]
      rcases hL_dvd3 b hb with ⟨t, ht⟩
      rw [ht, pow_mul, vfourCycle_pow_three, one_pow]
    let eProd : KleinFour × L ≃* (L.comap sndHom : Subgroup G) :=
      { toFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
        invFun := fun g => (g.1.fst, ⟨g.1.snd, g.2⟩)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun p₁ p₂ => Subtype.ext (VFourSemidirectOdd.ext
          (by change p₁.1 * p₂.1 = p₁.1 * vfourTwist (3 ^ k) p₁.2.1 p₂.1; rw [htw_triv p₁.2.1 p₁.2.2]; rfl) rfl) }
    have hcop_VL : Nat.Coprime (Nat.card KleinFour) (Nat.card L) := by
      have h4 : Nat.card KleinFour = 4 := by rw [Nat.card_eq_fintype_card]; decide
      rw [h4]
      have hdvd : Nat.card L ∣ 3 ^ k := by
        have h := Subgroup.card_subgroup_dvd_card L
        simpa [H, Nat.card_eq_fintype_card, ZMod.card] using h
      have hLodd : Odd (Nat.card L) := by
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        intro h2
        exact Nat.not_even_iff_odd.mpr h3k_odd (even_iff_two_dvd.mpr (h2.trans hdvd))
      have h2L : Nat.Coprime 2 (Nat.card L) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 =>
          Nat.not_even_iff_odd.mpr hLodd (even_iff_two_dvd.mpr h2)
      simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2L.pow_left 2
    rw [← card_mulAut_congr eProd, card_mulAut_prod_of_coprime hcop_VL, card_mulAut_kleinFour]
  have htop_val : Nat.card (MulAut ((⊤ : Subgroup H).comap sndHom)) = 12 * Nat.totient (3 ^ k) := by
    have htop_eq : (⊤ : Subgroup H).comap sndHom = ⊤ := Subgroup.comap_top sndHom
    rw [htop_eq, card_mulAut_congr Subgroup.topEquiv]
    exact card_mulAut_vfourSemidirectOdd h3k_odd h3_dvd
  have hH_top_aut : Nat.card (MulAut (⊤ : Subgroup H)) = Nat.totient (3 ^ k) := by
    rw [card_mulAut_congr Subgroup.topEquiv, IsCyclic.card_mulAut H, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card]
  have hH_gauss : ∑ L : Subgroup H, Nat.card (MulAut L) = 3 ^ k := by
    have h := cyclic_gaussSum_eq_card H
    have hcyc : ∀ L : Subgroup H, IsCyclic L := fun _ => inferInstance
    have hfilt : Finset.univ.filter (fun L : Subgroup H => IsCyclic L) = Finset.univ := by
      ext L; simp [hcyc L]
    rw [hfilt] at h
    simpa [H, Fintype.card_multiplicative, ZMod.card] using h
  have hnc_val : noncyclicGaussSum G = 10 * 3 ^ k := by
    rw [hsum_nc]
    have hsplit : ∑ L : Subgroup H, Nat.card (MulAut (L.comap sndHom)) =
        Nat.card (MulAut ((⊤ : Subgroup H).comap sndHom)) +
        ∑ L ∈ (Finset.univ : Finset (Subgroup H)).erase ⊤,
          Nat.card (MulAut (L.comap sndHom)) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (⊤ : Subgroup H))).symm
    have herase_eq : ∑ L ∈ (Finset.univ : Finset (Subgroup H)).erase ⊤,
          Nat.card (MulAut (L.comap sndHom)) =
        6 * ∑ L ∈ (Finset.univ : Finset (Subgroup H)).erase ⊤, Nat.card (MulAut L) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun L hL => hne_top L (Finset.ne_of_mem_erase hL)
    have hH_split : Nat.card (MulAut (⊤ : Subgroup H)) +
        ∑ L ∈ (Finset.univ : Finset (Subgroup H)).erase ⊤, Nat.card (MulAut L) = 3 ^ k := by
      rw [Finset.add_sum_erase (s := Finset.univ) (f := fun L : Subgroup H => Nat.card (MulAut L))
        (Finset.mem_univ (⊤ : Subgroup H)), hH_gauss]
    have htot : Nat.totient (3 ^ k) = 2 * 3 ^ (k - 1) := by
      rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) hk]
      ring
    have h3k_eq : 3 ^ k = 3 * 3 ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [hsplit, htop_val, herase_eq]
    rw [hH_top_aut] at hH_split
    omega
  rw [gaussFun_eq_one_add, hnc_val, card_vfourSemidirectOdd]
  have h3k_ne : (3 : ℚ) ^ k ≠ 0 := by positivity
  push_cast
  field_simp [h3k_ne]
  ring

/-! #### Explicit model `QEightSemidirectOdd m` and `QEightSemidirectThreePow k` -/

private theorem q8Cycle_orbit_prod_central (q : QuaternionGroup 2) :
    (q * q8Cycle q * (q8Cycle ^ 2) q = 1 ∨
      q * q8Cycle q * (q8Cycle ^ 2) q = QuaternionGroup.a 2) ∧
    (q * (q8Cycle ^ 2) q * q8Cycle q = 1 ∨
      q * (q8Cycle ^ 2) q * q8Cycle q = QuaternionGroup.a 2) := by
  revert q; decide

private theorem q8_a2_comm (x : QuaternionGroup 2) :
    QuaternionGroup.a 2 * x = x * QuaternionGroup.a 2 := by
  revert x; decide

private theorem q8_a2_sq : (QuaternionGroup.a 2 : QuaternionGroup 2) ^ 2 = 1 := by decide

private theorem q8Cycle_fix_a2 : q8Cycle (QuaternionGroup.a 2) = QuaternionGroup.a 2 := by decide

private def q8ApplyPair (p : QuaternionGroup 2 × QuaternionGroup 2) :
    QuaternionGroup 2 → QuaternionGroup 2
  | QuaternionGroup.a i => p.1 ^ i.val
  | QuaternionGroup.xa j => p.2 * p.1 ^ j.val

private abbrev Q8AutData :=
  {p : QuaternionGroup 2 × QuaternionGroup 2 //
    p.1 ^ 2 = QuaternionGroup.a 2 ∧ p.2 ^ 2 = QuaternionGroup.a 2 ∧ p.2 * p.1 = p.1⁻¹ * p.2}

private noncomputable def q8AutOfData (d : Q8AutData) : MulAut (QuaternionGroup 2) :=
  let f : QuaternionGroup 2 →* QuaternionGroup 2 :=
    { toFun := q8ApplyPair d.1
      map_one' := rfl
      map_mul' := by
        have h : ∀ p : QuaternionGroup 2 × QuaternionGroup 2,
            p.1 ^ 2 = QuaternionGroup.a 2 ∧ p.2 ^ 2 = QuaternionGroup.a 2 ∧
              p.2 * p.1 = p.1⁻¹ * p.2 →
            ∀ x y : QuaternionGroup 2,
              q8ApplyPair p (x * y) = q8ApplyPair p x * q8ApplyPair p y := by
          decide
        exact h d.1 d.2 }
  have hbij : Function.Bijective f := by
    have hinj : Function.Injective f := by
      have h : ∀ p : QuaternionGroup 2 × QuaternionGroup 2,
          p.1 ^ 2 = QuaternionGroup.a 2 ∧ p.2 ^ 2 = QuaternionGroup.a 2 ∧
            p.2 * p.1 = p.1⁻¹ * p.2 →
          ∀ x y : QuaternionGroup 2, q8ApplyPair p x = q8ApplyPair p y → x = y := by
        decide
      exact fun x y hxy => h d.1 d.2 x y hxy
    exact Finite.injective_iff_bijective.mp hinj
  MulEquiv.ofBijective f hbij

private theorem mulAut_q8_fix_a2 (φ : MulAut (QuaternionGroup 2)) :
    φ (QuaternionGroup.a 2) = QuaternionGroup.a 2 := by
  have hsq : (φ (QuaternionGroup.a 2)) ^ 2 = 1 := by
    rw [← map_pow, q8_a2_sq, map_one]
  have hne1 : φ (QuaternionGroup.a 2) ≠ 1 := fun h =>
    absurd (φ.injective (h.trans (map_one φ).symm)) (by decide)
  have huniq : ∀ x : QuaternionGroup 2, x ^ 2 = 1 → x ≠ 1 → x = QuaternionGroup.a 2 := by decide
  exact huniq _ hsq hne1

private noncomputable def mulAutQ8EquivData : MulAut (QuaternionGroup 2) ≃ Q8AutData where
  toFun φ :=
    ⟨(φ (QuaternionGroup.a 1), φ (QuaternionGroup.xa 0)),
      ⟨by rw [← map_pow, show (QuaternionGroup.a 1 : QuaternionGroup 2) ^ 2 = QuaternionGroup.a 2 by decide,
            mulAut_q8_fix_a2],
       by rw [← map_pow, show (QuaternionGroup.xa 0 : QuaternionGroup 2) ^ 2 = QuaternionGroup.a 2 by decide,
            mulAut_q8_fix_a2],
       by rw [← map_mul, ← map_inv, ← map_mul]; congr 1⟩⟩
  invFun := q8AutOfData
  left_inv φ := by
    apply MulEquiv.ext
    intro x
    have h2 : (QuaternionGroup.a 2 : QuaternionGroup 2) = QuaternionGroup.a 1 ^ 2 := by decide
    have h3 : (QuaternionGroup.a 3 : QuaternionGroup 2) = QuaternionGroup.a 1 ^ 3 := by decide
    have hx1 : (QuaternionGroup.xa 1 : QuaternionGroup 2) = QuaternionGroup.xa 0 * QuaternionGroup.a 1 := by decide
    have hx2 : (QuaternionGroup.xa 2 : QuaternionGroup 2) = QuaternionGroup.xa 0 * QuaternionGroup.a 1 ^ 2 := by decide
    have hx3 : (QuaternionGroup.xa 3 : QuaternionGroup 2) = QuaternionGroup.xa 0 * QuaternionGroup.a 1 ^ 3 := by decide
    cases x with
    | a i =>
      fin_cases i
      · change φ (QuaternionGroup.a 1) ^ 0 = φ 1; simp
      · change φ (QuaternionGroup.a 1) ^ 1 = φ (QuaternionGroup.a 1); simp
      · change φ (QuaternionGroup.a 1) ^ 2 = φ (QuaternionGroup.a 2); rw [h2, map_pow]
      · change φ (QuaternionGroup.a 1) ^ 3 = φ (QuaternionGroup.a 3); rw [h3, map_pow]
    | xa j =>
      fin_cases j
      · change φ (QuaternionGroup.xa 0) * φ (QuaternionGroup.a 1) ^ 0 = φ (QuaternionGroup.xa 0); simp
      · change φ (QuaternionGroup.xa 0) * φ (QuaternionGroup.a 1) ^ 1 = φ (QuaternionGroup.xa 1)
        rw [hx1, map_mul, pow_one]
      · change φ (QuaternionGroup.xa 0) * φ (QuaternionGroup.a 1) ^ 2 = φ (QuaternionGroup.xa 2)
        rw [hx2, map_mul, map_pow]
      · change φ (QuaternionGroup.xa 0) * φ (QuaternionGroup.a 1) ^ 3 = φ (QuaternionGroup.xa 3)
        rw [hx3, map_mul, map_pow]
  right_inv d := by
    apply Subtype.ext
    apply Prod.ext
    · change d.1.1 ^ 1 = d.1.1; exact pow_one _
    · change d.1.2 * d.1.1 ^ 0 = d.1.2; simp

private theorem q8Aut_conj_cycle_unique (β : MulAut (QuaternionGroup 2)) :
    ∃! p : QuaternionGroup 2 × (ZMod 3)ˣ,
      β * q8Cycle * β⁻¹ = MulAut.conj p.1 * q8Cycle ^ (p.2 : ZMod 3).val ∧
      p.1 * (q8Cycle ^ (p.2 : ZMod 3).val) p.1 * (q8Cycle ^ (2 * (p.2 : ZMod 3).val)) p.1 = 1 := by
  have hdata_ex : ∀ d : QuaternionGroup 2 × QuaternionGroup 2,
      d.1 ^ 2 = QuaternionGroup.a 2 ∧ d.2 ^ 2 = QuaternionGroup.a 2 ∧ d.2 * d.1 = d.1⁻¹ * d.2 →
      ∃ p : QuaternionGroup 2 × Bool,
        let f := if p.2 then q8CycleInvFun else q8CycleFun
        let f2 := if p.2 then q8CycleFun else q8CycleInvFun
        (∀ x : QuaternionGroup 2,
          q8ApplyPair d (q8CycleFun x) = p.1 * f (q8ApplyPair d x) * p.1⁻¹) ∧
        p.1 * f p.1 * f2 p.1 = 1 := by
    decide
  have hdata_uniq : ∀ d : QuaternionGroup 2 × QuaternionGroup 2,
      d.1 ^ 2 = QuaternionGroup.a 2 ∧ d.2 ^ 2 = QuaternionGroup.a 2 ∧ d.2 * d.1 = d.1⁻¹ * d.2 →
      ∀ p₁ p₂ : QuaternionGroup 2 × Bool,
        ((∀ x : QuaternionGroup 2,
            q8ApplyPair d (q8CycleFun x) =
              p₁.1 * (if p₁.2 then q8CycleInvFun else q8CycleFun) (q8ApplyPair d x) * p₁.1⁻¹) ∧
          p₁.1 * (if p₁.2 then q8CycleInvFun else q8CycleFun) p₁.1 *
            (if p₁.2 then q8CycleFun else q8CycleInvFun) p₁.1 = 1) →
        ((∀ x : QuaternionGroup 2,
            q8ApplyPair d (q8CycleFun x) =
              p₂.1 * (if p₂.2 then q8CycleInvFun else q8CycleFun) (q8ApplyPair d x) * p₂.1⁻¹) ∧
          p₂.1 * (if p₂.2 then q8CycleInvFun else q8CycleFun) p₂.1 *
            (if p₂.2 then q8CycleFun else q8CycleInvFun) p₂.1 = 1) →
        p₁ = p₂ := by
    decide
  set d := mulAutQ8EquivData β
  have hβ_eq : ∀ x : QuaternionGroup 2, β x = q8ApplyPair d.1 x := fun x =>
    (congrArg (fun f : MulAut (QuaternionGroup 2) => f x) (mulAutQ8EquivData.left_inv β)).symm
  have hpow1 : ∀ (b : Bool) (x : QuaternionGroup 2),
      (q8Cycle ^ (if b then 2 else 1)) x = (if b then q8CycleInvFun else q8CycleFun) x := by
    intro b x; cases b <;> revert x <;> decide
  have hpow2 : ∀ (b : Bool) (x : QuaternionGroup 2),
      (q8Cycle ^ (2 * (if b then 2 else 1))) x = (if b then q8CycleFun else q8CycleInvFun) x := by
    intro b x; cases b <;> revert x <;> decide
  have hval_b : ∀ b : Bool, ((if b then (-1 : (ZMod 3)ˣ) else 1 : (ZMod 3)ˣ) : ZMod 3).val =
      if b then 2 else 1 := by decide
  obtain ⟨⟨q₀, b₀⟩, hconj₀, hnorm₀⟩ := hdata_ex d.1 d.2
  let ε₀ : (ZMod 3)ˣ := if b₀ then -1 else 1
  refine ⟨(q₀, ε₀), ⟨?_, ?_⟩, ?_⟩
  · apply MulEquiv.ext
    intro x
    change β (q8Cycle (β.symm x)) = q₀ * (q8Cycle ^ (ε₀ : ZMod 3).val) x * q₀⁻¹
    rw [hval_b b₀, hpow1 b₀, hβ_eq]
    have h1 := hconj₀ (β.symm x)
    have hinv : q8ApplyPair d.1 (β.symm x) = x := by rw [← hβ_eq]; exact β.apply_symm_apply x
    rwa [hinv] at h1
  · rw [hval_b b₀, hpow1 b₀, hpow2 b₀]
    exact hnorm₀
  · rintro ⟨q, ε⟩ ⟨hconj, hnorm⟩
    have hcases : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by decide
    let b : Bool := decide (ε = -1)
    have hε_eq : ε = if b then -1 else 1 := by
      rcases hcases ε with rfl | rfl <;> decide
    have hp : (∀ x : QuaternionGroup 2,
          q8ApplyPair d.1 (q8CycleFun x) = q * (if b then q8CycleInvFun else q8CycleFun) (q8ApplyPair d.1 x) * q⁻¹) ∧
        q * (if b then q8CycleInvFun else q8CycleFun) q * (if b then q8CycleFun else q8CycleInvFun) q = 1 := by
      constructor
      · intro x
        have h1 := congrArg (fun f : MulAut (QuaternionGroup 2) => f (β x)) hconj
        change β (q8Cycle (β.symm (β x))) = q * (q8Cycle ^ (ε : ZMod 3).val) (β x) * q⁻¹ at h1
        rw [β.symm_apply_apply, hε_eq, hval_b b, hpow1 b] at h1
        rw [hβ_eq, hβ_eq] at h1
        exact h1
      · rw [hε_eq, hval_b b, hpow1 b, hpow2 b] at hnorm
        exact hnorm
    have hpeq := hdata_uniq d.1 d.2 (q, b) (q₀, b₀) hp ⟨hconj₀, hnorm₀⟩
    have hq_eq : q = q₀ := congrArg Prod.fst hpeq
    have hb_eq : b = b₀ := congrArg Prod.snd hpeq
    exact Prod.ext hq_eq (by rw [hε_eq, hb_eq])

private theorem q8Aut_order3_conj (σ : MulAut (QuaternionGroup 2)) (hord : orderOf σ = 3) :
    ∃ γ : MulAut (QuaternionGroup 2), γ * σ * γ⁻¹ = q8Cycle := by
  have hdata : ∀ d : QuaternionGroup 2 × QuaternionGroup 2,
      d.1 ^ 2 = QuaternionGroup.a 2 ∧ d.2 ^ 2 = QuaternionGroup.a 2 ∧ d.2 * d.1 = d.1⁻¹ * d.2 →
      (∀ x : QuaternionGroup 2, q8ApplyPair d (q8ApplyPair d (q8ApplyPair d x)) = x) →
      (∃ x : QuaternionGroup 2, q8ApplyPair d x ≠ x) →
      ∃ g : QuaternionGroup 2 × QuaternionGroup 2,
        (g.1 ^ 2 = QuaternionGroup.a 2 ∧ g.2 ^ 2 = QuaternionGroup.a 2 ∧ g.2 * g.1 = g.1⁻¹ * g.2) ∧
        ∀ x : QuaternionGroup 2,
          q8ApplyPair g (q8ApplyPair d x) = q8CycleFun (q8ApplyPair g x) := by
    decide
  set d := mulAutQ8EquivData σ
  have hσ_eq : ∀ x : QuaternionGroup 2, σ x = q8ApplyPair d.1 x := fun x =>
    (congrArg (fun f : MulAut (QuaternionGroup 2) => f x) (mulAutQ8EquivData.left_inv σ)).symm
  have hσ3 : σ ^ 3 = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
  have hσne1 : σ ≠ 1 := fun h => by rw [h, orderOf_one] at hord; omega
  have hcube : ∀ x : QuaternionGroup 2, q8ApplyPair d.1 (q8ApplyPair d.1 (q8ApplyPair d.1 x)) = x := by
    intro x
    have h1 := congrArg (fun f : MulAut (QuaternionGroup 2) => f x) hσ3
    simpa [pow_succ, hσ_eq] using h1
  have hne : ∃ x : QuaternionGroup 2, q8ApplyPair d.1 x ≠ x := by
    by_contra hall
    push Not at hall
    apply hσne1
    apply MulEquiv.ext
    intro x
    exact (hσ_eq x).trans (hall x)
  obtain ⟨g, hg_valid, hg⟩ := hdata d.1 d.2 hcube hne
  let γ : MulAut (QuaternionGroup 2) := q8AutOfData ⟨g, hg_valid⟩
  refine ⟨γ, ?_⟩
  apply MulEquiv.ext
  intro x
  change γ (σ (γ.symm x)) = q8Cycle x
  rw [hσ_eq]
  have h1 := hg (γ.symm x)
  have hinv : q8ApplyPair g (γ.symm x) = x := γ.apply_symm_apply x
  rw [hinv] at h1
  exact h1

@[simp] private theorem qeightSemidirectOdd_one_fst (m : ℕ) :
    (1 : QEightSemidirectOdd m).fst = 1 := rfl
@[simp] private theorem qeightSemidirectOdd_one_snd (m : ℕ) :
    (1 : QEightSemidirectOdd m).snd = 1 := rfl
@[simp] private theorem qeightSemidirectOdd_mul_fst {m : ℕ} (g₁ g₂ : QEightSemidirectOdd m) :
    (g₁ * g₂).fst = g₁.fst * q8Twist m g₁.snd g₂.fst := rfl
@[simp] private theorem qeightSemidirectOdd_mul_snd {m : ℕ} (g₁ g₂ : QEightSemidirectOdd m) :
    (g₁ * g₂).snd = g₁.snd * g₂.snd := rfl

theorem card_qeightSemidirectOdd {m : ℕ} [NeZero m] :
    Fintype.card (QEightSemidirectOdd m) = 8 * m := by
  rw [Fintype.card_congr (qeightSemidirectOddEquivProd m), Fintype.card_prod,
    Fintype.card_multiplicative, ZMod.card]
  have h8 : Fintype.card (QuaternionGroup 2) = 8 := by decide
  rw [h8]

private theorem qeightSemidirectOdd_pow_snd {m : ℕ} (g : QEightSemidirectOdd m) (n : ℕ) :
    (g ^ n).snd = g.snd ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, qeightSemidirectOdd_mul_snd, ih]

private theorem qeightSemidirectOdd_pow_fst_one {m : ℕ} (x : QuaternionGroup 2) (n : ℕ) :
    (⟨x, 1⟩ : QEightSemidirectOdd m) ^ n = ⟨x ^ n, 1⟩ := by
  induction n with
  | zero => apply QEightSemidirectOdd.ext <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    apply QEightSemidirectOdd.ext
    · simp [q8Twist_one]
    · simp

private theorem qeightSemidirectOdd_pow_snd_one {m : ℕ} (b : Multiplicative (ZMod m)) (n : ℕ) :
    (⟨1, b⟩ : QEightSemidirectOdd m) ^ n = ⟨1, b ^ n⟩ := by
  induction n with
  | zero => apply QEightSemidirectOdd.ext <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    apply QEightSemidirectOdd.ext
    · simp
    · simp

private theorem card_mulAut_qeightSemidirectOdd {m : ℕ} (hodd : Odd m) (h3m : 3 ∣ m) :
    have : NeZero m := ⟨by rintro rfl; exact Nat.not_even_iff_odd.mpr hodd ⟨0, rfl⟩⟩
    Nat.card (MulAut (QEightSemidirectOdd m)) = 12 * Nat.totient m := by
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact absurd (⟨0, rfl⟩ : Even 0) (Nat.not_even_iff_odd.mpr hodd)
    · exact hpos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hcop8m : Nat.Coprime 8 m := by
    have h2m : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 =>
      Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2)
    simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2m.pow_left 3
  have hQ8_pow8 : ∀ x : QuaternionGroup 2, x ^ 8 = 1 := by decide
  have hsnd_one_iff : ∀ g : QEightSemidirectOdd m, g.snd = 1 ↔ g ^ 8 = 1 := by
    intro g
    constructor
    · intro hg
      have heq : g = ⟨g.fst, 1⟩ := QEightSemidirectOdd.ext rfl hg
      rw [heq, qeightSemidirectOdd_pow_fst_one, hQ8_pow8]
      rfl
    · intro h8
      have hs8 : g.snd ^ 8 = 1 := by rw [← qeightSemidirectOdd_pow_snd, h8]; rfl
      have hsm : g.snd ^ m = 1 := by
        have h := pow_card_eq_one (x := g.snd)
        simpa [Fintype.card_multiplicative, ZMod.card] using h
      exact eq_one_of_pow_coprime_aux hs8 hsm hcop8m
  have htw_eq : ∀ b : Multiplicative (ZMod m),
      q8Twist m b = q8Cycle ^ (Multiplicative.toAdd b).val := fun b => by
    simp [q8Twist, h3m, hm_pos]
  let pairOf : MulAut (QuaternionGroup 2) → QuaternionGroup 2 × (ZMod 3)ˣ :=
    fun β => Classical.choose (q8Aut_conj_cycle_unique β)
  have hpairOf_spec : ∀ β : MulAut (QuaternionGroup 2),
      β * q8Cycle * β⁻¹ = MulAut.conj (pairOf β).1 * q8Cycle ^ ((pairOf β).2 : ZMod 3).val ∧
      (pairOf β).1 * (q8Cycle ^ ((pairOf β).2 : ZMod 3).val) (pairOf β).1 *
        (q8Cycle ^ (2 * ((pairOf β).2 : ZMod 3).val)) (pairOf β).1 = 1 := fun β =>
    (Classical.choose_spec (q8Aut_conj_cycle_unique β)).1
  have hpairOf_uniq : ∀ (β : MulAut (QuaternionGroup 2)) (q : QuaternionGroup 2) (ε : (ZMod 3)ˣ),
      β * q8Cycle * β⁻¹ = MulAut.conj q * q8Cycle ^ (ε : ZMod 3).val →
      q * (q8Cycle ^ (ε : ZMod 3).val) q * (q8Cycle ^ (2 * (ε : ZMod 3).val)) q = 1 →
      (q, ε) = pairOf β := fun β q ε h1 h2 =>
    (Classical.choose_spec (q8Aut_conj_cycle_unique β)).2 (q, ε) ⟨h1, h2⟩
  let Data := Σ β : MulAut (QuaternionGroup 2),
    {u : (ZMod m)ˣ // ZMod.unitsMap h3m u = (pairOf β).2}
  have hφ_fst : ∀ (φ : MulAut (QEightSemidirectOdd m)) (x : QuaternionGroup 2), (φ ⟨x, 1⟩).snd = 1 := by
    intro φ x
    rw [hsnd_one_iff, ← map_pow, qeightSemidirectOdd_pow_fst_one, hQ8_pow8]
    exact map_one φ
  have hφ_snd : ∀ (φ : MulAut (QEightSemidirectOdd m)) (g : QEightSemidirectOdd m),
      Multiplicative.toAdd (φ g).snd =
        Multiplicative.toAdd (φ ⟨1, Multiplicative.ofAdd 1⟩).snd * Multiplicative.toAdd g.snd := by
    intro φ g
    have hg : g = ⟨g.fst, 1⟩ * ⟨1, Multiplicative.ofAdd 1⟩ ^ (Multiplicative.toAdd g.snd).val := by
      rw [qeightSemidirectOdd_pow_snd_one]
      apply QEightSemidirectOdd.ext
      · simp [q8Twist_one]
      · simp only [qeightSemidirectOdd_mul_snd, one_mul]
        apply Multiplicative.toAdd.injective
        simp [nsmul_eq_mul]
    conv_lhs => rw [hg]
    rw [map_mul, map_pow, qeightSemidirectOdd_mul_snd, hφ_fst φ g.fst, one_mul,
      qeightSemidirectOdd_pow_snd]
    simp [nsmul_eq_mul, mul_comm]
  let hGen : QEightSemidirectOdd m := ⟨1, Multiplicative.ofAdd 1⟩
  have hGen_tw : q8Twist m hGen.snd = q8Cycle := by
    have : Fact (1 < m) := ⟨by obtain ⟨t, ht⟩ := h3m; omega⟩
    simp [hGen, htw_eq, ZMod.val_one]
  have hGen_pow_m : hGen ^ m = 1 := by
    rw [qeightSemidirectOdd_pow_snd_one]
    apply QEightSemidirectOdd.ext
    · rfl
    · have h := pow_card_eq_one (x := (Multiplicative.ofAdd 1 : Multiplicative (ZMod m)))
      simpa [Fintype.card_multiplicative, ZMod.card] using h
  have hGen_conj : ∀ y : QuaternionGroup 2, hGen * ⟨y, 1⟩ * hGen⁻¹ = ⟨q8Cycle y, 1⟩ := fun y => by
    apply QEightSemidirectOdd.ext
    · change (1 * q8Twist m hGen.snd y) *
          q8Twist m (hGen.snd * 1) (q8Twist m hGen.snd⁻¹ 1⁻¹) = q8Cycle y
      rw [one_mul, hGen_tw, inv_one, map_one, map_one, mul_one]
    · change hGen.snd * 1 * hGen.snd⁻¹ = 1; group
  have hcube_formula : ∀ (g : QEightSemidirectOdd m) (ε : (ZMod 3)ˣ),
      (Multiplicative.toAdd g.snd).val % 3 = (ε : ZMod 3).val →
      g ^ 3 = ⟨g.fst * (q8Cycle ^ (ε : ZMod 3).val) g.fst *
        (q8Cycle ^ (2 * (ε : ZMod 3).val)) g.fst, g.snd ^ 3⟩ := by
    intro g ε hmod
    have hstep : g ^ 3 = g * (g * g) := by rw [pow_succ, pow_succ, pow_one, mul_assoc]
    rw [hstep]
    apply QEightSemidirectOdd.ext
    · simp only [qeightSemidirectOdd_mul_fst, map_mul]
      have htw1 : q8Twist m g.snd = q8Cycle ^ (ε : ZMod 3).val := by
        rw [htw_eq, ← pow_mod_of_pow_eq_one_aux q8Cycle_pow_three, hmod]
      have htw2 : q8Twist m g.snd (q8Twist m g.snd g.fst) =
          (q8Cycle ^ (2 * (ε : ZMod 3).val)) g.fst := by
        rw [htw1, ← MulAut.mul_apply, ← pow_add, two_mul]
      rw [htw2, htw1, mul_assoc]
    · simp only [qeightSemidirectOdd_mul_snd]
      rw [pow_succ, pow_succ, pow_one, mul_assoc]
  let toPair : MulAut (QEightSemidirectOdd m) →
      MulAut (QuaternionGroup 2) × (ZMod m)ˣ := fun φ =>
    let β : MulAut (QuaternionGroup 2) :=
      { toFun := fun x => (φ ⟨x, 1⟩).fst
        invFun := fun x => (φ.symm ⟨x, 1⟩).fst
        left_inv := fun x => by
          have h1 : φ ⟨x, 1⟩ = ⟨(φ ⟨x, 1⟩).fst, 1⟩ := QEightSemidirectOdd.ext rfl (hφ_fst φ x)
          have h2 := congrArg (fun g : QEightSemidirectOdd m => (φ.symm g).fst) h1
          simpa using h2.symm
        right_inv := fun x => by
          have h1 : φ.symm ⟨x, 1⟩ = ⟨(φ.symm ⟨x, 1⟩).fst, 1⟩ :=
            QEightSemidirectOdd.ext rfl (hφ_fst φ.symm x)
          have h2 := congrArg (fun g : QEightSemidirectOdd m => (φ g).fst) h1
          simpa using h2.symm
        map_mul' := fun x y => by
          have hxy : (⟨x * y, 1⟩ : QEightSemidirectOdd m) = ⟨x, 1⟩ * ⟨y, 1⟩ := by
            apply QEightSemidirectOdd.ext <;> simp [q8Twist_one]
          rw [hxy, map_mul, qeightSemidirectOdd_mul_fst, hφ_fst φ x, q8Twist_one]
          rfl }
    have hu_inv : Multiplicative.toAdd (φ hGen).snd * Multiplicative.toAdd (φ.symm hGen).snd = 1 := by
      have h1 := congrArg (fun g : QEightSemidirectOdd m => Multiplicative.toAdd g.snd)
        (φ.apply_symm_apply hGen)
      rw [hφ_snd φ (φ.symm hGen)] at h1
      simpa [hGen] using h1
    (β, Units.mkOfMulEqOne _ _ hu_inv)
  have htoPair_spec : ∀ φ : MulAut (QEightSemidirectOdd m),
      ((φ hGen).fst, ZMod.unitsMap h3m (toPair φ).2) = pairOf (toPair φ).1 := by
    intro φ
    set β := (toPair φ).1
    set u := (toPair φ).2
    set ε := ZMod.unitsMap h3m u
    have hmod : (Multiplicative.toAdd (φ hGen).snd).val % 3 = (ε : ZMod 3).val :=
      unitsMap_three_mod_eq h3m u
    refine hpairOf_uniq β (φ hGen).fst ε ?_ ?_
    · apply MulEquiv.ext
      intro x
      have hconj := hGen_conj (β.symm x)
      have hphi := congrArg (fun g : QEightSemidirectOdd m => (φ g).fst) hconj
      rw [map_mul, map_mul, map_inv] at hphi
      have hβx : φ ⟨β.symm x, 1⟩ = ⟨x, 1⟩ :=
        QEightSemidirectOdd.ext (β.apply_symm_apply x) (hφ_fst φ _)
      rw [hβx] at hphi
      have hlhs : (φ hGen * ⟨x, 1⟩ * (φ hGen)⁻¹).fst =
          (φ hGen).fst * q8Twist m (φ hGen).snd x * (φ hGen).fst⁻¹ := by
        change ((φ hGen).fst * q8Twist m (φ hGen).snd x) *
            q8Twist m ((φ hGen).snd * 1) (q8Twist m (φ hGen).snd⁻¹ (φ hGen).fst⁻¹) = _
        rw [mul_one, ← MulAut.mul_apply, ← q8Twist_mul, mul_inv_cancel, q8Twist_one]
        rfl
      rw [hlhs, htw_eq, ← pow_mod_of_pow_eq_one_aux q8Cycle_pow_three, hmod] at hphi
      exact hphi.symm
    · set c := (φ hGen).fst * (q8Cycle ^ (ε : ZMod 3).val) (φ hGen).fst *
          (q8Cycle ^ (2 * (ε : ZMod 3).val)) (φ hGen).fst
      have h3 := hcube_formula (φ hGen) ε hmod
      have hcent : c = 1 ∨ c = QuaternionGroup.a 2 := by
        rcases zmod_three_units_val_eq ε with h1 | h2
        · have h := (q8Cycle_orbit_prod_central (φ hGen).fst).1
          simpa [c, h1] using h
        · have h := (q8Cycle_orbit_prod_central (φ hGen).fst).2
          have h4 : q8Cycle ^ (2 * 2) = q8Cycle := by
            rw [show 2 * 2 = 3 + 1 by norm_num, pow_add, q8Cycle_pow_three, one_mul, pow_one]
          simpa [c, h2, h4] using h
      rcases hcent with hc1 | hca2
      · exact hc1
      · exfalso
        rcases h3m with ⟨t, ht⟩
        have ht_odd : Odd t := by
          rw [ht] at hodd
          exact (Nat.odd_mul.mp hodd).2
        have hpow_m : (φ hGen) ^ m = 1 := by rw [← map_pow, hGen_pow_m, map_one]
        set b3 : Multiplicative (ZMod m) := (φ hGen).snd ^ 3
        have hc_comm : ∀ n : ℕ, (⟨QuaternionGroup.a 2, b3⟩ : QEightSemidirectOdd m) ^ n =
            ⟨(QuaternionGroup.a 2) ^ n, b3 ^ n⟩ := by
          intro n
          induction n with
          | zero => apply QEightSemidirectOdd.ext <;> simp
          | succ n ihn =>
            rw [pow_succ, pow_succ, pow_succ, ihn]
            apply QEightSemidirectOdd.ext
            · simp only [qeightSemidirectOdd_mul_fst]
              have hfix : ∀ b : Multiplicative (ZMod m), q8Twist m b (QuaternionGroup.a 2) = QuaternionGroup.a 2 := by
                intro b
                rw [htw_eq]
                have hfix_pow : ∀ r : ℕ, (q8Cycle ^ r) (QuaternionGroup.a 2) = QuaternionGroup.a 2 := by
                  intro r
                  induction r with
                  | zero => rfl
                  | succ r ihr => rw [pow_succ', MulAut.mul_apply, ihr, q8Cycle_fix_a2]
                exact hfix_pow _
              rw [hfix]
            · rfl
        have hpow_3t : (φ hGen) ^ m = ((φ hGen) ^ 3) ^ t := by
          conv_lhs => arg 2; rw [ht]
          rw [pow_mul]
        have hpow_t : (⟨QuaternionGroup.a 2, b3⟩ : QEightSemidirectOdd m) ^ t = 1 := by
          rw [hpow_3t, h3] at hpow_m
          change (⟨c, b3⟩ : QEightSemidirectOdd m) ^ t = 1 at hpow_m
          rwa [hca2] at hpow_m
        rw [hc_comm t] at hpow_t
        have ha2_pow : (QuaternionGroup.a 2 : QuaternionGroup 2) ^ t = 1 :=
          congrArg QEightSemidirectOdd.fst hpow_t
        obtain ⟨r, rfl⟩ := ht_odd
        rw [pow_add, pow_mul, q8_a2_sq, one_pow, one_mul, pow_one] at ha2_pow
        exact absurd ha2_pow (by decide)
  let toData : MulAut (QEightSemidirectOdd m) → Data := fun φ =>
    ⟨(toPair φ).1, ⟨(toPair φ).2, congrArg Prod.snd (htoPair_spec φ)⟩⟩
  let ofData : Data → MulAut (QEightSemidirectOdd m) := fun ⟨β, ⟨u, hu⟩⟩ =>
    let q : QuaternionGroup 2 := (pairOf β).1
    let g_u : QEightSemidirectOdd m := ⟨q, Multiplicative.ofAdd (u : ZMod m)⟩
    have hmod : (Multiplicative.toAdd g_u.snd).val % 3 = ((pairOf β).2 : ZMod 3).val := by
      change (u : ZMod m).val % 3 = _
      rw [unitsMap_three_mod_eq h3m u, hu]
    have hgu_pow3 : g_u ^ 3 = ⟨1, g_u.snd ^ 3⟩ := by
      rw [hcube_formula g_u (pairOf β).2 hmod, (hpairOf_spec β).2]
    have hgu_pow_m : g_u ^ m = 1 := by
      rcases h3m with ⟨t, ht⟩
      have hpow_3t : g_u ^ m = (g_u ^ 3) ^ t := by
        calc g_u ^ m = g_u ^ (3 * t) := by congr 1
          _ = (g_u ^ 3) ^ t := pow_mul g_u 3 t
      rw [hpow_3t, hgu_pow3, qeightSemidirectOdd_pow_snd_one, ← pow_mul]
      have hsnd_m : g_u.snd ^ (3 * t) = 1 := by
        have h := pow_card_eq_one (x := g_u.snd)
        rw [Fintype.card_multiplicative, ZMod.card] at h
        calc g_u.snd ^ (3 * t) = g_u.snd ^ m := by congr 1; exact ht.symm
          _ = 1 := h
      exact QEightSemidirectOdd.ext rfl hsnd_m
    have hgu_conj : ∀ (k : ℕ) (x : QuaternionGroup 2),
        g_u ^ k * ⟨β x, 1⟩ = ⟨β ((q8Cycle ^ k) x), 1⟩ * g_u ^ k := by
      have h1 : ∀ x : QuaternionGroup 2, g_u * ⟨β x, 1⟩ = ⟨β (q8Cycle x), 1⟩ * g_u := fun x => by
        apply QEightSemidirectOdd.ext
        · simp only [qeightSemidirectOdd_mul_fst, q8Twist_one, MulAut.one_apply]
          have htw_gu : q8Twist m g_u.snd = q8Cycle ^ ((pairOf β).2 : ZMod 3).val := by
            rw [htw_eq, ← pow_mod_of_pow_eq_one_aux q8Cycle_pow_three, hmod]
          rw [htw_gu]
          have hspec := congrArg (fun f : MulAut (QuaternionGroup 2) => f (β x)) (hpairOf_spec β).1
          change β (q8Cycle (β.symm (β x))) = q * (q8Cycle ^ ((pairOf β).2 : ZMod 3).val) (β x) * q⁻¹ at hspec
          rw [β.symm_apply_apply] at hspec
          calc q * (q8Cycle ^ ((pairOf β).2 : ZMod 3).val) (β x)
              = (q * (q8Cycle ^ ((pairOf β).2 : ZMod 3).val) (β x) * q⁻¹) * q := by group
            _ = β (q8Cycle x) * q := by rw [← hspec]
        · simp
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        calc
          g_u ^ (k + 1) * ⟨β x, 1⟩ = g_u ^ k * (g_u * ⟨β x, 1⟩) := by rw [pow_succ, mul_assoc]
          _ = (g_u ^ k * ⟨β (q8Cycle x), 1⟩) * g_u := by rw [h1 x, mul_assoc]
          _ = (⟨β ((q8Cycle ^ k) (q8Cycle x)), 1⟩ * g_u ^ k) * g_u := by rw [ih]
          _ = ⟨β ((q8Cycle ^ (k + 1)) x), 1⟩ * g_u ^ (k + 1) := by
              rw [mul_assoc, ← pow_succ, pow_succ']; rfl
    let f : QEightSemidirectOdd m →* QEightSemidirectOdd m :=
      { toFun := fun g => ⟨β g.fst, 1⟩ * g_u ^ (Multiplicative.toAdd g.snd).val
        map_one' := by simp; rfl
        map_mul' := fun g₁ g₂ => by
          have h1 : g_u ^ (Multiplicative.toAdd (g₁.snd * g₂.snd)).val =
              g_u ^ (Multiplicative.toAdd g₁.snd).val * g_u ^ (Multiplicative.toAdd g₂.snd).val := by
            change g_u ^ (Multiplicative.toAdd g₁.snd + Multiplicative.toAdd g₂.snd).val = _
            rw [ZMod.val_add, pow_mod_of_pow_eq_one_aux hgu_pow_m, pow_add]
          have h2 : (⟨β (g₁.fst * q8Twist m g₁.snd g₂.fst), 1⟩ : QEightSemidirectOdd m) =
              ⟨β g₁.fst, 1⟩ * ⟨β ((q8Cycle ^ (Multiplicative.toAdd g₁.snd).val) g₂.fst), 1⟩ := by
            apply QEightSemidirectOdd.ext
            · simp [htw_eq, map_mul]
            · simp
          change ⟨β (g₁.fst * q8Twist m g₁.snd g₂.fst), 1⟩ *
              g_u ^ (Multiplicative.toAdd (g₁.snd * g₂.snd)).val = _
          rw [h1, h2]
          calc
            ⟨β g₁.fst, 1⟩ * ⟨β ((q8Cycle ^ (Multiplicative.toAdd g₁.snd).val) g₂.fst), 1⟩ *
                (g_u ^ (Multiplicative.toAdd g₁.snd).val * g_u ^ (Multiplicative.toAdd g₂.snd).val)
                = ⟨β g₁.fst, 1⟩ *
                  (⟨β ((q8Cycle ^ (Multiplicative.toAdd g₁.snd).val) g₂.fst), 1⟩ *
                    g_u ^ (Multiplicative.toAdd g₁.snd).val) *
                  g_u ^ (Multiplicative.toAdd g₂.snd).val := by group
            _ = ⟨β g₁.fst, 1⟩ * (g_u ^ (Multiplicative.toAdd g₁.snd).val * ⟨β g₂.fst, 1⟩) *
                  g_u ^ (Multiplicative.toAdd g₂.snd).val := by rw [← hgu_conj]
            _ = _ := by group }
    have hfinj : Function.Injective f := by
      rw [injective_iff_map_eq_one']
      intro g
      constructor
      · intro hf
        have hsnd : Multiplicative.toAdd (f g).snd = 0 := by rw [hf]; rfl
        have hsnd_eq : (u : ZMod m) * Multiplicative.toAdd g.snd = 0 := by
          simpa [f, g_u, qeightSemidirectOdd_pow_snd, nsmul_eq_mul, mul_comm] using hsnd
        have hg_snd0 : Multiplicative.toAdd g.snd = 0 := u.isUnit.mul_right_eq_zero.mp hsnd_eq
        have hg_snd1 : g.snd = 1 := Multiplicative.toAdd.injective hg_snd0
        have hfst : β g.fst = 1 := by
          have h1 := congrArg QEightSemidirectOdd.fst hf
          simpa [f, hg_snd1] using h1
        exact QEightSemidirectOdd.ext (β.injective (hfst.trans (map_one β).symm)) hg_snd1
      · intro h; rw [h, map_one]
    MulEquiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  let eAut : MulAut (QEightSemidirectOdd m) ≃ Data :=
    { toFun := toData
      invFun := ofData
      left_inv := fun φ => by
        apply MulEquiv.ext
        intro g
        have hg : g = ⟨g.fst, 1⟩ * hGen ^ (Multiplicative.toAdd g.snd).val := by
          rw [qeightSemidirectOdd_pow_snd_one]
          apply QEightSemidirectOdd.ext
          · simp [q8Twist_one]
          · simp only [qeightSemidirectOdd_mul_snd, one_mul]
            apply Multiplicative.toAdd.injective
            simp [nsmul_eq_mul]
        conv_rhs => rw [hg, map_mul, map_pow]
        have h1 : (⟨(φ ⟨g.fst, 1⟩).fst, 1⟩ : QEightSemidirectOdd m) = φ ⟨g.fst, 1⟩ :=
          QEightSemidirectOdd.ext rfl (hφ_fst φ g.fst).symm
        have h2 : (⟨(pairOf (toPair φ).1).1,
            Multiplicative.ofAdd (Multiplicative.toAdd (φ hGen).snd)⟩ :
            QEightSemidirectOdd m) = φ hGen :=
          QEightSemidirectOdd.ext (congrArg Prod.fst (htoPair_spec φ)).symm rfl
        change ⟨(φ ⟨g.fst, 1⟩).fst, 1⟩ *
            (⟨(pairOf (toPair φ).1).1,
              Multiplicative.ofAdd (Multiplicative.toAdd (φ hGen).snd)⟩ :
              QEightSemidirectOdd m) ^ (Multiplicative.toAdd g.snd).val = _
        rw [h1, h2]
      right_inv := fun ⟨β, ⟨u, hu⟩⟩ => by
        have : Fact (1 < m) := ⟨by obtain ⟨t, ht⟩ := h3m; omega⟩
        have hβ : (toData (ofData ⟨β, ⟨u, hu⟩⟩)).1 = β := by
          apply MulEquiv.ext; intro x; simp [toData, toPair, ofData]
        have hu' : ((toData (ofData ⟨β, ⟨u, hu⟩⟩)).2.1 : ZMod m) = (u : ZMod m) := by
          simp [toData, toPair, ofData, hGen, ZMod.val_one]
        rcases h : toData (ofData ⟨β, ⟨u, hu⟩⟩) with ⟨β', ⟨u', hu''⟩⟩
        rw [h] at hβ hu'
        dsimp only at hβ hu'
        subst hβ
        have hu_eq : u' = u := Units.ext hu'
        subst hu_eq
        rfl }
  classical
  let : Fintype (MulAut (QuaternionGroup 2)) := Fintype.ofFinite _
  have hcard_Data : Nat.card Data = 12 * Nat.totient m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ β : MulAut (QuaternionGroup 2),
        2 * Fintype.card {u : (ZMod m)ˣ // ZMod.unitsMap h3m u = (pairOf β).2} =
          Nat.totient m := fun β => by
      rw [← Nat.card_eq_fintype_card]
      exact card_unitsMap_fiber_three h3m (pairOf β).2
    have h2sum : 2 * ∑ β : MulAut (QuaternionGroup 2),
        Fintype.card {u : (ZMod m)ˣ // ZMod.unitsMap h3m u = (pairOf β).2} =
        2 * (12 * Nat.totient m) := by
      rw [Finset.mul_sum]
      simp_rw [hfib]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
        card_mulAut_quaternion_eight]
      ring
    omega
  rw [Nat.card_congr eAut, hcard_Data]

/-- **Sharp Boundary Value (`3`):** for every `k ≥ 1`, `gaussFun (QEightSemidirectThreePow k) = 3`. -/
theorem gaussFun_qeight_semidirect_three_pow {k : ℕ} (hk : 1 ≤ k) :
    gaussFun (QEightSemidirectThreePow k) = 3 := by
  classical
  let G := QEightSemidirectThreePow k
  let H := Multiplicative (ZMod (3 ^ k))
  have h3k_pos : 0 < 3 ^ k := pow_pos (by decide) k
  have h3_dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have h3k_odd : Odd (3 ^ k) := (by decide : Odd 3).pow
  let sndHom : G →* H :=
    { toFun := fun g => g.snd
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let Q : Subgroup G := sndHom.ker
  have eQ : QuaternionGroup 2 ≃* Q :=
    { toFun := fun x => ⟨⟨x, 1⟩, rfl⟩
      invFun := fun g => g.1.fst
      left_inv := fun _ => rfl
      right_inv := fun g => Subtype.ext (QEightSemidirectOdd.ext rfl g.2.symm)
      map_mul' := fun x y => Subtype.ext (QEightSemidirectOdd.ext
        (by change x * y = x * q8Twist (3 ^ k) 1 y; rw [q8Twist_one]; rfl)
        (by change (1 : H) = 1 * 1; simp)) }
  have hQ_nc : ¬ IsCyclic Q := by
    intro hcyc
    have hcomm : IsMulCommutative (QuaternionGroup 2) := by
      have : IsCyclic (QuaternionGroup 2) := (isCyclic_iff_of_mulEquiv eQ).mpr hcyc
      exact inferInstance
    exact absurd (hcomm.is_comm.comm (QuaternionGroup.a 1) (QuaternionGroup.xa 0)) (by decide)
  have hQ_card : Nat.card Q = 8 := by
    rw [← Nat.card_congr eQ.toEquiv, Nat.card_eq_fintype_card]; decide
  have hH_prop_dvd3 : ∀ (L : Subgroup H), L ≠ ⊤ → ∀ b ∈ L, 3 ∣ (Multiplicative.toAdd b).val := by
    intro L hLne b hb
    by_contra hndvd
    have hcop3 : Nat.Coprime (Multiplicative.toAdd b).val (3 ^ k) :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hndvd).symm.pow_right k
    have hunit : IsUnit (Multiplicative.toAdd b) := by
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd b), ZMod.isUnit_iff_coprime]
      exact hcop3
    apply hLne
    refine top_unique fun y _ => ?_
    obtain ⟨u, hu⟩ := hunit
    have hy : y = b ^ ((((u⁻¹ : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)) * Multiplicative.toAdd y).val) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val,
        mul_comm _ (Multiplicative.toAdd b), ← mul_assoc, ← hu, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, one_mul]
    rw [hy]
    exact L.pow_mem hb _
  have hq8_no_normal_order4 : ∀ (q x : QuaternionGroup 2),
      x ^ 2 = QuaternionGroup.a 2 →
      q * q8CycleFun x * q⁻¹ ≠ x ∧ q * q8CycleFun x * q⁻¹ ≠ x⁻¹ := by
    decide
  have hq8_order4_cyclic : ∀ (S : Subgroup (QuaternionGroup 2)), Nat.card S = 4 →
      ∃ x ∈ S, x ^ 2 = QuaternionGroup.a 2 ∧ ∀ y ∈ S, y = 1 ∨ y = x ∨ y = x ^ 2 ∨ y = x⁻¹ := by
    intro S hS4
    -- `Q₈` has only 2 elements with `x^2 = 1` (`a 0` and `a 2`), so any order-4 subgroup has an
    -- element with `x^2 = a 2`, which generates all 4 elements.
    have hex : ∃ x ∈ S, x ^ 2 = QuaternionGroup.a 2 := by
      by_contra hall
      push Not at hall
      have hsub : ∀ x ∈ S, x = 1 ∨ x = QuaternionGroup.a 2 := fun x hx => by
        have hcases : ∀ z : QuaternionGroup 2, z = 1 ∨ z = QuaternionGroup.a 2 ∨
            z ^ 2 = QuaternionGroup.a 2 := by decide
        rcases hcases x with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd h3 (hall x hx)
      let f : S → Fin 2 := fun x => if x.1 = 1 then 0 else 1
      have hfinj : Function.Injective f := by
        intro x y hxy
        have hne01 : (0 : Fin 2) ≠ 1 := by decide
        have ha2ne1 : (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ 1 := by decide
        change (if x.1 = 1 then (0 : Fin 2) else 1) = (if y.1 = 1 then 0 else 1) at hxy
        apply Subtype.ext
        rcases hsub x.1 x.2 with hx1 | hxa <;> rcases hsub y.1 y.2 with hy1 | hya
        · rw [hx1, hy1]
        · exfalso; simp only [hx1, hya, ha2ne1, ↓reduceIte] at hxy; exact hne01 hxy
        · exfalso; simp only [hxa, hy1, ha2ne1, ↓reduceIte] at hxy; exact hne01.symm hxy
        · rw [hxa, hya]
      have hle := Nat.card_le_card_of_injective f hfinj
      rw [hS4, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
      omega
    obtain ⟨x, hxS, hxsq⟩ := hex
    refine ⟨x, hxS, hxsq, ?_⟩
    have h4elem : ∀ y ∈ S, y = 1 ∨ y = x ∨ y = x ^ 2 ∨ y = x⁻¹ := by
      intro y hyS
      by_contra hnot
      push Not at hnot
      have hord4 : ∀ z : QuaternionGroup 2, z ^ 2 = QuaternionGroup.a 2 →
          (1 : QuaternionGroup 2) ≠ z ∧ (1 : QuaternionGroup 2) ≠ z ^ 2 ∧
          (1 : QuaternionGroup 2) ≠ z⁻¹ ∧ z ≠ z ^ 2 ∧ z ≠ z⁻¹ ∧ z ^ 2 ≠ z⁻¹ := by decide
      obtain ⟨h1x, h1x2, h1xi, hxx2, hxxi, hx2xi⟩ := hord4 x hxsq
      let g : Fin 5 → S := ![1, ⟨x, hxS⟩, ⟨x ^ 2, S.pow_mem hxS 2⟩, ⟨x⁻¹, S.inv_mem hxS⟩, ⟨y, hyS⟩]
      have hginj : Function.Injective g := by
        intro i j hij
        have hval := congrArg Subtype.val hij
        fin_cases i <;> fin_cases j <;> simp [g] at hval ⊢
        all_goals first
          | exact absurd hval h1x | exact absurd hval h1x2
          | exact absurd hval hxx2 | exact absurd hval hxxi | exact absurd hval hx2xi
          | exact absurd hval.symm h1x | exact absurd hval.symm h1x2
          | exact absurd hval.symm hxx2 | exact absurd hval.symm hxxi | exact absurd hval.symm hx2xi
          | exact absurd hval.symm hnot.1 | exact absurd hval.symm hnot.2.1
          | exact absurd hval.symm hnot.2.2.1 | exact absurd hval.symm hnot.2.2.2
          | exact absurd hval hnot.1 | exact absurd hval hnot.2.1
          | exact absurd hval hnot.2.2.1 | exact absurd hval hnot.2.2.2
      have hle := Nat.card_le_card_of_injective g hginj
      rw [hS4, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
      omega
    exact h4elem
  have hnc_iff : ∀ M : Subgroup G, ¬ IsCyclic M ↔ Q ≤ M := by
    intro M
    constructor
    · intro hMnc
      by_contra hnot
      apply hMnc
      let N : Subgroup M := Q.subgroupOf M
      have hNlt : Nat.card N < 8 := by
        have hle : Nat.card N ≤ Nat.card Q := by
          rw [Nat.card_congr (Subgroup.equivMapOfInjective N M.subtype M.subtype_injective).toEquiv]
          exact Subgroup.card_le_of_le (by rintro _ ⟨x, hx, rfl⟩; exact hx)
        have hne : Nat.card N ≠ 8 := fun h8 => by
          apply hnot
          have heq : N.map M.subtype = Q :=
            Subgroup.eq_of_le_of_card_ge (by rintro _ ⟨x, hx, rfl⟩; exact hx) (by
              rw [← Nat.card_congr (Subgroup.equivMapOfInjective N M.subtype M.subtype_injective).toEquiv,
                h8, hQ_card])
          rw [← heq]
          rintro _ ⟨x, _, rfl⟩; exact x.2
        omega
      have hNdvd : Nat.card N ∣ 8 := by
        rw [← hQ_card,
          Nat.card_congr (Subgroup.equivMapOfInjective N M.subtype M.subtype_injective).toEquiv]
        exact Subgroup.card_dvd_of_le (by rintro _ ⟨x, hx, rfl⟩; exact hx)
      let πM : M →* H := sndHom.comp M.subtype
      have hker : πM.ker = N := rfl
      have eQ' : (M ⧸ N) ≃* πM.range :=
        (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange πM)
      have hQcyc : IsCyclic (M ⧸ N) := (isCyclic_iff_of_mulEquiv eQ').mpr inferInstance
      have hQodd : Odd (Nat.card (M ⧸ N)) := by
        have hdvd : Nat.card (M ⧸ N) ∣ 3 ^ k := by
          rw [Nat.card_congr eQ'.toEquiv]
          have h1 := Subgroup.card_subgroup_dvd_card πM.range
          simpa [H, Nat.card_eq_fintype_card, ZMod.card] using h1
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        intro h2
        exact Nat.not_even_iff_odd.mpr h3k_odd (even_iff_two_dvd.mpr (h2.trans hdvd))
      have hNpos : 0 < Nat.card N := Nat.card_pos
      have hN124 : Nat.card N = 1 ∨ Nat.card N = 2 ∨ Nat.card N = 4 := by
        have : Nat.card N ≤ 7 := by omega
        interval_cases h : Nat.card N
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd hNdvd (by decide)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hNdvd (by decide)
        · exact absurd hNdvd (by decide)
        · exact absurd hNdvd (by decide)
      rcases hN124 with h1 | h2 | h4
      · have hNbot : N = ⊥ := Subgroup.eq_bot_of_card_eq N h1
        exact isCyclic_of_injective πM ((MonoidHom.ker_eq_bot_iff πM).mp (hker.trans hNbot))
      · exact isCyclic_of_normal_card_two_quot_odd_cyclic N h2 hQcyc hQodd
      · -- `|M ∩ Q| = 4`: `πM.range ≠ ⊤` since no order-4 subgroup of `Q₈` is stabilized by `q * q8Cycle · * q⁻¹`.
        let S : Subgroup (QuaternionGroup 2) :=
          { carrier := {x | (⟨x, 1⟩ : G) ∈ M}
            one_mem' := M.one_mem
            mul_mem' := fun {x y} hx hy => by
              change (⟨x * y, 1⟩ : G) ∈ M
              have hxy : (⟨x * y, 1⟩ : G) = ⟨x, 1⟩ * ⟨y, 1⟩ :=
                QEightSemidirectOdd.ext
                  (by change x * y = x * q8Twist (3 ^ k) 1 y; rw [q8Twist_one]; rfl)
                  (by change (1 : H) = 1 * 1; simp)
              rw [hxy]; exact M.mul_mem hx hy
            inv_mem' := fun {x} hx => by
              change (⟨x⁻¹, 1⟩ : G) ∈ M
              have hxi : (⟨x⁻¹, 1⟩ : G) = (⟨x, 1⟩ : G)⁻¹ :=
                QEightSemidirectOdd.ext
                  (by change x⁻¹ = q8Twist (3 ^ k) 1⁻¹ x⁻¹; simp [q8Twist_one])
                  (by change (1 : H) = 1⁻¹; simp)
              rw [hxi]; exact M.inv_mem hx }
        have hS4 : Nat.card S = 4 := by
          let eSN : S ≃* N :=
            { toFun := fun x => ⟨⟨⟨x.1, 1⟩, x.2⟩, rfl⟩
              invFun := fun y => ⟨y.1.1.fst, by
                change (⟨y.1.1.fst, 1⟩ : G) ∈ M
                have heq : (⟨y.1.1.fst, 1⟩ : G) = y.1.1 := QEightSemidirectOdd.ext rfl y.2.symm
                rw [heq]; exact y.1.2⟩
              left_inv := fun _ => rfl
              right_inv := fun y => Subtype.ext (Subtype.ext (QEightSemidirectOdd.ext rfl y.2.symm))
              map_mul' := fun x y => Subtype.ext (Subtype.ext (QEightSemidirectOdd.ext
                (by change x.1 * y.1 = x.1 * q8Twist (3 ^ k) 1 y.1; rw [q8Twist_one]; rfl)
                (by change (1 : H) = 1 * 1; simp))) }
          rw [Nat.card_congr eSN.toEquiv, h4]
        obtain ⟨x, hxS, hxsq, hxgen⟩ := hq8_order4_cyclic S hS4
        have hπ_ne_top : πM.range ≠ ⊤ := by
          intro htop
          have hmem : (Multiplicative.ofAdd 1 : H) ∈ πM.range := htop.symm ▸ Subgroup.mem_top _
          obtain ⟨m, hm⟩ := hmem
          have hmsnd : m.1.snd = Multiplicative.ofAdd 1 := hm
          have hxM : (⟨x, 1⟩ : G) ∈ M := hxS
          have hconjM : m.1 * ⟨x, 1⟩ * m.1⁻¹ ∈ M :=
            M.mul_mem (M.mul_mem m.2 hxM) (M.inv_mem m.2)
          have hconj_val : m.1 * ⟨x, 1⟩ * m.1⁻¹ = ⟨m.1.fst * q8CycleFun x * m.1.fst⁻¹, 1⟩ := by
            have : Fact (1 < 3 ^ k) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
            have htw1 : q8Twist (3 ^ k) m.1.snd = q8Cycle := by
              rw [hmsnd]
              simp [q8Twist, h3_dvd, h3k_pos, ZMod.val_one]
            apply QEightSemidirectOdd.ext
            · change (m.1.fst * q8Twist (3 ^ k) m.1.snd x) *
                  q8Twist (3 ^ k) (m.1.snd * 1) (q8Twist (3 ^ k) m.1.snd⁻¹ m.1.fst⁻¹) = _
              rw [mul_one, ← MulAut.mul_apply, ← q8Twist_mul, mul_inv_cancel, q8Twist_one, htw1]
              rfl
            · change m.1.snd * 1 * m.1.snd⁻¹ = 1; group
          have hconjS : m.1.fst * q8CycleFun x * m.1.fst⁻¹ ∈ S := by
            change (⟨m.1.fst * q8CycleFun x * m.1.fst⁻¹, 1⟩ : G) ∈ M
            rw [← hconj_val]; exact hconjM
          have hne_pair := hq8_no_normal_order4 m.1.fst x hxsq
          have hord_conj : (m.1.fst * q8CycleFun x * m.1.fst⁻¹) ^ 2 = QuaternionGroup.a 2 := by
            rw [conj_pow]
            have h1 : (q8CycleFun x) ^ 2 = QuaternionGroup.a 2 := by
              change (q8Cycle x) ^ 2 = QuaternionGroup.a 2
              rw [← map_pow, hxsq, q8Cycle_fix_a2]
            rw [h1]
            calc m.1.fst * QuaternionGroup.a 2 * m.1.fst⁻¹
                = (QuaternionGroup.a 2 * m.1.fst) * m.1.fst⁻¹ := by rw [← q8_a2_comm]
              _ = QuaternionGroup.a 2 := by group
          rcases hxgen _ hconjS with h1 | h2 | h3 | h4'
          · rw [h1] at hord_conj; exact absurd hord_conj (by decide)
          · exact hne_pair.1 h2
          · rw [h3, hxsq, q8_a2_sq] at hord_conj; exact absurd hord_conj (by decide)
          · exact hne_pair.2 h4'
        -- Since `πM.range ≠ ⊤`, every element of `M` has `3 ∣ (toAdd m.snd).val`, so `q8Twist = 1` on `M`!
        have hM_tw1 : ∀ m : M, q8Twist (3 ^ k) m.1.snd = 1 := fun m => by
          have hdvd := hH_prop_dvd3 πM.range hπ_ne_top (πM m) ⟨m, rfl⟩
          change 3 ∣ (Multiplicative.toAdd m.1.snd).val at hdvd
          simp only [q8Twist, h3_dvd, h3k_pos, and_self, ↓reduceIte]
          rcases hdvd with ⟨t, ht⟩
          rw [ht, pow_mul, q8Cycle_pow_three, one_pow]
        let ιProd : M →* QuaternionGroup 2 × πM.range :=
          { toFun := fun m => (m.1.fst, ⟨πM m, ⟨m, rfl⟩⟩)
            map_one' := rfl
            map_mul' := fun m₁ m₂ => Prod.ext
              (by change m₁.1.fst * q8Twist (3 ^ k) m₁.1.snd m₂.1.fst = m₁.1.fst * m₂.1.fst
                  rw [hM_tw1 m₁]; rfl) rfl }
        have hι_inj : Function.Injective ιProd := fun m₁ m₂ h =>
          Subtype.ext (QEightSemidirectOdd.ext (congrArg Prod.fst h)
            (congrArg (fun p : QuaternionGroup 2 × πM.range => p.2.1) h))
        -- `ιProd.range ≤ QuaternionGroup 2 × πM.range` splits as a product of coprime-order subgroups!
        have hcop_QP : Nat.Coprime (Fintype.card (QuaternionGroup 2)) (Fintype.card πM.range) := by
          have h8 : Fintype.card (QuaternionGroup 2) = 8 := by decide
          rw [h8]
          have hdvd : Fintype.card πM.range ∣ 3 ^ k := by
            rw [← Nat.card_eq_fintype_card]
            have h := Subgroup.card_subgroup_dvd_card πM.range
            simpa [H, Nat.card_eq_fintype_card, ZMod.card] using h
          have hoddR : Odd (Fintype.card πM.range) := by
            rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
            intro h2
            exact Nat.not_even_iff_odd.mpr h3k_odd (even_iff_two_dvd.mpr (h2.trans hdvd))
          have h2R : Nat.Coprime 2 (Fintype.card πM.range) :=
            (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 =>
              Nat.not_even_iff_odd.mpr hoddR (even_iff_two_dvd.mpr h2)
          simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2R.pow_left 3
        let R := ιProd.range
        have hR_split : R = (R.map (MonoidHom.fst _ _)).prod (R.map (MonoidHom.snd _ _)) :=
          ((subgroupProdEquivOfCoprime hcop_QP).right_inv R).symm
        let A := R.map (MonoidHom.fst _ _)
        let B := R.map (MonoidHom.snd _ _)
        have hB_eq_top : B = ⊤ := top_unique fun ⟨_, m, hm⟩ _ =>
          ⟨ιProd m, ⟨m, rfl⟩, Subtype.ext hm⟩
        have hcard_R : Nat.card R = 4 * Nat.card πM.range := by
          have h1 := Subgroup.card_mul_index N
          rw [h4, Subgroup.index_eq_card, Nat.card_congr eQ'.toEquiv] at h1
          rw [← Nat.card_congr (MonoidHom.ofInjective hι_inj).toEquiv, h1]
        have hcard_A : Nat.card A = 4 := by
          have hprod : Nat.card R = Nat.card A * Nat.card B := by
            rw [hR_split]
            change Nat.card (A.prod B) = Nat.card A * Nat.card B
            rw [Nat.card_congr (Subgroup.prodEquiv A B).toEquiv, Nat.card_prod]
          rw [hcard_R, hB_eq_top, Subgroup.card_top] at hprod
          exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hprod.symm
        obtain ⟨a, haA, hasq, hagen⟩ := hq8_order4_cyclic A hcard_A
        have hA_cyc : IsCyclic A := ⟨⟨⟨a, haA⟩, fun y => by
          rcases hagen y.1 y.2 with h1 | h2 | h3 | h4'
          · exact ⟨0, Subtype.ext (by simp [h1])⟩
          · exact ⟨1, Subtype.ext (by simp [h2])⟩
          · exact ⟨2, Subtype.ext (by simp [h3])⟩
          · exact ⟨-1, Subtype.ext (by simp [h4'])⟩⟩⟩
        have hcop_AB : Nat.Coprime (Fintype.card A) (Fintype.card B) := by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_A, hB_eq_top,
            Subgroup.card_top, Nat.card_eq_fintype_card]
          exact hcop_QP.coprime_dvd_left (by decide : 4 ∣ Fintype.card (QuaternionGroup 2))
        have hR_cyc : IsCyclic R := by
          rw [hR_split]
          exact (isCyclic_iff_of_mulEquiv (Subgroup.prodEquiv A B)).mpr
            (isCyclic_of_coprime_prod hA_cyc inferInstance hcop_AB)
        exact (isCyclic_iff_of_mulEquiv (MonoidHom.ofInjective hι_inj)).mpr hR_cyc
    · intro hQM hMcyc
      exact hQ_nc (isCyclic_of_injective (Subgroup.inclusion hQM) (Subgroup.inclusion_injective hQM))
  have hsum_nc : noncyclicGaussSum G =
      ∑ L : Subgroup H, Nat.card (MulAut (L.comap sndHom)) := by
    unfold noncyclicGaussSum
    symm
    refine Finset.sum_bij (fun (L : Subgroup H) _ => L.comap sndHom) ?_ ?_ ?_ ?_
    · intro L _
      rw [Finset.mem_filter, hnc_iff]
      refine ⟨Finset.mem_univ _, fun g hg => ?_⟩
      change sndHom g ∈ L
      rw [show sndHom g = 1 from hg]
      exact L.one_mem
    · intro L₁ _ L₂ _ hEq
      ext b
      have h := SetLike.ext_iff.mp hEq ⟨1, b⟩
      simpa [Subgroup.mem_comap, sndHom] using h
    · intro M hM
      rw [Finset.mem_filter, hnc_iff] at hM
      refine ⟨M.map sndHom, Finset.mem_univ _, ?_⟩
      ext g
      simp only [Subgroup.mem_comap, Subgroup.mem_map]
      constructor
      · rintro ⟨m, hm, hmg⟩
        have hgm : g * m⁻¹ ∈ Q := by
          change sndHom (g * m⁻¹) = 1
          rw [map_mul, map_inv, hmg, mul_inv_cancel]
        have h1 := M.mul_mem (hM.2 hgm) hm
        simpa [mul_assoc] using h1
      · intro hg; exact ⟨g, hg, rfl⟩
    · intro _ _; rfl
  have hne_top : ∀ L : Subgroup H, L ≠ ⊤ →
      Nat.card (MulAut (L.comap sndHom)) = 24 * Nat.card (MulAut L) := by
    intro L hLne
    have htw_triv : ∀ b ∈ L, q8Twist (3 ^ k) b = 1 := fun b hb => by
      simp only [q8Twist, h3_dvd, h3k_pos, and_self, ↓reduceIte]
      rcases hH_prop_dvd3 L hLne b hb with ⟨t, ht⟩
      rw [ht, pow_mul, q8Cycle_pow_three, one_pow]
    let eProd : QuaternionGroup 2 × L ≃* (L.comap sndHom : Subgroup G) :=
      { toFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
        invFun := fun g => (g.1.fst, ⟨g.1.snd, g.2⟩)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun p₁ p₂ => Subtype.ext (QEightSemidirectOdd.ext
          (by change p₁.1 * p₂.1 = p₁.1 * q8Twist (3 ^ k) p₁.2.1 p₂.1
              rw [htw_triv p₁.2.1 p₁.2.2]; rfl) rfl) }
    have hcop_QL : Nat.Coprime (Nat.card (QuaternionGroup 2)) (Nat.card L) := by
      have h8 : Nat.card (QuaternionGroup 2) = 8 := by rw [Nat.card_eq_fintype_card]; decide
      rw [h8]
      have hdvd : Nat.card L ∣ 3 ^ k := by
        have h := Subgroup.card_subgroup_dvd_card L
        simpa [H, Nat.card_eq_fintype_card, ZMod.card] using h
      have hLodd : Odd (Nat.card L) := by
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        intro h2
        exact Nat.not_even_iff_odd.mpr h3k_odd (even_iff_two_dvd.mpr (h2.trans hdvd))
      have h2L : Nat.Coprime 2 (Nat.card L) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 =>
          Nat.not_even_iff_odd.mpr hLodd (even_iff_two_dvd.mpr h2)
      simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2L.pow_left 3
    rw [← card_mulAut_congr eProd, card_mulAut_prod_of_coprime hcop_QL, card_mulAut_quaternion_eight]
  have htop_val : Nat.card (MulAut ((⊤ : Subgroup H).comap sndHom)) = 12 * Nat.totient (3 ^ k) := by
    have htop_eq : (⊤ : Subgroup H).comap sndHom = ⊤ := Subgroup.comap_top sndHom
    rw [htop_eq, card_mulAut_congr Subgroup.topEquiv]
    exact card_mulAut_qeightSemidirectOdd h3k_odd h3_dvd
  have hH_top_aut : Nat.card (MulAut (⊤ : Subgroup H)) = Nat.totient (3 ^ k) := by
    rw [card_mulAut_congr Subgroup.topEquiv, IsCyclic.card_mulAut H, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card]
  have hH_gauss : ∑ L : Subgroup H, Nat.card (MulAut L) = 3 ^ k := by
    have h := cyclic_gaussSum_eq_card H
    have hcyc : ∀ L : Subgroup H, IsCyclic L := fun _ => inferInstance
    have hfilt : Finset.univ.filter (fun L : Subgroup H => IsCyclic L) = Finset.univ := by
      ext L; simp [hcyc L]
    rw [hfilt] at h
    simpa [H, Fintype.card_multiplicative, ZMod.card] using h
  have hnc_val : noncyclicGaussSum G = 16 * 3 ^ k := by
    rw [hsum_nc]
    have hsplit : ∑ L : Subgroup H, Nat.card (MulAut (L.comap sndHom)) =
        Nat.card (MulAut ((⊤ : Subgroup H).comap sndHom)) +
        ∑ L ∈ (Finset.univ : Finset (Subgroup H)).erase ⊤,
          Nat.card (MulAut (L.comap sndHom)) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (⊤ : Subgroup H))).symm
    have herase_eq : ∑ L ∈ (Finset.univ : Finset (Subgroup H)).erase ⊤,
          Nat.card (MulAut (L.comap sndHom)) =
        24 * ∑ L ∈ (Finset.univ : Finset (Subgroup H)).erase ⊤, Nat.card (MulAut L) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun L hL => hne_top L (Finset.ne_of_mem_erase hL)
    have hH_split : Nat.card (MulAut (⊤ : Subgroup H)) +
        ∑ L ∈ (Finset.univ : Finset (Subgroup H)).erase ⊤, Nat.card (MulAut L) = 3 ^ k := by
      rw [Finset.add_sum_erase (s := Finset.univ) (f := fun L : Subgroup H => Nat.card (MulAut L))
        (Finset.mem_univ (⊤ : Subgroup H)), hH_gauss]
    have htot : Nat.totient (3 ^ k) = 2 * 3 ^ (k - 1) := by
      rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) hk]
      ring
    have h3k_eq : 3 ^ k = 3 * 3 ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [hsplit, htop_val, herase_eq]
    rw [hH_top_aut] at hH_split
    omega
  rw [gaussFun_eq_one_add, hnc_val, card_qeightSemidirectOdd]
  have h3k_ne : (3 : ℚ) ^ k ≠ 0 := by positivity
  push_cast
  field_simp [h3k_ne]
  ring

/-! #### Local normalizer-tower bounds for `V₄ ⋊ H` and `Q₈ ⋊ H` (`|H|` odd, nontrivial action) -/

private theorem mem_sup_iff_mul_of_norm {G : Type*} [Group G] {Q L : Subgroup G}
    (hnorm : ∀ l ∈ L, ∀ q ∈ Q, l * q * l⁻¹ ∈ Q) {x : G} :
    x ∈ Q ⊔ L ↔ ∃ q ∈ Q, ∃ l ∈ L, x = q * l := by
  let S : Subgroup G :=
    { carrier := {x : G | ∃ q ∈ Q, ∃ l ∈ L, x = q * l}
      one_mem' := ⟨1, Q.one_mem, 1, L.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨q₁, hq₁, l₁, hl₁, rfl⟩ ⟨q₂, hq₂, l₂, hl₂, rfl⟩
        refine ⟨q₁ * (l₁ * q₂ * l₁⁻¹), Q.mul_mem hq₁ (hnorm l₁ hl₁ q₂ hq₂),
          l₁ * l₂, L.mul_mem hl₁ hl₂, by group⟩
      inv_mem' := by
        rintro _ ⟨q, hq, l, hl, rfl⟩
        refine ⟨l⁻¹ * q⁻¹ * l, by simpa using hnorm l⁻¹ (L.inv_mem hl) q⁻¹ (Q.inv_mem hq),
          l⁻¹, L.inv_mem hl, by group⟩ }
  have hEq : Q ⊔ L = S := le_antisymm
    (sup_le (fun q hq => ⟨q, hq, 1, L.one_mem, by simp⟩)
      (fun l hl => ⟨1, Q.one_mem, l, hl, by simp⟩))
    (by rintro _ ⟨q, hq, l, hl, rfl⟩; exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hq) (Subgroup.mem_sup_right hl))
  rw [hEq]; rfl

private theorem sup_inf_right_eq_of_norm_disj {G : Type*} [Group G] {Q H L : Subgroup G}
    (hnorm : ∀ h ∈ H, ∀ q ∈ Q, h * q * h⁻¹ ∈ Q) (hinf : Q ⊓ H = ⊥) (hLH : L ≤ H) :
    (Q ⊔ L) ⊓ H = L := by
  refine le_antisymm ?_ (le_inf le_sup_right hLH)
  rintro x ⟨hxQL, hxH⟩
  obtain ⟨q, hq, l, hl, rfl⟩ :=
    (mem_sup_iff_mul_of_norm (fun l hl => hnorm l (hLH hl))).mp hxQL
  have hqH : q ∈ H := by
    have h1 := H.mul_mem hxH (H.inv_mem (hLH hl))
    simpa [mul_assoc] using h1
  have hq1 : q = 1 := by
    have hmem : q ∈ Q ⊓ H := ⟨hq, hqH⟩
    rwa [hinf, Subgroup.mem_bot] at hmem
  rw [hq1, one_mul]
  exact hl

open Classical in
private theorem sum_cyclic_le_eq_card_local {H : Type*} [Group H] [Fintype H] (H₀ : Subgroup H) :
    ∑ L ∈ Finset.univ.filter (fun L : Subgroup H => IsCyclic L ∧ L ≤ H₀),
        Nat.card (MulAut L) = Nat.card H₀ := by
  let : Fintype H₀ := Fintype.ofFinite H₀
  rw [Nat.card_eq_fintype_card, ← cyclic_gaussSum_eq_card H₀]
  refine Finset.sum_bij (fun (L : Subgroup H) _ => L.subgroupOf H₀) ?_ ?_ ?_ ?_
  · intro L hL
    rw [Finset.mem_filter] at hL ⊢
    exact ⟨Finset.mem_univ _, (isCyclic_iff_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hL.2.2)).mpr hL.2.1⟩
  · intro L₁ hL₁ L₂ hL₂ hEq
    rw [Finset.mem_filter] at hL₁ hL₂
    have h1 := congrArg (Subgroup.map H₀.subtype) hEq
    rwa [Subgroup.map_subgroupOf_eq_of_le hL₁.2.2, Subgroup.map_subgroupOf_eq_of_le hL₂.2.2] at h1
  · intro K hK
    rw [Finset.mem_filter] at hK
    refine ⟨K.map H₀.subtype, ?_, by
      ext ⟨c, hc⟩
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
      exact ⟨fun ⟨⟨_, _⟩, h, hEq⟩ => by cases hEq; exact h, fun h => ⟨⟨c, hc⟩, h, rfl⟩⟩⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _,
      (isCyclic_iff_of_mulEquiv (Subgroup.equivMapOfInjective K H₀.subtype H₀.subtype_injective)).mp hK.2,
      by rintro _ ⟨c, _, rfl⟩; exact c.2⟩
  · intro L hL
    rw [Finset.mem_filter] at hL
    exact (card_mulAut_congr (Subgroup.subgroupOfEquivOfLe hL.2.2)).symm

open Classical in
private theorem local_tower_sum_ge_vfour {G : Type*} [Group G] [Fintype G]
    (Q H : Subgroup G) [Fintype Q] [Fintype H]
    (eQ : Q ≃* KleinFour)
    (hnorm : ∀ h ∈ H, ∀ q ∈ Q, h * q * h⁻¹ ∈ Q)
    (hinf : Q ⊓ H = ⊥) (hHodd : Odd (Fintype.card H))
    (hact : ¬ H ≤ Subgroup.centralizer (Q : Set G)) :
    10 * Fintype.card H ≤
      ∑ K ∈ Finset.univ.filter (fun K : Subgroup G =>
          ∃ L : Subgroup H, IsCyclic L ∧ K = Q ⊔ L.map H.subtype),
        Nat.card (MulAut K) := by
  let act : H →* MulAut Q :=
    { toFun := fun h =>
        { toFun := fun q => ⟨h.1 * q.1 * h.1⁻¹, hnorm h.1 h.2 q.1 q.2⟩
          invFun := fun q => ⟨h.1⁻¹ * q.1 * h.1, by simpa using hnorm h.1⁻¹ (H.inv_mem h.2) q.1 q.2⟩
          left_inv := fun q => Subtype.ext (by group)
          right_inv := fun q => Subtype.ext (by group)
          map_mul' := fun q₁ q₂ => Subtype.ext (by
            change h.1 * (q₁.1 * q₂.1) * h.1⁻¹ = (h.1 * q₁.1 * h.1⁻¹) * (h.1 * q₂.1 * h.1⁻¹); group) }
      map_one' := by ext q; change (1 : G) * q.1 * (1 : G)⁻¹ = q.1; simp
      map_mul' := fun h₁ h₂ => by
        ext q
        change (h₁.1 * h₂.1) * q.1 * (h₁.1 * h₂.1)⁻¹ = h₁.1 * (h₂.1 * q.1 * h₂.1⁻¹) * h₁.1⁻¹
        group }
  let H₀ : Subgroup H := act.ker
  have hH₀_iff : ∀ h : H, h ∈ H₀ ↔ (h : G) ∈ Subgroup.centralizer (Q : Set G) := by
    intro h
    simp only [H₀, MonoidHom.mem_ker, Subgroup.mem_centralizer_iff, SetLike.mem_coe]
    constructor
    · intro hh q hq
      have h1 := congrArg (fun f : MulAut Q => (f ⟨q, hq⟩ : G)) hh
      change (h : G) * q * (h : G)⁻¹ = q at h1
      calc q * (h : G) = ((h : G) * q * (h : G)⁻¹) * (h : G) := by rw [h1]
        _ = (h : G) * q := by group
    · intro hh
      ext ⟨q, hq⟩
      change (h : G) * q * (h : G)⁻¹ = q
      calc (h : G) * q * (h : G)⁻¹ = (q * (h : G)) * (h : G)⁻¹ := by rw [hh q hq]
        _ = q := by group
  have hrange_card : Nat.card act.range = 3 := by
    have hd1 : Nat.card act.range ∣ Fintype.card H := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange act).toEquiv,
        ← Subgroup.index_eq_card, ← Nat.card_eq_fintype_card]
      exact Subgroup.index_dvd_card act.ker
    have hd2 : Nat.card act.range ∣ 6 := by
      have h := Subgroup.card_subgroup_dvd_card act.range
      rwa [card_mulAut_congr eQ, card_mulAut_kleinFour] at h
    have hodd_r : Odd (Nat.card act.range) := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h2
      exact Nat.not_even_iff_odd.mpr hHodd (even_iff_two_dvd.mpr (h2.trans hd1))
    have hne1 : Nat.card act.range ≠ 1 := by
      intro h1
      apply hact
      intro h hh
      have htriv : act ⟨h, hh⟩ = 1 := by
        have : Subsingleton act.range := (Nat.card_eq_one_iff_unique.mp h1).1
        exact congrArg Subtype.val (Subsingleton.elim (⟨act ⟨h, hh⟩, ⟨⟨h, hh⟩, rfl⟩⟩ : act.range) 1)
      exact (hH₀_iff ⟨h, hh⟩).mp htriv
    have hle6 : Nat.card act.range ≤ 6 := Nat.le_of_dvd (by decide) hd2
    have hpos : 0 < Nat.card act.range := Nat.card_pos
    interval_cases h : Nat.card act.range
    · omega
    · exact absurd even_two (Nat.not_even_iff_odd.mpr hodd_r)
    · rfl
    · exact absurd hd2 (by decide)
    · exact absurd hd2 (by decide)
    · exact absurd (by decide : Even 6) (Nat.not_even_iff_odd.mpr hodd_r)
  have hH_eq_3H₀ : Fintype.card H = 3 * Nat.card H₀ := by
    have hlag := Subgroup.card_mul_index H₀
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange act).toEquiv, hrange_card,
      Nat.card_eq_fintype_card (α := H), mul_comm] at hlag
    exact hlag.symm
  -- Injectivity of `L ↦ Q ⊔ L.map H.subtype` on cyclic subgroups of `H`.
  let mapL : Subgroup H → Subgroup G := fun L => Q ⊔ L.map H.subtype
  have hmapL_inj : Function.Injective mapL := fun L₁ L₂ h => by
    have h1 := congrArg (· ⊓ H) h
    simp only [mapL] at h1
    rw [sup_inf_right_eq_of_norm_disj hnorm hinf (by rintro _ ⟨x, _, rfl⟩; exact x.2),
      sup_inf_right_eq_of_norm_disj hnorm hinf (by rintro _ ⟨x, _, rfl⟩; exact x.2)] at h1
    exact Subgroup.map_injective H.subtype_injective h1
  have hsum_eq : ∑ L ∈ Finset.univ.filter (fun L : Subgroup H => IsCyclic L),
        Nat.card (MulAut (mapL L)) =
      ∑ K ∈ Finset.univ.filter (fun K : Subgroup G =>
          ∃ L : Subgroup H, IsCyclic L ∧ K = Q ⊔ L.map H.subtype),
        Nat.card (MulAut K) := by
    refine Finset.sum_bij (fun L _ => mapL L) ?_ ?_ ?_ ?_
    · intro L hL
      rw [Finset.mem_filter] at hL ⊢
      exact ⟨Finset.mem_univ _, L, hL.2, rfl⟩
    · intro L₁ _ L₂ _ h; exact hmapL_inj h
    · intro K hK
      rw [Finset.mem_filter] at hK
      obtain ⟨L, hLcyc, rfl⟩ := hK.2
      exact ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLcyc⟩, rfl⟩
    · intro _ _; rfl
  rw [← hsum_eq]
  -- Split cyclic `L ≤ H` into `L ≤ H₀` (value `6 * |Aut L|`) and `¬ L ≤ H₀` (value `12 * |Aut L|`).
  have hval_le : ∀ L : Subgroup H, L ≤ H₀ →
      Nat.card (MulAut (mapL L)) = 6 * Nat.card (MulAut L) := by
    intro L hL
    have hL_cent : L.map H.subtype ≤ Subgroup.centralizer (Q : Set G) := by
      rintro _ ⟨h, hh, rfl⟩; exact (hH₀_iff h).mp (hL hh)
    have hinf_QL : Q ⊓ L.map H.subtype = ⊥ := by
      refine le_antisymm ?_ bot_le
      exact (inf_le_inf_left Q (by rintro _ ⟨h, _, rfl⟩; exact h.2)).trans hinf.le
    have eL : L ≃* L.map H.subtype := Subgroup.equivMapOfInjective L H.subtype H.subtype_injective
    have eM : KleinFour × L ≃* mapL L :=
      (MulEquiv.prodCongr eQ.symm eL).trans (supEquivProdOfComm Q (L.map H.subtype) hinf_QL hL_cent)
    have hcop_KL : Nat.Coprime (Nat.card KleinFour) (Nat.card L) := by
      have h4 : Nat.card KleinFour = 4 := by rw [Nat.card_eq_fintype_card]; decide
      rw [h4]
      have hdvd : Nat.card L ∣ Fintype.card H := by
        rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card L
      have hLodd : Odd (Nat.card L) := by
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        intro h2; exact Nat.not_even_iff_odd.mpr hHodd (even_iff_two_dvd.mpr (h2.trans hdvd))
      have h2L : Nat.Coprime 2 (Nat.card L) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 =>
          Nat.not_even_iff_odd.mpr hLodd (even_iff_two_dvd.mpr h2)
      simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2L.pow_left 2
    rw [← card_mulAut_congr eM, card_mulAut_prod_of_coprime hcop_KL, card_mulAut_kleinFour]
  have hval_nle : ∀ L : Subgroup H, IsCyclic L → ¬ L ≤ H₀ →
      Nat.card (MulAut (mapL L)) = 12 * Nat.card (MulAut L) := by
    intro L hLcyc hLnle
    obtain ⟨hL, hhL_gen⟩ := hLcyc.exists_generator
    set m := Nat.card L
    have hm_pos : 0 < m := Nat.card_pos
    have : NeZero m := ⟨hm_pos.ne'⟩
    have hord_hL : orderOf hL = m := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hhL_gen]
    have hord_h : orderOf (hL.1 : G) = m := by
      rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hord_hL]
    have hm_odd : Odd m := by
      have hdvd : m ∣ Fintype.card H := by
        rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card L
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h2; exact Nat.not_even_iff_odd.mpr hHodd (even_iff_two_dvd.mpr (h2.trans hdvd))
    have hact_ne1 : act hL.1 ≠ 1 := by
      intro h1
      apply hLnle
      intro x hx
      obtain ⟨r, hr⟩ := hhL_gen ⟨x, hx⟩
      have hx_eq : x = hL.1 ^ r := congrArg Subtype.val hr.symm
      rw [hx_eq]
      exact H₀.zpow_mem h1 r
    have hact_ord3 : orderOf (act hL.1) = 3 := by
      have hdvd : orderOf (act hL.1) ∣ 3 := by
        rw [← hrange_card]
        have h := orderOf_dvd_card (x := (⟨act hL.1, ⟨hL.1, rfl⟩⟩ : act.range))
        rwa [← Subgroup.orderOf_coe, ← Nat.card_eq_fintype_card] at h
      rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ hdvd with h1 | h3
      · exact absurd (orderOf_eq_one_iff.mp h1) hact_ne1
      · exact h3
    have h3m : 3 ∣ m := by
      rw [← hact_ord3, ← hord_hL]
      have h1 : orderOf (act hL.1) ∣ orderOf hL.1 := orderOf_map_dvd act hL.1
      rwa [Subgroup.orderOf_coe] at h1
    let σ : MulAut KleinFour := (MulAut.congr eQ) (act hL.1)
    have hσ_ord : orderOf σ = 3 := by
      have h := orderOf_injective (MulAut.congr eQ).toMonoidHom (MulAut.congr eQ).injective (act hL.1)
      change orderOf ((MulAut.congr eQ).toMonoidHom (act hL.1)) = 3
      rw [h, hact_ord3]
    obtain ⟨γ, hγ⟩ := vfourAut_order3_conj σ hσ_ord
    let eQ' : Q ≃* KleinFour := eQ.trans γ
    have hconj_eq : ∀ x : KleinFour,
        (hL.1 : G) * (eQ'.symm x : G) * (hL.1 : G)⁻¹ = (eQ'.symm (vfourCycle x) : G) := by
      intro x
      have h1 := congrArg (fun f : MulAut KleinFour => f x) hγ
      change γ (eQ (act hL.1 (eQ.symm (γ.symm x)))) = vfourCycle x at h1
      have h2 := congrArg (fun z : KleinFour => (eQ'.symm z : G)) h1
      simpa [eQ', act] using h2
    have hconj_pow : ∀ (k : ℕ) (x : KleinFour),
        (hL.1 : G) ^ k * (eQ'.symm x : G) = (eQ'.symm ((vfourCycle ^ k) x) : G) * (hL.1 : G) ^ k := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        have hstep : (hL.1 : G) * (eQ'.symm x : G) = (eQ'.symm (vfourCycle x) : G) * (hL.1 : G) := by
          calc (hL.1 : G) * (eQ'.symm x : G) = ((hL.1 : G) * (eQ'.symm x : G) * (hL.1 : G)⁻¹) * (hL.1 : G) := by group
            _ = (eQ'.symm (vfourCycle x) : G) * (hL.1 : G) := by rw [hconj_eq]
        calc
          (hL.1 : G) ^ (k + 1) * (eQ'.symm x : G)
              = (hL.1 : G) ^ k * ((hL.1 : G) * (eQ'.symm x : G)) := by rw [pow_succ, mul_assoc]
          _ = ((hL.1 : G) ^ k * (eQ'.symm (vfourCycle x) : G)) * (hL.1 : G) := by rw [hstep, mul_assoc]
          _ = ((eQ'.symm ((vfourCycle ^ k) (vfourCycle x)) : G) * (hL.1 : G) ^ k) * (hL.1 : G) := by rw [ih]
          _ = (eQ'.symm ((vfourCycle ^ (k + 1)) x) : G) * (hL.1 : G) ^ (k + 1) := by
              rw [mul_assoc, ← pow_succ, pow_succ']; rfl
    have hhL_pow_m : (hL.1 : G) ^ m = 1 := by rw [← hord_h]; exact pow_orderOf_eq_one _
    let Φ : VFourSemidirectOdd m →* mapL L :=
      { toFun := fun g =>
          ⟨(eQ'.symm g.fst : G) * (hL.1 : G) ^ (Multiplicative.toAdd g.snd).val,
            Subgroup.mul_mem _ (Subgroup.mem_sup_left (eQ'.symm g.fst).2)
              (Subgroup.mem_sup_right (Subgroup.pow_mem _ (Subgroup.mem_map_of_mem H.subtype hL.2) _))⟩
        map_one' := by apply Subtype.ext; simp
        map_mul' := fun g₁ g₂ => by
          apply Subtype.ext
          have htw : vfourTwist m g₁.snd = vfourCycle ^ (Multiplicative.toAdd g₁.snd).val := by
            simp [vfourTwist, h3m, hm_pos]
          have hpow : (hL.1 : G) ^ (Multiplicative.toAdd (g₁.snd * g₂.snd)).val =
              (hL.1 : G) ^ (Multiplicative.toAdd g₁.snd).val *
                (hL.1 : G) ^ (Multiplicative.toAdd g₂.snd).val := by
            change (hL.1 : G) ^ (Multiplicative.toAdd g₁.snd + Multiplicative.toAdd g₂.snd).val = _
            rw [ZMod.val_add, pow_mod_of_pow_eq_one_aux hhL_pow_m, pow_add]
          change (eQ'.symm (g₁.fst * vfourTwist m g₁.snd g₂.fst) : G) *
              (hL.1 : G) ^ (Multiplicative.toAdd (g₁.snd * g₂.snd)).val =
            ((eQ'.symm g₁.fst : G) * (hL.1 : G) ^ (Multiplicative.toAdd g₁.snd).val) *
              ((eQ'.symm g₂.fst : G) * (hL.1 : G) ^ (Multiplicative.toAdd g₂.snd).val)
          rw [map_mul, Subgroup.coe_mul, htw, hpow]
          calc
            (eQ'.symm g₁.fst : G) * (eQ'.symm ((vfourCycle ^ (Multiplicative.toAdd g₁.snd).val) g₂.fst) : G) *
                ((hL.1 : G) ^ (Multiplicative.toAdd g₁.snd).val * (hL.1 : G) ^ (Multiplicative.toAdd g₂.snd).val)
                = (eQ'.symm g₁.fst : G) *
                  ((eQ'.symm ((vfourCycle ^ (Multiplicative.toAdd g₁.snd).val) g₂.fst) : G) *
                    (hL.1 : G) ^ (Multiplicative.toAdd g₁.snd).val) *
                  (hL.1 : G) ^ (Multiplicative.toAdd g₂.snd).val := by group
            _ = (eQ'.symm g₁.fst : G) *
                  ((hL.1 : G) ^ (Multiplicative.toAdd g₁.snd).val * (eQ'.symm g₂.fst : G)) *
                  (hL.1 : G) ^ (Multiplicative.toAdd g₂.snd).val := by rw [← hconj_pow]
            _ = _ := by group }
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_one']
      intro g
      constructor
      · intro h
        have hval : (eQ'.symm g.fst : G) * (hL.1 : G) ^ (Multiplicative.toAdd g.snd).val = 1 :=
          congrArg Subtype.val h
        have hmem_inf : (eQ'.symm g.fst : G) ∈ Q ⊓ H :=
          ⟨(eQ'.symm g.fst).2, (eq_inv_of_mul_eq_one_left hval) ▸
            H.inv_mem (H.pow_mem hL.1.2 _)⟩
        rw [hinf, Subgroup.mem_bot] at hmem_inf
        have hfst1 : g.fst = 1 :=
          eQ'.symm.injective ((Subtype.ext hmem_inf).trans (map_one eQ'.symm).symm)
        have hsnd_pow : (hL.1 : G) ^ (Multiplicative.toAdd g.snd).val = 1 := by
          rw [hmem_inf, one_mul] at hval; exact hval
        have hdvd : orderOf (hL.1 : G) ∣ (Multiplicative.toAdd g.snd).val :=
          orderOf_dvd_of_pow_eq_one hsnd_pow
        rw [hord_h] at hdvd
        have hv0 : (Multiplicative.toAdd g.snd).val = 0 := by
          rcases Nat.eq_zero_or_pos (Multiplicative.toAdd g.snd).val with h0 | hpos
          · exact h0
          · have := Nat.le_of_dvd hpos hdvd; have := (Multiplicative.toAdd g.snd).val_lt; omega
        have hsnd1 : g.snd = 1 := Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hv0)
        exact VFourSemidirectOdd.ext hfst1 hsnd1
      · intro h; rw [h, map_one]
    have hΦ_surj : Function.Surjective Φ := by
      rintro ⟨x, hx⟩
      obtain ⟨q, hq, l, hl, rfl⟩ := (mem_sup_iff_mul_of_norm (fun l hl => by
        rcases hl with ⟨h, _, rfl⟩; exact hnorm h.1 h.2)).mp hx
      rcases hl with ⟨h, hhL, rfl⟩
      obtain ⟨r, hr⟩ := hhL_gen ⟨h, hhL⟩
      have hh_eq : (h : G) = (hL.1 : G) ^ r := by
        have := congrArg (fun z : L => (z.1 : G)) hr.symm
        simpa using this
      have hpow_zmod : (hL.1 : G) ^ r = (hL.1 : G) ^ (r : ZMod m).val := by
        have hdvd : ((m : ℕ) : ℤ) ∣ r - (((r : ZMod m).val : ℕ) : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
        obtain ⟨t, ht⟩ := hdvd
        have hr_eq : r = (((r : ZMod m).val : ℕ) : ℤ) + ((m : ℕ) : ℤ) * t := by linarith
        conv_lhs => rw [hr_eq, zpow_add, zpow_natCast, zpow_mul, zpow_natCast, hhL_pow_m, one_zpow, mul_one]
      refine ⟨⟨eQ' ⟨q, hq⟩, Multiplicative.ofAdd (r : ZMod m)⟩, Subtype.ext ?_⟩
      change (eQ'.symm (eQ' ⟨q, hq⟩) : G) * (hL.1 : G) ^ (r : ZMod m).val = q * (h : G)
      rw [eQ'.symm_apply_apply, hh_eq, hpow_zmod]
    let eM : VFourSemidirectOdd m ≃* mapL L := MulEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
    rw [← card_mulAut_congr eM, card_mulAut_vfourSemidirectOdd hm_odd h3m, IsCyclic.card_mulAut L]
  -- Combine the two halves via `cyclic_gaussSum_eq_card H` and `sum_cyclic_le_eq_card_local H₀`.
  let S_cyc := Finset.univ.filter (fun L : Subgroup H => IsCyclic L)
  rw [← Finset.sum_filter_add_sum_filter_not S_cyc (fun L : Subgroup H => L ≤ H₀)]
  have hpart1 : ∑ L ∈ S_cyc.filter (fun L : Subgroup H => L ≤ H₀), Nat.card (MulAut (mapL L)) =
      6 * Nat.card H₀ := by
    have hcongr : ∑ L ∈ S_cyc.filter (fun L : Subgroup H => L ≤ H₀), Nat.card (MulAut (mapL L)) =
        ∑ L ∈ Finset.univ.filter (fun L : Subgroup H => IsCyclic L ∧ L ≤ H₀),
          6 * Nat.card (MulAut L) := by
      refine Finset.sum_congr (by ext L; simp [S_cyc]) fun L hL => ?_
      rw [Finset.mem_filter] at hL
      exact hval_le L hL.2.2
    rw [hcongr, ← Finset.mul_sum, sum_cyclic_le_eq_card_local H₀]
  have hpart2 : ∑ L ∈ S_cyc.filter (fun L : Subgroup H => ¬ L ≤ H₀), Nat.card (MulAut (mapL L)) =
      12 * (Fintype.card H - Nat.card H₀) := by
    have hcongr : ∑ L ∈ S_cyc.filter (fun L : Subgroup H => ¬ L ≤ H₀), Nat.card (MulAut (mapL L)) =
        ∑ L ∈ S_cyc.filter (fun L : Subgroup H => ¬ L ≤ H₀), 12 * Nat.card (MulAut L) := by
      refine Finset.sum_congr rfl fun L hL => ?_
      rw [Finset.mem_filter, Finset.mem_filter] at hL
      exact hval_nle L hL.1.2 hL.2
    rw [hcongr, ← Finset.mul_sum]
    have htot := cyclic_gaussSum_eq_card H
    have hsplit_H := Finset.sum_filter_add_sum_filter_not S_cyc (fun L : Subgroup H => L ≤ H₀)
      (f := fun L : Subgroup H => Nat.card (MulAut L))
    have hle_sum : ∑ L ∈ S_cyc.filter (fun L : Subgroup H => L ≤ H₀), Nat.card (MulAut L) =
        Nat.card H₀ := by
      rw [← sum_cyclic_le_eq_card_local H₀]
      refine Finset.sum_congr (by ext L; simp [S_cyc]) (fun _ _ => rfl)
    rw [hle_sum] at hsplit_H
    have hrem : ∑ L ∈ S_cyc.filter (fun L : Subgroup H => ¬ L ≤ H₀), Nat.card (MulAut L) =
        Fintype.card H - Nat.card H₀ := by
      change ∑ L ∈ S_cyc, Nat.card (MulAut L) = Fintype.card H at htot
      omega
    rw [hrem]
  rw [hpart1, hpart2, hH_eq_3H₀]
  omega

open Classical in
private theorem local_tower_sum_ge_qeight {G : Type*} [Group G] [Fintype G]
    (Q H : Subgroup G) [Fintype Q] [Fintype H]
    (eQ : Q ≃* QuaternionGroup 2)
    (hnorm : ∀ h ∈ H, ∀ q ∈ Q, h * q * h⁻¹ ∈ Q)
    (hinf : Q ⊓ H = ⊥) (hHodd : Odd (Fintype.card H))
    (hact : ¬ H ≤ Subgroup.centralizer (Q : Set G)) :
    16 * Fintype.card H ≤
      ∑ K ∈ Finset.univ.filter (fun K : Subgroup G =>
          ∃ L : Subgroup H, IsCyclic L ∧ K = Q ⊔ L.map H.subtype),
        Nat.card (MulAut K) := by
  let act : H →* MulAut Q :=
    { toFun := fun h =>
        { toFun := fun q => ⟨h.1 * q.1 * h.1⁻¹, hnorm h.1 h.2 q.1 q.2⟩
          invFun := fun q => ⟨h.1⁻¹ * q.1 * h.1, by simpa using hnorm h.1⁻¹ (H.inv_mem h.2) q.1 q.2⟩
          left_inv := fun q => Subtype.ext (by group)
          right_inv := fun q => Subtype.ext (by group)
          map_mul' := fun q₁ q₂ => Subtype.ext (by
            change h.1 * (q₁.1 * q₂.1) * h.1⁻¹ = (h.1 * q₁.1 * h.1⁻¹) * (h.1 * q₂.1 * h.1⁻¹); group) }
      map_one' := by ext q; change (1 : G) * q.1 * (1 : G)⁻¹ = q.1; simp
      map_mul' := fun h₁ h₂ => by
        ext q
        change (h₁.1 * h₂.1) * q.1 * (h₁.1 * h₂.1)⁻¹ = h₁.1 * (h₂.1 * q.1 * h₂.1⁻¹) * h₁.1⁻¹
        group }
  let H₀ : Subgroup H := act.ker
  have hH₀_iff : ∀ h : H, h ∈ H₀ ↔ (h : G) ∈ Subgroup.centralizer (Q : Set G) := by
    intro h
    simp only [H₀, MonoidHom.mem_ker, Subgroup.mem_centralizer_iff, SetLike.mem_coe]
    constructor
    · intro hh q hq
      have h1 := congrArg (fun f : MulAut Q => (f ⟨q, hq⟩ : G)) hh
      change (h : G) * q * (h : G)⁻¹ = q at h1
      calc q * (h : G) = ((h : G) * q * (h : G)⁻¹) * (h : G) := by rw [h1]
        _ = (h : G) * q := by group
    · intro hh
      ext ⟨q, hq⟩
      change (h : G) * q * (h : G)⁻¹ = q
      calc (h : G) * q * (h : G)⁻¹ = (q * (h : G)) * (h : G)⁻¹ := by rw [hh q hq]
        _ = q := by group
  have hrange_card : Nat.card act.range = 3 := by
    have hd1 : Nat.card act.range ∣ Fintype.card H := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange act).toEquiv,
        ← Subgroup.index_eq_card, ← Nat.card_eq_fintype_card]
      exact Subgroup.index_dvd_card act.ker
    have hd2 : Nat.card act.range ∣ 24 := by
      have h := Subgroup.card_subgroup_dvd_card act.range
      rwa [card_mulAut_congr eQ, card_mulAut_quaternion_eight] at h
    have hodd_r : Odd (Nat.card act.range) := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h2
      exact Nat.not_even_iff_odd.mpr hHodd (even_iff_two_dvd.mpr (h2.trans hd1))
    have hne1 : Nat.card act.range ≠ 1 := by
      intro h1
      apply hact
      intro h hh
      have htriv : act ⟨h, hh⟩ = 1 := by
        have : Subsingleton act.range := (Nat.card_eq_one_iff_unique.mp h1).1
        exact congrArg Subtype.val (Subsingleton.elim (⟨act ⟨h, hh⟩, ⟨⟨h, hh⟩, rfl⟩⟩ : act.range) 1)
      exact (hH₀_iff ⟨h, hh⟩).mp htriv
    have hd3 : Nat.card act.range ∣ 3 := by
      have hcop8 : Nat.Coprime (Nat.card act.range) 8 := by
        have h2 : Nat.Coprime (Nat.card act.range) 2 :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 =>
            Nat.not_even_iff_odd.mpr hodd_r (even_iff_two_dvd.mpr h2)).symm
        simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2.pow_right 3
      exact hcop8.dvd_of_dvd_mul_left (show Nat.card act.range ∣ 8 * 3 by simpa using hd2)
    rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ hd3 with h1 | h3
    · exact absurd h1 hne1
    · exact h3
  have hH_eq_3H₀ : Fintype.card H = 3 * Nat.card H₀ := by
    have hlag := Subgroup.card_mul_index H₀
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange act).toEquiv, hrange_card,
      Nat.card_eq_fintype_card (α := H), mul_comm] at hlag
    exact hlag.symm
  let mapL : Subgroup H → Subgroup G := fun L => Q ⊔ L.map H.subtype
  have hmapL_inj : Function.Injective mapL := fun L₁ L₂ h => by
    have h1 := congrArg (· ⊓ H) h
    simp only [mapL] at h1
    rw [sup_inf_right_eq_of_norm_disj hnorm hinf (by rintro _ ⟨x, _, rfl⟩; exact x.2),
      sup_inf_right_eq_of_norm_disj hnorm hinf (by rintro _ ⟨x, _, rfl⟩; exact x.2)] at h1
    exact Subgroup.map_injective H.subtype_injective h1
  have hsum_eq : ∑ L ∈ Finset.univ.filter (fun L : Subgroup H => IsCyclic L),
        Nat.card (MulAut (mapL L)) =
      ∑ K ∈ Finset.univ.filter (fun K : Subgroup G =>
          ∃ L : Subgroup H, IsCyclic L ∧ K = Q ⊔ L.map H.subtype),
        Nat.card (MulAut K) := by
    refine Finset.sum_bij (fun L _ => mapL L) ?_ ?_ ?_ ?_
    · intro L hL
      rw [Finset.mem_filter] at hL ⊢
      exact ⟨Finset.mem_univ _, L, hL.2, rfl⟩
    · intro L₁ _ L₂ _ h; exact hmapL_inj h
    · intro K hK
      rw [Finset.mem_filter] at hK
      obtain ⟨L, hLcyc, rfl⟩ := hK.2
      exact ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLcyc⟩, rfl⟩
    · intro _ _; rfl
  rw [← hsum_eq]
  have hval_le : ∀ L : Subgroup H, L ≤ H₀ →
      Nat.card (MulAut (mapL L)) = 24 * Nat.card (MulAut L) := by
    intro L hL
    have hL_cent : L.map H.subtype ≤ Subgroup.centralizer (Q : Set G) := by
      rintro _ ⟨h, hh, rfl⟩; exact (hH₀_iff h).mp (hL hh)
    have hinf_QL : Q ⊓ L.map H.subtype = ⊥ := by
      refine le_antisymm ?_ bot_le
      exact (inf_le_inf_left Q (by rintro _ ⟨h, _, rfl⟩; exact h.2)).trans hinf.le
    have eL : L ≃* L.map H.subtype := Subgroup.equivMapOfInjective L H.subtype H.subtype_injective
    have eM : QuaternionGroup 2 × L ≃* mapL L :=
      (MulEquiv.prodCongr eQ.symm eL).trans (supEquivProdOfComm Q (L.map H.subtype) hinf_QL hL_cent)
    have hcop_QL : Nat.Coprime (Nat.card (QuaternionGroup 2)) (Nat.card L) := by
      have h8 : Nat.card (QuaternionGroup 2) = 8 := by rw [Nat.card_eq_fintype_card]; decide
      rw [h8]
      have hdvd : Nat.card L ∣ Fintype.card H := by
        rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card L
      have hLodd : Odd (Nat.card L) := by
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        intro h2; exact Nat.not_even_iff_odd.mpr hHodd (even_iff_two_dvd.mpr (h2.trans hdvd))
      have h2L : Nat.Coprime 2 (Nat.card L) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 =>
          Nat.not_even_iff_odd.mpr hLodd (even_iff_two_dvd.mpr h2)
      simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2L.pow_left 3
    rw [← card_mulAut_congr eM, card_mulAut_prod_of_coprime hcop_QL, card_mulAut_quaternion_eight]
  have hval_nle : ∀ L : Subgroup H, IsCyclic L → ¬ L ≤ H₀ →
      Nat.card (MulAut (mapL L)) = 12 * Nat.card (MulAut L) := by
    intro L hLcyc hLnle
    obtain ⟨hL, hhL_gen⟩ := hLcyc.exists_generator
    set m := Nat.card L
    have hm_pos : 0 < m := Nat.card_pos
    have : NeZero m := ⟨hm_pos.ne'⟩
    have hord_hL : orderOf hL = m := orderOf_eq_card_of_forall_mem_zpowers hhL_gen
    have hord_h : orderOf (hL.1 : G) = m := by
      rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hord_hL]
    have hm_odd : Odd m := by
      have hdvd : m ∣ Fintype.card H := by
        rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card L
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h2; exact Nat.not_even_iff_odd.mpr hHodd (even_iff_two_dvd.mpr (h2.trans hdvd))
    have hact_ne1 : act hL.1 ≠ 1 := by
      intro h1
      apply hLnle
      intro x hx
      obtain ⟨r, hr⟩ := hhL_gen ⟨x, hx⟩
      have hx_eq : x = hL.1 ^ r := congrArg Subtype.val hr.symm
      rw [hx_eq]
      exact H₀.zpow_mem h1 r
    have hact_ord3 : orderOf (act hL.1) = 3 := by
      have hdvd : orderOf (act hL.1) ∣ 3 := by
        rw [← hrange_card]
        have h := orderOf_dvd_card (x := (⟨act hL.1, ⟨hL.1, rfl⟩⟩ : act.range))
        rwa [← Subgroup.orderOf_coe, ← Nat.card_eq_fintype_card] at h
      rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ hdvd with h1 | h3
      · exact absurd (orderOf_eq_one_iff.mp h1) hact_ne1
      · exact h3
    have h3m : 3 ∣ m := by
      rw [← hact_ord3, ← hord_hL]
      have h1 : orderOf (act hL.1) ∣ orderOf hL.1 := orderOf_map_dvd act hL.1
      rwa [Subgroup.orderOf_coe] at h1
    let σ : MulAut (QuaternionGroup 2) := (MulAut.congr eQ) (act hL.1)
    have hσ_ord : orderOf σ = 3 := by
      have h := orderOf_injective (MulAut.congr eQ).toMonoidHom (MulAut.congr eQ).injective (act hL.1)
      change orderOf ((MulAut.congr eQ).toMonoidHom (act hL.1)) = 3
      rw [h, hact_ord3]
    obtain ⟨γ, hγ⟩ := q8Aut_order3_conj σ hσ_ord
    let eQ' : Q ≃* QuaternionGroup 2 := eQ.trans γ
    have hconj_eq : ∀ x : QuaternionGroup 2,
        (hL.1 : G) * (eQ'.symm x : G) * (hL.1 : G)⁻¹ = (eQ'.symm (q8Cycle x) : G) := by
      intro x
      have h1 := congrArg (fun f : MulAut (QuaternionGroup 2) => f x) hγ
      change γ (eQ (act hL.1 (eQ.symm (γ.symm x)))) = q8Cycle x at h1
      have h2 := congrArg (fun z : QuaternionGroup 2 => (eQ'.symm z : G)) h1
      simpa [eQ', act] using h2
    have hconj_pow : ∀ (k : ℕ) (x : QuaternionGroup 2),
        (hL.1 : G) ^ k * (eQ'.symm x : G) = (eQ'.symm ((q8Cycle ^ k) x) : G) * (hL.1 : G) ^ k := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        have hstep : (hL.1 : G) * (eQ'.symm x : G) = (eQ'.symm (q8Cycle x) : G) * (hL.1 : G) := by
          calc (hL.1 : G) * (eQ'.symm x : G) = ((hL.1 : G) * (eQ'.symm x : G) * (hL.1 : G)⁻¹) * (hL.1 : G) := by group
            _ = (eQ'.symm (q8Cycle x) : G) * (hL.1 : G) := by rw [hconj_eq]
        calc
          (hL.1 : G) ^ (k + 1) * (eQ'.symm x : G)
              = (hL.1 : G) ^ k * ((hL.1 : G) * (eQ'.symm x : G)) := by rw [pow_succ, mul_assoc]
          _ = ((hL.1 : G) ^ k * (eQ'.symm (q8Cycle x) : G)) * (hL.1 : G) := by rw [hstep, mul_assoc]
          _ = ((eQ'.symm ((q8Cycle ^ k) (q8Cycle x)) : G) * (hL.1 : G) ^ k) * (hL.1 : G) := by rw [ih]
          _ = (eQ'.symm ((q8Cycle ^ (k + 1)) x) : G) * (hL.1 : G) ^ (k + 1) := by
              rw [mul_assoc, ← pow_succ, pow_succ']; rfl
    have hhL_pow_m : (hL.1 : G) ^ m = 1 := by rw [← hord_h]; exact pow_orderOf_eq_one _
    let Φ : QEightSemidirectOdd m →* mapL L :=
      { toFun := fun g =>
          ⟨(eQ'.symm g.fst : G) * (hL.1 : G) ^ (Multiplicative.toAdd g.snd).val,
            Subgroup.mul_mem _ (Subgroup.mem_sup_left (eQ'.symm g.fst).2)
              (Subgroup.mem_sup_right (Subgroup.pow_mem _ (Subgroup.mem_map_of_mem H.subtype hL.2) _))⟩
        map_one' := by apply Subtype.ext; simp
        map_mul' := fun g₁ g₂ => by
          apply Subtype.ext
          have htw : q8Twist m g₁.snd = q8Cycle ^ (Multiplicative.toAdd g₁.snd).val := by
            simp [q8Twist, h3m, hm_pos]
          have hpow : (hL.1 : G) ^ (Multiplicative.toAdd (g₁.snd * g₂.snd)).val =
              (hL.1 : G) ^ (Multiplicative.toAdd g₁.snd).val *
                (hL.1 : G) ^ (Multiplicative.toAdd g₂.snd).val := by
            change (hL.1 : G) ^ (Multiplicative.toAdd g₁.snd + Multiplicative.toAdd g₂.snd).val = _
            rw [ZMod.val_add, pow_mod_of_pow_eq_one_aux hhL_pow_m, pow_add]
          change (eQ'.symm (g₁.fst * q8Twist m g₁.snd g₂.fst) : G) *
              (hL.1 : G) ^ (Multiplicative.toAdd (g₁.snd * g₂.snd)).val =
            ((eQ'.symm g₁.fst : G) * (hL.1 : G) ^ (Multiplicative.toAdd g₁.snd).val) *
              ((eQ'.symm g₂.fst : G) * (hL.1 : G) ^ (Multiplicative.toAdd g₂.snd).val)
          rw [map_mul, Subgroup.coe_mul, htw, hpow]
          calc
            (eQ'.symm g₁.fst : G) * (eQ'.symm ((q8Cycle ^ (Multiplicative.toAdd g₁.snd).val) g₂.fst) : G) *
                ((hL.1 : G) ^ (Multiplicative.toAdd g₁.snd).val * (hL.1 : G) ^ (Multiplicative.toAdd g₂.snd).val)
                = (eQ'.symm g₁.fst : G) *
                  ((eQ'.symm ((q8Cycle ^ (Multiplicative.toAdd g₁.snd).val) g₂.fst) : G) *
                    (hL.1 : G) ^ (Multiplicative.toAdd g₁.snd).val) *
                  (hL.1 : G) ^ (Multiplicative.toAdd g₂.snd).val := by group
            _ = (eQ'.symm g₁.fst : G) *
                  ((hL.1 : G) ^ (Multiplicative.toAdd g₁.snd).val * (eQ'.symm g₂.fst : G)) *
                  (hL.1 : G) ^ (Multiplicative.toAdd g₂.snd).val := by rw [← hconj_pow]
            _ = _ := by group }
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_one']
      intro g
      constructor
      · intro h
        have hval : (eQ'.symm g.fst : G) * (hL.1 : G) ^ (Multiplicative.toAdd g.snd).val = 1 :=
          congrArg Subtype.val h
        have hmem_inf : (eQ'.symm g.fst : G) ∈ Q ⊓ H :=
          ⟨(eQ'.symm g.fst).2, (eq_inv_of_mul_eq_one_left hval) ▸
            H.inv_mem (H.pow_mem hL.1.2 _)⟩
        rw [hinf, Subgroup.mem_bot] at hmem_inf
        have hfst1 : g.fst = 1 :=
          eQ'.symm.injective ((Subtype.ext hmem_inf).trans (map_one eQ'.symm).symm)
        have hsnd_pow : (hL.1 : G) ^ (Multiplicative.toAdd g.snd).val = 1 := by
          rw [hmem_inf, one_mul] at hval; exact hval
        have hdvd : orderOf (hL.1 : G) ∣ (Multiplicative.toAdd g.snd).val :=
          orderOf_dvd_of_pow_eq_one hsnd_pow
        rw [hord_h] at hdvd
        have hv0 : (Multiplicative.toAdd g.snd).val = 0 := by
          rcases Nat.eq_zero_or_pos (Multiplicative.toAdd g.snd).val with h0 | hpos
          · exact h0
          · have := Nat.le_of_dvd hpos hdvd; have := (Multiplicative.toAdd g.snd).val_lt; omega
        have hsnd1 : g.snd = 1 := Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hv0)
        exact QEightSemidirectOdd.ext hfst1 hsnd1
      · intro h; rw [h, map_one]
    have hΦ_surj : Function.Surjective Φ := by
      rintro ⟨x, hx⟩
      obtain ⟨q, hq, l, hl, rfl⟩ := (mem_sup_iff_mul_of_norm (fun l hl => by
        rcases hl with ⟨h, _, rfl⟩; exact hnorm h.1 h.2)).mp hx
      rcases hl with ⟨h, hhL, rfl⟩
      obtain ⟨r, hr⟩ := hhL_gen ⟨h, hhL⟩
      have hh_eq : (h : G) = (hL.1 : G) ^ r := by
        have := congrArg (fun z : L => (z.1 : G)) hr.symm
        simpa using this
      have hpow_zmod : (hL.1 : G) ^ r = (hL.1 : G) ^ (r : ZMod m).val := by
        have hdvd : ((m : ℕ) : ℤ) ∣ r - (((r : ZMod m).val : ℕ) : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
        obtain ⟨t, ht⟩ := hdvd
        have hr_eq : r = (((r : ZMod m).val : ℕ) : ℤ) + ((m : ℕ) : ℤ) * t := by linarith
        conv_lhs => rw [hr_eq, zpow_add, zpow_natCast, zpow_mul, zpow_natCast, hhL_pow_m, one_zpow, mul_one]
      refine ⟨⟨eQ' ⟨q, hq⟩, Multiplicative.ofAdd (r : ZMod m)⟩, Subtype.ext ?_⟩
      change (eQ'.symm (eQ' ⟨q, hq⟩) : G) * (hL.1 : G) ^ (r : ZMod m).val = q * (h : G)
      rw [eQ'.symm_apply_apply, hh_eq, hpow_zmod]
    let eM : QEightSemidirectOdd m ≃* mapL L := MulEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
    rw [← card_mulAut_congr eM, card_mulAut_qeightSemidirectOdd hm_odd h3m, IsCyclic.card_mulAut L]
  let S_cyc := Finset.univ.filter (fun L : Subgroup H => IsCyclic L)
  rw [← Finset.sum_filter_add_sum_filter_not S_cyc (fun L : Subgroup H => L ≤ H₀)]
  have hpart1 : ∑ L ∈ S_cyc.filter (fun L : Subgroup H => L ≤ H₀), Nat.card (MulAut (mapL L)) =
      24 * Nat.card H₀ := by
    have hcongr : ∑ L ∈ S_cyc.filter (fun L : Subgroup H => L ≤ H₀), Nat.card (MulAut (mapL L)) =
        ∑ L ∈ Finset.univ.filter (fun L : Subgroup H => IsCyclic L ∧ L ≤ H₀),
          24 * Nat.card (MulAut L) := by
      refine Finset.sum_congr (by ext L; simp [S_cyc]) fun L hL => ?_
      rw [Finset.mem_filter] at hL
      exact hval_le L hL.2.2
    rw [hcongr, ← Finset.mul_sum, sum_cyclic_le_eq_card_local H₀]
  have hpart2 : ∑ L ∈ S_cyc.filter (fun L : Subgroup H => ¬ L ≤ H₀), Nat.card (MulAut (mapL L)) =
      12 * (Fintype.card H - Nat.card H₀) := by
    have hcongr : ∑ L ∈ S_cyc.filter (fun L : Subgroup H => ¬ L ≤ H₀), Nat.card (MulAut (mapL L)) =
        ∑ L ∈ S_cyc.filter (fun L : Subgroup H => ¬ L ≤ H₀), 12 * Nat.card (MulAut L) := by
      refine Finset.sum_congr rfl fun L hL => ?_
      rw [Finset.mem_filter, Finset.mem_filter] at hL
      exact hval_nle L hL.1.2 hL.2
    rw [hcongr, ← Finset.mul_sum]
    have htot := cyclic_gaussSum_eq_card H
    have hsplit_H := Finset.sum_filter_add_sum_filter_not S_cyc (fun L : Subgroup H => L ≤ H₀)
      (f := fun L : Subgroup H => Nat.card (MulAut L))
    have hle_sum : ∑ L ∈ S_cyc.filter (fun L : Subgroup H => L ≤ H₀), Nat.card (MulAut L) =
        Nat.card H₀ := by
      rw [← sum_cyclic_le_eq_card_local H₀]
      refine Finset.sum_congr (by ext L; simp [S_cyc]) (fun _ _ => rfl)
    rw [hle_sum] at hsplit_H
    have hrem : ∑ L ∈ S_cyc.filter (fun L : Subgroup H => ¬ L ≤ H₀), Nat.card (MulAut L) =
        Fintype.card H - Nat.card H₀ := by
      change ∑ L ∈ S_cyc, Nat.card (MulAut L) = Fintype.card H at htot
      omega
    rw [hrem]
  rw [hpart1, hpart2, hH_eq_3H₀]
  omega

/-! ### Frobenius's normal `p`-complement theorem and automatic `2`-complements -/

/-! #### Frobenius's normal `p`-complement theorem -/

private def FrobHyp (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ Q : Subgroup G, IsPGroup p Q → Q ≠ ⊥ → IsPGroup p Q.normalizerMonoidHom.range

private theorem isPGroup_of_mulAut_isPGroup {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup p (MulAut Q)) :
    IsPGroup p Q.normalizerMonoidHom.range :=
  IsPGroup.of_injective hQ Q.normalizerMonoidHom.range.subtype
    Q.normalizerMonoidHom.range.subtype_injective

private theorem isPGroup_mulAut_of_isCyclic_isPGroup {P : Type*}
    [Group P] [Finite P] (hP : IsPGroup 2 P) (hcyc : IsCyclic P) :
    IsPGroup 2 (MulAut P) := by
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · refine IsPGroup.of_card (n := 0) ?_
    rw [hcyc.card_mulAut, hk, pow_zero, Nat.totient_one]
  · refine IsPGroup.of_card (n := k - 1) ?_
    rw [hcyc.card_mulAut, hk, Nat.totient_prime_pow Nat.prime_two hkpos]
    simp

private theorem isComplement'_of_normal_pComplement {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] {K : Subgroup G} [K.Normal]
    (hQ : IsPGroup p (G ⧸ K)) (hK : ¬ p ∣ Nat.card K) (P : Sylow p G) :
    K.IsComplement' (P : Subgroup G) := by
  have hp : p.Prime := Fact.out
  have hcopKP : Nat.Coprime (Nat.card K) (Nat.card (P : Subgroup G)) := by
    obtain ⟨a, ha⟩ := P.2.exists_card_eq
    rw [ha]
    exact ((hp.coprime_iff_not_dvd.mpr hK).symm).pow_right a
  have hinf : K ⊓ (P : Subgroup G) = ⊥ := by
    refine Subgroup.eq_bot_of_card_eq _ ?_
    have hd1 : Nat.card (K ⊓ (P : Subgroup G) : Subgroup G) ∣ Nat.card K :=
      Subgroup.card_dvd_of_le inf_le_left
    have hd2 : Nat.card (K ⊓ (P : Subgroup G) : Subgroup G) ∣ Nat.card (P : Subgroup G) :=
      Subgroup.card_dvd_of_le inf_le_right
    exact Nat.eq_one_of_dvd_one (hcopKP.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
  have hcardP : Nat.card (P : Subgroup G) = Nat.card (G ⧸ K) := by
    obtain ⟨a, ha⟩ := P.2.exists_card_eq
    obtain ⟨b, hb⟩ := hQ.exists_card_eq
    have hlagP : Nat.card (P : Subgroup G) * (P : Subgroup G).index = Nat.card G :=
      Subgroup.card_mul_index (P : Subgroup G)
    have hlagK : Nat.card K * Nat.card (G ⧸ K) = Nat.card G := by
      rw [← Subgroup.index_eq_card]
      exact Subgroup.card_mul_index K
    have hcop_a : Nat.Coprime (p ^ a) (Nat.card K) :=
      (hp.coprime_iff_not_dvd.mpr hK).pow_left a
    have hcop_b : Nat.Coprime (p ^ b) (P : Subgroup G).index :=
      (hp.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left b
    have h1 : p ^ a ∣ p ^ b := by
      apply hcop_a.dvd_of_dvd_mul_left
      rw [← hb, hlagK, ← hlagP, ha]
      exact dvd_mul_right _ _
    have h2 : p ^ b ∣ p ^ a := by
      apply hcop_b.dvd_of_dvd_mul_right
      rw [← ha, hlagP, ← hlagK, hb]
      exact dvd_mul_left _ _
    rw [ha, hb]
    exact Nat.dvd_antisymm h1 h2
  have hmul_card : Nat.card K * Nat.card (P : Subgroup G) = Nat.card G := by
    rw [hcardP, ← Subgroup.index_eq_card]
    exact Subgroup.card_mul_index K
  have hsup : K ⊔ (P : Subgroup G) = ⊤ := by
    refine Subgroup.eq_top_of_le_card _ ?_
    exact le_of_eq (by
      have hcard_prod : Nat.card ((P : Subgroup G) ⊔ K : Subgroup G) =
          Nat.card K * Nat.card (P : Subgroup G) := by
        have hquot := QuotientGroup.quotientInfEquivProdNormalQuotient (P : Subgroup G) K
        have h1 : Nat.card ((P : Subgroup G) ⧸ K.subgroupOf (P : Subgroup G)) =
            Nat.card (P : Subgroup G) := by
          have hbot : K.subgroupOf (P : Subgroup G) = ⊥ := by
            ext ⟨x, hx⟩
            simp only [Subgroup.mem_subgroupOf, Subgroup.mem_bot, Subtype.ext_iff, Subgroup.coe_one]
            exact ⟨fun hxK => Subgroup.mem_bot.mp (hinf ▸ ⟨hxK, hx⟩), fun h1 => h1 ▸ K.one_mem⟩
          rw [hbot]
          exact Nat.card_congr (QuotientGroup.quotientBot.toEquiv)
        have h2 : Nat.card (((P : Subgroup G) ⊔ K : Subgroup G) ⧸ K.subgroupOf ((P : Subgroup G) ⊔ K)) =
            Nat.card (P : Subgroup G) := by
          rw [← h1]
          exact (Nat.card_congr hquot.toEquiv).symm
        have hlag := Subgroup.card_mul_index (K.subgroupOf ((P : Subgroup G) ⊔ K))
        rw [Subgroup.index_eq_card, h2] at hlag
        have hKeq : Nat.card (K.subgroupOf ((P : Subgroup G) ⊔ K)) = Nat.card K :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
        rw [hKeq] at hlag
        exact hlag.symm
      rw [sup_comm, hcard_prod, hmul_card])
  exact Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hinf)
    (Set.eq_univ_iff_forall.mpr fun g => by
      have hg : g ∈ K ⊔ (P : Subgroup G) := hsup.symm ▸ Subgroup.mem_top g
      obtain ⟨k, hk, u, hu, hEq⟩ := (mem_sup_iff_mul_of_norm (fun _ _ q hq =>
        (inferInstance : K.Normal).conj_mem q hq _)).mp hg
      exact ⟨k, hk, u, hu, hEq.symm⟩)

private theorem pPrime_le_normal_pComplement {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    {K : Subgroup G} [K.Normal] (hQ : IsPGroup p (G ⧸ K)) {M : Subgroup G}
    (hM : ¬ p ∣ Nat.card M) : M ≤ K := by
  have hp : p.Prime := Fact.out
  intro x hx
  rw [← QuotientGroup.eq_one_iff]
  have hord1 : orderOf (QuotientGroup.mk' K x) ∣ Nat.card M := by
    have h1 := orderOf_map_dvd (QuotientGroup.mk' K) x
    have h2 : orderOf x ∣ Nat.card M := by
      have h : orderOf (⟨x, hx⟩ : M) ∣ Nat.card M := orderOf_dvd_natCard (⟨x, hx⟩ : M)
      rwa [← Subgroup.orderOf_coe] at h
    exact h1.trans h2
  obtain ⟨k, hk⟩ := hQ.exists_card_eq
  have hord2 : orderOf (QuotientGroup.mk' K x) ∣ p ^ k := by
    rw [← hk]
    exact orderOf_dvd_natCard (QuotientGroup.mk' K x)
  have hcop : Nat.Coprime (Nat.card M) (p ^ k) :=
    ((hp.coprime_iff_not_dvd.mpr hM).symm).pow_right k
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord1 hord2))

private theorem characteristic_of_normal_pComplement {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] {K : Subgroup G} [K.Normal]
    (hQ : IsPGroup p (G ⧸ K)) (hK : ¬ p ∣ Nat.card K) : K.Characteristic := by
  rw [Subgroup.characteristic_iff_comap_le]
  intro φ
  have hcard : Nat.card (K.comap φ.toMonoidHom) = Nat.card K := by
    let e : K.comap φ.toMonoidHom ≃* K :=
      { toFun := fun x => ⟨φ x.1, x.2⟩
        invFun := fun y => ⟨φ.symm y.1, by change φ (φ.symm y.1) ∈ K; rw [φ.apply_symm_apply]; exact y.2⟩
        left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1)
        map_mul' := fun _ _ => Subtype.ext (map_mul φ _ _) }
    exact Nat.card_congr e.toEquiv
  exact pPrime_le_normal_pComplement hQ (hcard.symm ▸ hK)

private theorem normal_map_subtype_of_characteristic {G : Type*} [Group G]
    {N : Subgroup G} [N.Normal] {K : Subgroup N} (hK : K.Characteristic) :
    (K.map N.subtype).Normal := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ g
  let φ : MulAut N :=
    { toFun := fun y => ⟨g * y.1 * g⁻¹, (inferInstance : N.Normal).conj_mem y.1 y.2 g⟩
      invFun := fun y => ⟨g⁻¹ * y.1 * g, by simpa using (inferInstance : N.Normal).conj_mem y.1 y.2 g⁻¹⟩
      left_inv := fun y => Subtype.ext (by group)
      right_inv := fun y => Subtype.ext (by group)
      map_mul' := fun y₁ y₂ => Subtype.ext (by
        change g * (y₁.1 * y₂.1) * g⁻¹ = (g * y₁.1 * g⁻¹) * (g * y₂.1 * g⁻¹); group) }
  have hmem : φ x ∈ K := by
    have hle : K.comap φ.symm.toMonoidHom ≤ K := (Subgroup.characteristic_iff_comap_le.mp hK) φ.symm
    exact hle (by change φ.symm (φ x) ∈ K; rw [φ.symm_apply_apply]; exact hx)
  exact ⟨φ x, hmem, rfl⟩

private theorem frobHyp_subgroup {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hFrob : FrobHyp p G) (H : Subgroup G) : FrobHyp p H := by
  intro Q hQ hQne
  let Q' : Subgroup G := Q.map H.subtype
  let eQ : Q ≃* Q' := Subgroup.equivMapOfInjective Q H.subtype H.subtype_injective
  have hQ'p : IsPGroup p Q' := hQ.map H.subtype
  have hQ'ne : Q' ≠ ⊥ := fun hbot => hQne (by
    rw [eq_bot_iff]
    intro x hx
    have hmem : (x : G) ∈ Q' := ⟨x, hx, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact Subgroup.mem_bot.mpr (Subtype.ext hmem))
  have hNorm' : IsPGroup p Q'.normalizerMonoidHom.range := hFrob Q' hQ'p hQ'ne
  have hle : Q.normalizerMonoidHom.range.map (MulAut.congr eQ).toMonoidHom ≤
      Q'.normalizerMonoidHom.range := by
    rintro _ ⟨_, ⟨⟨n, hn⟩, rfl⟩, rfl⟩
    have hn' : (n : G) ∈ Subgroup.normalizer (Q' : Set G) := by
      rw [Subgroup.mem_normalizer_iff]
      intro z
      constructor
      · rintro ⟨q, hq, rfl⟩
        have hnq : n * q * n⁻¹ ∈ Q := by
          have h := (Subgroup.mem_normalizer_iff.mp hn q).mp hq
          simpa using h
        exact ⟨n * q * n⁻¹, hnq, by simp [mul_assoc]⟩
      · intro hz
        rcases hz with ⟨q', hq', hEq⟩
        have hnq : n⁻¹ * q' * n ∈ Q := by
          have h := (Subgroup.mem_normalizer_iff.mp hn (n⁻¹ * q' * n)).mpr (by simpa [mul_assoc] using hq')
          exact h
        exact ⟨n⁻¹ * q' * n, hnq, by
          have h1 : (n : G) * z * (n : G)⁻¹ = (q' : G) := hEq.symm
          calc (n⁻¹ * q' * n : H).1 = (n : G)⁻¹ * (q' : G) * (n : G) := by simp [mul_assoc]
            _ = (n : G)⁻¹ * ((n : G) * z * (n : G)⁻¹) * (n : G) := by rw [← h1]
            _ = z := by group⟩
    refine ⟨⟨(n : G), hn'⟩, ?_⟩
    apply MulEquiv.ext
    rintro ⟨_, ⟨q, hq, rfl⟩⟩
    apply Subtype.ext
    have heq : (⟨H.subtype q, ⟨q, hq, rfl⟩⟩ : Q') = eQ ⟨q, hq⟩ := Subtype.ext rfl
    rw [heq]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.congr_apply, MulEquiv.trans_apply,
      MulEquiv.symm_apply_apply]
    change (n : G) * (q : G) * (n : G)⁻¹ = ((n * q * n⁻¹ : H) : G)
    simp [mul_assoc]
  let f : Q.normalizerMonoidHom.range →* Q'.normalizerMonoidHom.range :=
    { toFun := fun φ => ⟨MulAut.congr eQ φ.1, hle ⟨φ.1, φ.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one (MulAut.congr eQ))
      map_mul' := fun x y => Subtype.ext (map_mul (MulAut.congr eQ) x.1 y.1) }
  exact IsPGroup.of_injective hNorm' f
    (fun _ _ h => Subtype.ext ((MulAut.congr eQ).injective (congrArg Subtype.val h)))

private theorem frobHyp_quotient_of_coprime {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hFrob : FrobHyp p G) (M : Subgroup G) [M.Normal] (hM : ¬ p ∣ Nat.card M) :
    FrobHyp p (G ⧸ M) := by
  have hp : p.Prime := Fact.out
  intro Qbar hQbar hQbar_ne
  let π := QuotientGroup.mk' M
  let H : Subgroup G := Qbar.comap π
  let S_syl : Sylow p H := default
  let S : Subgroup G := S_syl.1.map H.subtype
  have hS_le_H : S ≤ H := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hM_le_H : M ≤ H := fun m hm => by
    change π m ∈ Qbar
    have h1 : π m = 1 := (QuotientGroup.eq_one_iff m).mpr hm
    rw [h1]
    exact Qbar.one_mem
  have hS_p : IsPGroup p S := S_syl.2.map H.subtype
  have hS_inf_M : S ⊓ M = ⊥ := by
    refine Subgroup.eq_bot_of_card_eq _ ?_
    obtain ⟨a, ha⟩ := hS_p.exists_card_eq
    have hcop : Nat.Coprime (Nat.card S) (Nat.card M) := by
      rw [ha]; exact (hp.coprime_iff_not_dvd.mpr hM).pow_left a
    exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸
      Nat.dvd_gcd (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right))
  have hH_card : Nat.card H = Nat.card M * Nat.card Qbar := by
    let πH : H →* Qbar :=
      { toFun := fun x => ⟨π x.1, x.2⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun x y => Subtype.ext (map_mul π x.1 y.1) }
    have hsurj : Function.Surjective πH := by
      rintro ⟨q, hq⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M q
      exact ⟨⟨g, hq⟩, rfl⟩
    have hker_card : Nat.card πH.ker = Nat.card M := by
      let eK : πH.ker ≃* M :=
        { toFun := fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff x.1.1).mp (congrArg Subtype.val x.2)⟩
          invFun := fun m => ⟨⟨m.1, hM_le_H m.2⟩, Subtype.ext ((QuotientGroup.eq_one_iff m.1).mpr m.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      exact Nat.card_congr eK.toEquiv
    have hlag := Subgroup.card_mul_index πH.ker
    rw [hker_card, Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πH hsurj).toEquiv] at hlag
    exact hlag.symm
  have hS_card : Nat.card S = Nat.card Qbar := by
    obtain ⟨a, ha⟩ := hS_p.exists_card_eq
    obtain ⟨b, hb⟩ := hQbar.exists_card_eq
    have hS_eq : Nat.card S = Nat.card (S_syl : Subgroup H) :=
      (Nat.card_congr (Subgroup.equivMapOfInjective S_syl.1 H.subtype H.subtype_injective).toEquiv).symm
    have hlagS : Nat.card (S_syl : Subgroup H) * (S_syl : Subgroup H).index = Nat.card H :=
      Subgroup.card_mul_index (S_syl : Subgroup H)
    rw [← hS_eq, hH_card] at hlagS
    have hcop_a : Nat.Coprime (p ^ a) (Nat.card M) := (hp.coprime_iff_not_dvd.mpr hM).pow_left a
    have hcop_b : Nat.Coprime (p ^ b) (S_syl : Subgroup H).index :=
      (hp.coprime_iff_not_dvd.mpr S_syl.not_dvd_index).pow_left b
    have h1 : p ^ a ∣ p ^ b := hcop_a.dvd_of_dvd_mul_left (by rw [← hb, ← hlagS, ha]; exact dvd_mul_right _ _)
    have h2 : p ^ b ∣ p ^ a := hcop_b.dvd_of_dvd_mul_right (by rw [← ha, hlagS, hb]; exact dvd_mul_left _ _)
    rw [ha, hb]
    exact Nat.dvd_antisymm h1 h2
  have hS_ne : S ≠ ⊥ := fun hbot => hQbar_ne (Subgroup.eq_bot_of_card_eq _ (by
    rw [← hS_card, hbot, Subgroup.card_bot]))
  -- `π` restricts to an isomorphism `eS : S ≃* Qbar`.
  let φS : S →* Qbar :=
    { toFun := fun s => ⟨π s.1, hS_le_H s.2⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun s₁ s₂ => Subtype.ext (map_mul π s₁.1 s₂.1) }
  have hφS_inj : Function.Injective φS := by
    rw [injective_iff_map_eq_one']
    intro s
    constructor
    · intro h
      have hsM : s.1 ∈ M := (QuotientGroup.eq_one_iff s.1).mp (congrArg Subtype.val h)
      exact Subtype.ext (Subgroup.mem_bot.mp (hS_inf_M ▸ ⟨s.2, hsM⟩))
    · intro h; rw [h, map_one]
  let : Fintype S := Fintype.ofFinite S
  let : Fintype Qbar := Fintype.ofFinite Qbar
  let eS : S ≃* Qbar := MulEquiv.ofBijective φS
    ((Fintype.bijective_iff_injective_and_card φS).mpr ⟨hφS_inj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hS_card]⟩)
  -- Every `h ∈ H` factors as `s * m` with `s ∈ S` and `m ∈ M`.
  have hH_factor : ∀ h ∈ H, ∃ s ∈ S, ∃ m ∈ M, h = s * m := by
    intro h hh
    obtain ⟨s, hs⟩ := eS.surjective ⟨π h, hh⟩
    have hπs : π s.1 = π h := congrArg Subtype.val hs
    have hm : s.1⁻¹ * h ∈ M :=
      (QuotientGroup.eq_one_iff _).mp (by change π (s.1⁻¹ * h) = 1; rw [map_mul, map_inv, hπs, inv_mul_cancel])
    exact ⟨s.1, s.2, s.1⁻¹ * h, hm, by group⟩
  -- For every `q̄ ∈ N(Qbar)`, there exists `y ∈ N(S)` with `π y = q̄`.
  have hlift_norm : ∀ qbar ∈ Subgroup.normalizer (Qbar : Set (G ⧸ M)),
      ∃ y ∈ Subgroup.normalizer (S : Set G), π y = qbar := by
    intro qbar hqbar
    obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective M qbar
    have hnH : ∀ x ∈ H, n * x * n⁻¹ ∈ H := fun x hx => by
      change π (n * x * n⁻¹) ∈ Qbar
      rw [map_mul, map_mul, map_inv]
      exact (Subgroup.mem_normalizer_iff.mp hqbar (π x)).mp hx
    -- `T := (n S n⁻¹).subgroupOf H` is a Sylow `p`-subgroup of `H`, hence conjugate in `H` to `S_syl`.
    let T_G : Subgroup G := S.map (MulAut.conj n).toMonoidHom
    have hT_le_H : T_G ≤ H := by
      rintro _ ⟨s, hs, rfl⟩
      exact hnH s (hS_le_H hs)
    let T_H : Subgroup H := T_G.subgroupOf H
    have hT_p : IsPGroup p T_H := by
      have h1 : IsPGroup p T_G := hS_p.map (MulAut.conj n).toMonoidHom
      exact IsPGroup.of_injective h1 (Subgroup.subgroupOfEquivOfLe hT_le_H).toMonoidHom
        (Subgroup.subgroupOfEquivOfLe hT_le_H).injective
    obtain ⟨T_syl, hT_le_syl⟩ := hT_p.exists_le_sylow
    have hT_eq_syl : T_H = T_syl.1 := by
      refine Subgroup.eq_of_le_of_card_ge hT_le_syl ?_
      have hcardT : Nat.card T_H = Nat.card S := by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hT_le_H).toEquiv]
        exact (Nat.card_congr (Subgroup.equivMapOfInjective S (MulAut.conj n).toMonoidHom
          (MulAut.conj n).injective).toEquiv).symm
      have hcardS_syl : Nat.card (S_syl : Subgroup H) = Nat.card S :=
        Nat.card_congr (Subgroup.equivMapOfInjective S_syl.1 H.subtype H.subtype_injective).toEquiv
      have hcard_syl_eq : Nat.card (T_syl : Subgroup H) = Nat.card (S_syl : Subgroup H) := by
        obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H S_syl T_syl
        rw [← hh]
        exact Nat.card_congr (Subgroup.equivMapOfInjective S_syl.1 (MulAut.conj h).toMonoidHom
          (MulAut.conj h).injective).toEquiv.symm
      omega
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H T_syl S_syl
    have hhn_norm : (h : G) * n ∈ Subgroup.normalizer (S : Set G) := by
      rw [Subgroup.mem_normalizer_iff]
      intro z
      have hconj_eq : ∀ x : G, x ∈ S ↔ (h : G) * (n * x * n⁻¹) * (h : G)⁻¹ ∈ S := by
        intro x
        constructor
        · intro hx
          have hxT : (⟨n * x * n⁻¹, hnH x (hS_le_H hx)⟩ : H) ∈ T_syl.1 := by
            rw [← hT_eq_syl]
            exact ⟨x, hx, rfl⟩
          have hmemS : h * ⟨n * x * n⁻¹, hnH x (hS_le_H hx)⟩ * h⁻¹ ∈ S_syl.1 := by
            rw [← hh]
            exact ⟨⟨n * x * n⁻¹, hnH x (hS_le_H hx)⟩, hxT, rfl⟩
          exact ⟨_, hmemS, by simp [mul_assoc]⟩
        · intro hx
          rcases hx with ⟨y, hyS_syl, hyEq⟩
          have hyT : h⁻¹ * y * h ∈ T_syl.1 := by
            rw [← hh] at hyS_syl
            rcases hyS_syl with ⟨t, ht, hteq⟩
            have hteq' : h * t * h⁻¹ = y := hteq
            have : h⁻¹ * y * h = t := by rw [← hteq']; group
            rwa [this]
          rw [← hT_eq_syl] at hyT
          rcases hyT with ⟨s, hs, hsEq⟩
          have hval : (h : G)⁻¹ * (y : G) * (h : G) = n * s * n⁻¹ := by
            simpa [mul_assoc] using hsEq.symm
          have hxs : x = s := by
            have h1 : (h : G) * (n * x * n⁻¹) * (h : G)⁻¹ = (y : G) := hyEq.symm
            have h2 : n * x * n⁻¹ = (h : G)⁻¹ * (y : G) * (h : G) := by rw [← h1]; group
            rw [hval] at h2
            calc x = n⁻¹ * (n * x * n⁻¹) * n := by group
              _ = n⁻¹ * (n * s * n⁻¹) * n := by rw [h2]
              _ = s := by group
          rwa [hxs]
      simpa [mul_assoc] using hconj_eq z
    obtain ⟨s, hsS, m, hmM, hhm⟩ := hH_factor h.1 h.2
    have hy_norm : m * n ∈ Subgroup.normalizer (S : Set G) := by
      have h1 : s⁻¹ * ((h : G) * n) = m * n := by rw [hhm]; group
      rw [← h1]
      exact (Subgroup.normalizer (S : Set G)).mul_mem
        ((Subgroup.normalizer (S : Set G)).inv_mem (Subgroup.le_normalizer hsS)) hhn_norm
    refine ⟨m * n, hy_norm, ?_⟩
    have hm1 : π m = 1 := (QuotientGroup.eq_one_iff m).mpr hmM
    rw [map_mul, hm1, one_mul]
  -- Hence `Qbar.normalizerMonoidHom.range ≤ S.normalizerMonoidHom.range.map (MulAut.congr eS)`.
  have hrange_le : Qbar.normalizerMonoidHom.range ≤
      S.normalizerMonoidHom.range.map (MulAut.congr eS).toMonoidHom := by
    rintro _ ⟨⟨qbar, hqbar⟩, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hlift_norm qbar hqbar
    refine ⟨S.normalizerMonoidHom ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
    apply MulEquiv.ext
    intro q
    obtain ⟨s, rfl⟩ := eS.surjective q
    apply Subtype.ext
    simp only [MulEquiv.coe_toMonoidHom, MulAut.congr_apply, MulEquiv.trans_apply,
      MulEquiv.symm_apply_apply]
    change π (y * s.1 * y⁻¹) = π y * π s.1 * (π y)⁻¹
    rw [map_mul, map_mul, map_inv]
  exact ((hFrob S hS_p hS_ne).map (MulAut.congr eS).toMonoidHom).to_le hrange_le

private theorem frobHyp_quotient_of_normal_pGroup {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] (hFrob : FrobHyp p G) (Q : Subgroup G) [Q.Normal] (hQp : IsPGroup p Q) :
    FrobHyp p (G ⧸ Q) := by
  intro Rbar hRbar hRbar_ne
  let π := QuotientGroup.mk' Q
  let R : Subgroup G := Rbar.comap π
  have hQ_le_R : Q ≤ R := fun q hq => by
    change π q ∈ Rbar
    have h1 : π q = 1 := (QuotientGroup.eq_one_iff q).mpr hq
    rw [h1]
    exact Rbar.one_mem
  have hR_p : IsPGroup p R := by
    obtain ⟨a, ha⟩ := hQp.exists_card_eq
    obtain ⟨b, hb⟩ := hRbar.exists_card_eq
    let πR : R →* Rbar :=
      { toFun := fun x => ⟨π x.1, x.2⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun x y => Subtype.ext (map_mul π x.1 y.1) }
    have hsurj : Function.Surjective πR := by
      rintro ⟨r, hr⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Q r
      exact ⟨⟨g, hr⟩, rfl⟩
    have hker_card : Nat.card πR.ker = Nat.card Q := by
      let eK : πR.ker ≃* Q :=
        { toFun := fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff x.1.1).mp (congrArg Subtype.val x.2)⟩
          invFun := fun q => ⟨⟨q.1, hQ_le_R q.2⟩, Subtype.ext ((QuotientGroup.eq_one_iff q.1).mpr q.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      exact Nat.card_congr eK.toEquiv
    have hlag := Subgroup.card_mul_index πR.ker
    rw [hker_card, Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πR hsurj).toEquiv, ha, hb,
      ← pow_add] at hlag
    exact IsPGroup.of_card hlag.symm
  have hR_ne : R ≠ ⊥ := fun hbot => hRbar_ne (by
    rw [eq_bot_iff]
    intro rbar hrbar
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Q rbar
    have hg : g ∈ R := hrbar
    rw [hbot, Subgroup.mem_bot] at hg
    rw [hg, map_one]; rfl)
  -- Define `ψ : N_G(R) →* Rbar.normalizerMonoidHom.range` with `ker R.normalizerMonoidHom ≤ ker ψ`
  -- and surjective onto `Rbar.normalizerMonoidHom.range`.
  have hnorm_mem : ∀ n : Subgroup.normalizer (R : Set G),
      π n.1 ∈ Subgroup.normalizer (Rbar : Set (G ⧸ Q)) := fun ⟨n, hn⟩ => by
    rw [Subgroup.mem_normalizer_iff]
    intro rbar
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Q rbar
    change g ∈ R ↔ π n * π g * (π n)⁻¹ ∈ Rbar
    rw [← map_inv, ← map_mul, ← map_mul]
    exact Subgroup.mem_normalizer_iff.mp hn g
  let ψ : Subgroup.normalizer (R : Set G) →* Rbar.normalizerMonoidHom.range :=
    { toFun := fun n => ⟨Rbar.normalizerMonoidHom ⟨π n.1, hnorm_mem n⟩, ⟨⟨π n.1, hnorm_mem n⟩, rfl⟩⟩
      map_one' := Subtype.ext (by
        apply MulEquiv.ext; intro r
        apply Subtype.ext
        change π 1 * r.1 * (π 1)⁻¹ = r.1
        simp)
      map_mul' := fun n₁ n₂ => Subtype.ext (by
        apply MulEquiv.ext; intro r
        apply Subtype.ext
        change π (n₁.1 * n₂.1) * r.1 * (π (n₁.1 * n₂.1))⁻¹ =
          π n₁.1 * (π n₂.1 * r.1 * (π n₂.1)⁻¹) * (π n₁.1)⁻¹
        rw [map_mul]; group) }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨_, ⟨⟨x, hx⟩, rfl⟩⟩
    obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective Q x
    have hn : n ∈ Subgroup.normalizer (R : Set G) := by
      rw [Subgroup.mem_normalizer_iff]
      intro g
      change g ∈ R ↔ π (n * g * n⁻¹) ∈ Rbar
      rw [map_mul, map_mul, map_inv]
      exact Subgroup.mem_normalizer_iff.mp hx (π g)
    exact ⟨⟨n, hn⟩, rfl⟩
  have hker_le : R.normalizerMonoidHom.ker ≤ ψ.ker := by
    intro n hn
    apply Subtype.ext
    apply MulEquiv.ext
    intro rbar
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective Q rbar.1
    have hgR : g ∈ R := by change π g ∈ Rbar; rw [hg]; exact rbar.2
    have hcomm := congrArg (fun f : MulAut R => (f ⟨g, hgR⟩ : G)) hn
    change n.1 * g * n.1⁻¹ = g at hcomm
    apply Subtype.ext
    change π n.1 * rbar.1 * (π n.1)⁻¹ = rbar.1
    rw [← hg, ← map_inv, ← map_mul, ← map_mul, hcomm]
  let liftHom : R.normalizerMonoidHom.range →* Rbar.normalizerMonoidHom.range :=
    (QuotientGroup.lift R.normalizerMonoidHom.ker ψ hker_le).comp
      (QuotientGroup.quotientKerEquivRange R.normalizerMonoidHom).symm.toMonoidHom
  have hlift_surj : Function.Surjective liftHom := by
    intro y
    obtain ⟨n, rfl⟩ := hψ_surj y
    refine ⟨⟨R.normalizerMonoidHom n, ⟨n, rfl⟩⟩, ?_⟩
    change QuotientGroup.lift _ ψ hker_le
      ((QuotientGroup.quotientKerEquivRange R.normalizerMonoidHom).symm
        (QuotientGroup.quotientKerEquivRange R.normalizerMonoidHom (QuotientGroup.mk n))) = ψ n
    rw [(QuotientGroup.quotientKerEquivRange R.normalizerMonoidHom).symm_apply_apply]
    rfl
  exact IsPGroup.of_surjective (hFrob R hR_p hR_ne) liftHom hlift_surj

private theorem commutator_lt_top_of_isPGroup_nontrivial {p : ℕ} [Fact p.Prime] {P : Type*}
    [Group P] [Finite P] (hP : IsPGroup p P) [Nontrivial P] :
    commutator P < ⊤ := by
  have : Group.IsNilpotent P := hP.isNilpotent
  refine lt_of_le_of_ne le_top fun htop => ?_
  have hstep : ∀ n : ℕ, (⊤ : Subgroup P).lowerCentralSeries n = ⊤ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ, ih]
      exact htop
  obtain ⟨k, hk⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent P)
  rw [hstep k] at hk
  obtain ⟨x, y, hxy⟩ := exists_pair_ne P
  have hx : x = 1 := Subgroup.mem_bot.mp (hk ▸ Subgroup.mem_top x)
  have hy : y = 1 := Subgroup.mem_bot.mp (hk ▸ Subgroup.mem_top y)
  exact hxy (hx.trans hy.symm)

private theorem exists_normal_complement_of_forall_normalizer_isPGroup_aux
    {p : ℕ} [Fact p.Prime] :
    ∀ n : ℕ, ∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ n → FrobHyp p G →
      ∃ (K : Subgroup G) (_ : K.Normal), IsPGroup p (G ⧸ K) ∧ ¬ p ∣ Nat.card K := by
  have hp : p.Prime := Fact.out
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard hFrob
    -- Base case 1: `G` is already a `p`-group (`K = ⊥`).
    by_cases hGp : IsPGroup p G
    · refine ⟨⊥, inferInstance, ?_, ?_⟩
      · exact IsPGroup.of_surjective hGp (QuotientGroup.mk' ⊥) (QuotientGroup.mk'_surjective ⊥)
      · rw [Subgroup.card_bot]; exact hp.not_dvd_one
    -- Base case 2: `¬ p ∣ Nat.card G` (`K = ⊤`).
    by_cases hGnotp : ¬ p ∣ Nat.card G
    · refine ⟨⊤, inferInstance, ?_, ?_⟩
      · refine IsPGroup.of_card (n := 0) ?_
        rw [← Subgroup.index_eq_card, Subgroup.index_top, pow_zero]
      · rwa [Subgroup.card_top]
    push Not at hGnotp
    -- Step 1: If there exists a nontrivial normal `p'`-subgroup `M ⊴ G`, induct on `G ⧸ M`.
    by_cases hOp' : ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧ ¬ p ∣ Nat.card M
    · obtain ⟨M, hMnorm, hMne, hMp'⟩ := hOp'
      have hMgt1 : 1 < Nat.card M := by
        have hpos : 0 < Nat.card M := Nat.card_pos
        have hne1 : Nat.card M ≠ 1 := fun h1 => hMne (Subgroup.eq_bot_of_card_eq M h1)
        omega
      have hQlt : Nat.card (G ⧸ M) < n := by
        have hlag := Subgroup.card_mul_index M
        rw [Subgroup.index_eq_card] at hlag
        have hposQ : 0 < Nat.card (G ⧸ M) := Nat.card_pos
        nlinarith
      obtain ⟨Kbar, hKbar_norm, hKbar_p, hKbar_p'⟩ :=
        ih (Nat.card (G ⧸ M)) hQlt (G ⧸ M) le_rfl (frobHyp_quotient_of_coprime hFrob M hMp')
      let K : Subgroup G := Kbar.comap (QuotientGroup.mk' M)
      have hK_norm : K.Normal := inferInstance
      have hQiso : (G ⧸ K) ≃* (G ⧸ M) ⧸ Kbar := by
        let f : G →* (G ⧸ M) ⧸ Kbar := (QuotientGroup.mk' Kbar).comp (QuotientGroup.mk' M)
        have hsurj : Function.Surjective f :=
          (QuotientGroup.mk'_surjective Kbar).comp (QuotientGroup.mk'_surjective M)
        have hker : f.ker = K := by
          ext g
          simp [f, K, MonoidHom.mem_ker, Subgroup.mem_comap, QuotientGroup.eq_one_iff]
        exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective f hsurj)
      have hK_p : IsPGroup p (G ⧸ K) := IsPGroup.of_injective hKbar_p hQiso.toMonoidHom hQiso.injective
      have hK_card : Nat.card K = Nat.card M * Nat.card Kbar := by
        let πK : K →* Kbar :=
          { toFun := fun x => ⟨QuotientGroup.mk' M x.1, x.2⟩
            map_one' := Subtype.ext (map_one _)
            map_mul' := fun x y => Subtype.ext (map_mul _ _ _) }
        have hsurj : Function.Surjective πK := by
          rintro ⟨q, hq⟩
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M q
          exact ⟨⟨g, hq⟩, rfl⟩
        have hker_card : Nat.card πK.ker = Nat.card M := by
          have hMleK : M ≤ K := fun m hm => by
            change QuotientGroup.mk' M m ∈ Kbar
            have h1 : QuotientGroup.mk' M m = 1 := (QuotientGroup.eq_one_iff m).mpr hm
            rw [h1]; exact Kbar.one_mem
          let eK : πK.ker ≃* M :=
            { toFun := fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff x.1.1).mp (congrArg Subtype.val x.2)⟩
              invFun := fun m => ⟨⟨m.1, hMleK m.2⟩, Subtype.ext ((QuotientGroup.eq_one_iff m.1).mpr m.2)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_mul' := fun _ _ => rfl }
          exact Nat.card_congr eK.toEquiv
        have hlag := Subgroup.card_mul_index πK.ker
        rw [hker_card, Subgroup.index_eq_card,
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πK hsurj).toEquiv] at hlag
        exact hlag.symm
      have hKp' : ¬ p ∣ Nat.card K := by
        rw [hK_card]
        intro hd
        rcases hp.dvd_mul.mp hd with h1 | h2
        · exact hMp' h1
        · exact hKbar_p' h2
      exact ⟨K, hK_norm, hK_p, hKp'⟩
    -- Step 2: If there exists a nontrivial normal `p`-subgroup `Q ⊴ G`, reduce via `C_G(Q)` or `G ⧸ Q`.
    by_cases hOp : ∃ Q : Subgroup G, Q.Normal ∧ Q ≠ ⊥ ∧ IsPGroup p Q
    · obtain ⟨Q, hQnorm, hQne, hQp⟩ := hOp
      have hQnorm_top : Subgroup.normalizer (Q : Set G) = ⊤ := Subgroup.normalizer_eq_top_iff.mpr hQnorm
      let C : Subgroup G := Subgroup.centralizer (Q : Set G)
      have hC_norm : C.Normal := by
        have heq : C = Q.normalizerMonoidHom.ker.map (Subgroup.normalizer (Q : Set G)).subtype := by
          rw [Subgroup.normalizerMonoidHom_ker]
          ext g
          simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
          exact ⟨fun hg => ⟨⟨g, hQnorm_top.symm ▸ Subgroup.mem_top g⟩, hg, rfl⟩,
            fun ⟨_, hx, hEq⟩ => hEq ▸ hx⟩
        rw [heq]
        constructor
        rintro _ ⟨x, hx, rfl⟩ g
        have hg_mem : g ∈ Subgroup.normalizer (Q : Set G) := hQnorm_top.symm ▸ Subgroup.mem_top g
        have hconj : ⟨g, hg_mem⟩ * x * ⟨g, hg_mem⟩⁻¹ ∈ Q.normalizerMonoidHom.ker :=
          (inferInstance : Q.normalizerMonoidHom.ker.Normal).conj_mem x hx ⟨g, hg_mem⟩
        exact ⟨⟨g, hg_mem⟩ * x * ⟨g, hg_mem⟩⁻¹, hconj, rfl⟩
      have hGC_p : IsPGroup p (G ⧸ C) := by
        have hrange_p := hFrob Q hQp hQne
        let e1 : Subgroup.normalizer (Q : Set G) ≃* G :=
          (MulEquiv.subgroupCongr hQnorm_top).trans Subgroup.topEquiv
        let φ : G →* Q.normalizerMonoidHom.range :=
          Q.normalizerMonoidHom.rangeRestrict.comp e1.symm.toMonoidHom
        have hsurj : Function.Surjective φ :=
          (MonoidHom.rangeRestrict_surjective _).comp e1.symm.surjective
        have hker : φ.ker = C := by
          ext g
          rw [MonoidHom.mem_ker]
          change (⟨Q.normalizerMonoidHom (e1.symm g), ⟨e1.symm g, rfl⟩⟩ :
            Q.normalizerMonoidHom.range) = 1 ↔ g ∈ C
          rw [Subtype.ext_iff]
          change Q.normalizerMonoidHom (e1.symm g) = 1 ↔ g ∈ C
          rw [← MonoidHom.mem_ker, Subgroup.normalizerMonoidHom_ker, Subgroup.mem_subgroupOf]
          rfl
        let e2 : (G ⧸ C) ≃* Q.normalizerMonoidHom.range :=
          (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
        exact IsPGroup.of_injective hrange_p e2.toMonoidHom e2.injective
      by_cases hCtop : C = ⊤
      · -- Central case: `Q ≤ center G`; induct on `G ⧸ Q` and split via Schur–Zassenhaus.
        have hQcent : Q ≤ Subgroup.center G := fun q hq => by
          rw [Subgroup.mem_center_iff]
          intro g
          have hgC : g ∈ C := hCtop.symm ▸ Subgroup.mem_top g
          exact (Subgroup.mem_centralizer_iff.mp hgC q hq).symm
        have hQgt1 : 1 < Nat.card Q := by
          have hpos : 0 < Nat.card Q := Nat.card_pos
          have hne1 : Nat.card Q ≠ 1 := fun h1 => hQne (Subgroup.eq_bot_of_card_eq Q h1)
          omega
        have hQlt : Nat.card (G ⧸ Q) < n := by
          have hlag := Subgroup.card_mul_index Q
          rw [Subgroup.index_eq_card] at hlag
          have hposQ : 0 < Nat.card (G ⧸ Q) := Nat.card_pos
          nlinarith
        obtain ⟨Kbar, hKbar_norm, hKbar_p, hKbar_p'⟩ :=
          ih (Nat.card (G ⧸ Q)) hQlt (G ⧸ Q) le_rfl
            (frobHyp_quotient_of_normal_pGroup hFrob Q hQp)
        let H : Subgroup G := Kbar.comap (QuotientGroup.mk' Q)
        have hH_norm : H.Normal := inferInstance
        have hQ_le_H : Q ≤ H := fun q hq => by
          change QuotientGroup.mk' Q q ∈ Kbar
          have h1 : QuotientGroup.mk' Q q = 1 := (QuotientGroup.eq_one_iff q).mpr hq
          rw [h1]; exact Kbar.one_mem
        let Q_H : Subgroup H := Q.subgroupOf H
        have hQH_norm : Q_H.Normal := inferInstance
        have hQH_card : Nat.card Q_H = Nat.card Q :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ_le_H).toEquiv
        have hQH_idx : Q_H.index = Nat.card Kbar := by
          let πH : H →* Kbar :=
            { toFun := fun x => ⟨QuotientGroup.mk' Q x.1, x.2⟩
              map_one' := Subtype.ext (map_one _)
              map_mul' := fun x y => Subtype.ext (map_mul _ _ _) }
          have hsurj : Function.Surjective πH := by
            rintro ⟨q, hq⟩
            obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Q q
            exact ⟨⟨g, hq⟩, rfl⟩
          have hker : πH.ker = Q_H := by
            ext ⟨x, hx⟩
            simp [πH, Q_H, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff,
              QuotientGroup.eq_one_iff]
          rw [Subgroup.index_eq_card, ← hker]
          exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πH hsurj).toEquiv
        have hcop_QH : Nat.Coprime (Nat.card Q_H) Q_H.index := by
          obtain ⟨a, ha⟩ := hQp.exists_card_eq
          rw [hQH_card, ha, hQH_idx]
          exact (hp.coprime_iff_not_dvd.mpr hKbar_p').pow_left a
        obtain ⟨K₀, hK₀_comp⟩ := Subgroup.exists_right_complement'_of_coprime hcop_QH
        have hQH_cent : Q_H ≤ Subgroup.center H := fun q hq => by
          rw [Subgroup.mem_center_iff]
          intro h
          exact Subtype.ext (Subgroup.mem_center_iff.mp (hQcent hq) h.1)
        have hK₀_norm : K₀.Normal := by
          constructor
          intro k hk h
          obtain ⟨q, hq, k', hk', hhqk⟩ := Set.mem_mul.mp (hK₀_comp.mul_eq.symm ▸ Set.mem_univ h)
          have hEq : h = q * k' := hhqk.symm
          rw [hEq]
          have hqcomm : q * (k' * k * k'⁻¹) = (k' * k * k'⁻¹) * q :=
            (Subgroup.mem_center_iff.mp (hQH_cent hq) _).symm
          have : q * k' * k * (q * k')⁻¹ = k' * k * k'⁻¹ := by
            calc q * k' * k * (q * k')⁻¹ = q * (k' * k * k'⁻¹) * q⁻¹ := by group
              _ = (k' * k * k'⁻¹) * q * q⁻¹ := by rw [hqcomm]
              _ = k' * k * k'⁻¹ := by group
          rw [this]
          exact K₀.mul_mem (K₀.mul_mem hk' hk) (K₀.inv_mem hk')
        have hK₀_p' : ¬ p ∣ Nat.card K₀ := by
          have hc : Nat.card K₀ = Q_H.index := hK₀_comp.card_right
          rwa [hc, hQH_idx]
        have hHK₀_p : IsPGroup p (H ⧸ K₀) := by
          have e : (H ⧸ K₀) ≃* Q_H := hK₀_comp.QuotientMulEquiv
          exact IsPGroup.of_injective
            (IsPGroup.of_injective hQp (Subgroup.subgroupOfEquivOfLe hQ_le_H).toMonoidHom
              (Subgroup.subgroupOfEquivOfLe hQ_le_H).injective)
            e.toMonoidHom e.injective
        have hK₀_char : K₀.Characteristic := characteristic_of_normal_pComplement hHK₀_p hK₀_p'
        let K : Subgroup G := K₀.map H.subtype
        have hK_norm : K.Normal := normal_map_subtype_of_characteristic hK₀_char
        have hK_p' : ¬ p ∣ Nat.card K := by
          have hc : Nat.card K = Nat.card K₀ :=
            (Nat.card_congr (Subgroup.equivMapOfInjective K₀ H.subtype H.subtype_injective).toEquiv).symm
          rwa [hc]
        have hK_p : IsPGroup p (G ⧸ K) := by
          obtain ⟨a, ha⟩ := hQp.exists_card_eq
          obtain ⟨b, hb⟩ := hKbar_p.exists_card_eq
          have hGH_card : Nat.card (G ⧸ H) = p ^ b := by
            let f : G →* (G ⧸ Q) ⧸ Kbar := (QuotientGroup.mk' Kbar).comp (QuotientGroup.mk' Q)
            have hsurj : Function.Surjective f :=
              (QuotientGroup.mk'_surjective Kbar).comp (QuotientGroup.mk'_surjective Q)
            have hker : f.ker = H := by
              ext g
              simp [f, H, MonoidHom.mem_ker, Subgroup.mem_comap, QuotientGroup.eq_one_iff]
            rw [← hb]
            exact Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
              (QuotientGroup.quotientKerEquivOfSurjective f hsurj)).toEquiv
          have hH_card : Nat.card H = Nat.card Q * Nat.card K := by
            have h1 := Subgroup.card_mul_index Q_H
            rw [hQH_card, hQH_idx] at h1
            have h2 : Nat.card K = Nat.card Kbar := by
              have hc : Nat.card K = Nat.card K₀ :=
                (Nat.card_congr (Subgroup.equivMapOfInjective K₀ H.subtype H.subtype_injective).toEquiv).symm
              have hc2 : Nat.card K₀ = Q_H.index := hK₀_comp.card_right
              rw [hc, hc2, hQH_idx]
            rw [h2]
            exact h1.symm
          have hlagH : Nat.card H * Nat.card (G ⧸ H) = Nat.card G := by
            rw [← Subgroup.index_eq_card]; exact Subgroup.card_mul_index H
          have hlagK : Nat.card K * Nat.card (G ⧸ K) = Nat.card G := by
            rw [← Subgroup.index_eq_card]; exact Subgroup.card_mul_index K
          have hGK_card : Nat.card (G ⧸ K) = p ^ (a + b) := by
            rw [hH_card, ha, hGH_card] at hlagH
            have hmul : Nat.card K * Nat.card (G ⧸ K) = Nat.card K * (p ^ (a + b)) := by
              rw [hlagK, ← hlagH, pow_add]; ring
            exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul
          exact IsPGroup.of_card hGK_card
        exact ⟨K, hK_norm, hK_p, hK_p'⟩
      · -- Proper centralizer case: `C < ⊤`; induct on `C`.
        have hClt : Nat.card C < n := by
          have hlt : Nat.card C < Nat.card G := by
            refine lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card C))
              fun heq => hCtop ?_
            exact Subgroup.eq_top_of_le_card C heq.ge
          omega
        obtain ⟨K₀, hK₀_norm, hK₀_p, hK₀_p'⟩ :=
          ih (Nat.card C) hClt C le_rfl (frobHyp_subgroup hFrob C)
        have hK₀_char : K₀.Characteristic := characteristic_of_normal_pComplement hK₀_p hK₀_p'
        let K : Subgroup G := K₀.map C.subtype
        have hK_norm : K.Normal := normal_map_subtype_of_characteristic hK₀_char
        have hK_p' : ¬ p ∣ Nat.card K := by
          have hc : Nat.card K = Nat.card K₀ :=
            (Nat.card_congr (Subgroup.equivMapOfInjective K₀ C.subtype C.subtype_injective).toEquiv).symm
          rwa [hc]
        have hK_p : IsPGroup p (G ⧸ K) := by
          obtain ⟨a, ha⟩ := hK₀_p.exists_card_eq
          obtain ⟨b, hb⟩ := hGC_p.exists_card_eq
          have hC_card : Nat.card C = Nat.card K * p ^ a := by
            have hlag := Subgroup.card_mul_index K₀
            rw [Subgroup.index_eq_card, ha] at hlag
            have hc : Nat.card K = Nat.card K₀ :=
              (Nat.card_congr (Subgroup.equivMapOfInjective K₀ C.subtype C.subtype_injective).toEquiv).symm
            rw [hc]
            exact hlag.symm
          have hlagC : Nat.card C * Nat.card (G ⧸ C) = Nat.card G := by
            rw [← Subgroup.index_eq_card]; exact Subgroup.card_mul_index C
          have hlagK : Nat.card K * Nat.card (G ⧸ K) = Nat.card G := by
            rw [← Subgroup.index_eq_card]; exact Subgroup.card_mul_index K
          have hGK_card : Nat.card (G ⧸ K) = p ^ (a + b) := by
            rw [hC_card, hb] at hlagC
            have hmul : Nat.card K * Nat.card (G ⧸ K) = Nat.card K * p ^ (a + b) := by
              rw [hlagK, ← hlagC, pow_add]; ring
            exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul
          exact IsPGroup.of_card hGK_card
        exact ⟨K, hK_norm, hK_p, hK_p'⟩
    -- Step 3: Neither `O_{p'}` nor `O_p` is nontrivial; hence every proper normal subgroup is `⊥`!
    exfalso
    have hno_proper_norm : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → N = ⊥ := by
      intro N hNnorm hNne_top
      have hNlt : Nat.card N < n := by
        have hlt : Nat.card N < Nat.card G :=
          lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card N)) fun heq =>
            hNne_top (Subgroup.eq_top_of_le_card N heq.ge)
        omega
      obtain ⟨K₀, hK₀_norm, hK₀_p, hK₀_p'⟩ :=
        ih (Nat.card N) hNlt N le_rfl (frobHyp_subgroup hFrob N)
      have hK₀_char : K₀.Characteristic := characteristic_of_normal_pComplement hK₀_p hK₀_p'
      let M : Subgroup G := K₀.map N.subtype
      have hM_norm : M.Normal := normal_map_subtype_of_characteristic hK₀_char
      have hM_p' : ¬ p ∣ Nat.card M := by
        have hc : Nat.card M = Nat.card K₀ :=
          (Nat.card_congr (Subgroup.equivMapOfInjective K₀ N.subtype N.subtype_injective).toEquiv).symm
        rwa [hc]
      have hM_bot : M = ⊥ := by
        by_contra hMne
        exact hOp' ⟨M, hM_norm, hMne, hM_p'⟩
      have hK₀_bot : K₀ = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        have hmem : (x : G) ∈ M := ⟨x, hx, rfl⟩
        rw [hM_bot, Subgroup.mem_bot] at hmem
        exact Subgroup.mem_bot.mpr (Subtype.ext hmem)
      have hN_p : IsPGroup p N := by
        have e : (N ⧸ K₀) ≃* N :=
          (QuotientGroup.quotientMulEquivOfEq hK₀_bot).trans QuotientGroup.quotientBot
        exact IsPGroup.of_injective hK₀_p e.symm.toMonoidHom e.symm.injective
      by_contra hNne
      exact hOp ⟨N, hNnorm, hNne, hN_p⟩
    -- Step 4: Pick `P : Sylow p G`; prove no extra `G`-fusion in `P`, then transfer to `Abelianization P`!
    let P : Sylow p G := default
    have hP_ne_bot : (P : Subgroup G) ≠ ⊥ := by
      intro hbot
      have hidx : (P : Subgroup G).index = Nat.card G := by
        rw [hbot, Subgroup.index_bot]
      exact P.not_dvd_index (hidx.symm ▸ hGnotp)
    -- Fusion claim by strong induction on `Nat.card P - Nat.card D`.
    have hfusion_aux : ∀ k : ℕ, ∀ (D : Subgroup G) (g : G),
        D ≤ (P : Subgroup G) → D ≠ ⊥ → Nat.card (P : Subgroup G) - Nat.card D ≤ k →
        (∀ x ∈ D, g * x * g⁻¹ ∈ (P : Subgroup G)) →
        ∃ u ∈ (P : Subgroup G), ∀ x ∈ D, g * x * g⁻¹ = u * x * u⁻¹ := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ihk =>
        intro D g hDP hDne hk_le hconjP
        let D₁ : Subgroup G := D.map (MulAut.conj g).toMonoidHom
        have hD₁_le_P : D₁ ≤ (P : Subgroup G) := by
          rintro _ ⟨x, hx, rfl⟩; exact hconjP x hx
        have hD₁_card : Nat.card D₁ = Nat.card D :=
          (Nat.card_congr (Subgroup.equivMapOfInjective D (MulAut.conj g).toMonoidHom
            (MulAut.conj g).injective).toEquiv).symm
        have hD₁_p : IsPGroup p D₁ := P.2.to_le hD₁_le_P
        have hD₁_ne : D₁ ≠ ⊥ := fun hbot => hDne (Subgroup.eq_bot_of_card_eq _ (by
          rw [← hD₁_card, hbot, Subgroup.card_bot]))
        let N : Subgroup G := Subgroup.normalizer (D₁ : Set G)
        have hN_ne_top : N ≠ ⊤ := fun htop =>
          hOp ⟨D₁, Subgroup.normalizer_eq_top_iff.mp htop, hD₁_ne, hD₁_p⟩
        have hN_lt : Nat.card N < n := by
          have hlt : Nat.card N < Nat.card G :=
            lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card N)) fun heq =>
              hN_ne_top (Subgroup.eq_top_of_le_card N heq.ge)
          omega
        obtain ⟨K₁, hK₁_norm, hK₁_p, hK₁_p'⟩ :=
          ih (Nat.card N) hN_lt N le_rfl (frobHyp_subgroup hFrob N)
        -- Every `k₁ ∈ K₁` centralizes `D₁` (since `K₁` is a `p'`-group and `N / C_G(D₁)` is a `p`-group)!
        have hK₁_cent : ∀ y ∈ K₁, ∀ z ∈ D₁, (y : G) * z * (y : G)⁻¹ = z := by
          have hD₁_range_p : IsPGroup p D₁.normalizerMonoidHom.range := hFrob D₁ hD₁_p hD₁_ne
          have hK₁_ker : K₁ ≤ D₁.normalizerMonoidHom.ker := by
            intro y hy
            rw [MonoidHom.mem_ker]
            have hord1 : orderOf (D₁.normalizerMonoidHom y) ∣ Nat.card K₁ := by
              have h1 := orderOf_map_dvd D₁.normalizerMonoidHom y
              have h2 : orderOf y ∣ Nat.card K₁ := by
                have h : orderOf (⟨y, hy⟩ : K₁) ∣ Nat.card K₁ := orderOf_dvd_natCard (⟨y, hy⟩ : K₁)
                rwa [← Subgroup.orderOf_coe] at h
              exact h1.trans h2
            obtain ⟨r, hr⟩ := hD₁_range_p.exists_card_eq
            have hord2 : orderOf (D₁.normalizerMonoidHom y) ∣ p ^ r := by
              have h : orderOf (⟨D₁.normalizerMonoidHom y, ⟨y, rfl⟩⟩ :
                  D₁.normalizerMonoidHom.range) ∣ Nat.card D₁.normalizerMonoidHom.range :=
                orderOf_dvd_natCard (⟨D₁.normalizerMonoidHom y, ⟨y, rfl⟩⟩ :
                  D₁.normalizerMonoidHom.range)
              rwa [← Subgroup.orderOf_coe, hr] at h
            have hcop : Nat.Coprime (Nat.card K₁) (p ^ r) :=
              ((hp.coprime_iff_not_dvd.mpr hK₁_p').symm).pow_right r
            exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
              (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord1 hord2))
          intro y hy z hz
          have h1 := congrArg (fun f : MulAut D₁ => (f ⟨z, hz⟩ : G)) (hK₁_ker hy)
          exact h1
        by_cases hDP_eq : D = (P : Subgroup G)
        · -- Base case `D = P`: `D₁ = P`, so `g ∈ N = P * K₁`!
          have hD₁_eq_P : D₁ = (P : Subgroup G) :=
            Subgroup.eq_of_le_of_card_ge hD₁_le_P (by rw [hD₁_card, hDP_eq])
          have hgN : g ∈ N := by
            show g ∈ Subgroup.normalizer (D₁ : Set G)
            rw [hD₁_eq_P, Subgroup.mem_normalizer_iff]
            intro x
            constructor
            · intro hx; exact hconjP x (hDP_eq.symm ▸ hx)
            · intro hx
              have hmem : g * x * g⁻¹ ∈ D₁ := hD₁_eq_P.symm ▸ hx
              rcases hmem with ⟨y, hyD, hyEq⟩
              have hxy : x = y := by
                have : g * y * g⁻¹ = g * x * g⁻¹ := hyEq
                calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
                  _ = g⁻¹ * (g * y * g⁻¹) * g := by rw [← this]
                  _ = y := by group
              rw [hxy]; exact hDP hyD
          have hP_le_N : (P : Subgroup G) ≤ N := by
            show (P : Subgroup G) ≤ Subgroup.normalizer (D₁ : Set G)
            rw [hD₁_eq_P]; exact Subgroup.le_normalizer
          let P_N : Subgroup N := (P : Subgroup G).subgroupOf N
          have hP_N_p : IsPGroup p P_N :=
            IsPGroup.of_injective P.2 (Subgroup.subgroupOfEquivOfLe hP_le_N).toMonoidHom
              (Subgroup.subgroupOfEquivOfLe hP_le_N).injective
          obtain ⟨S_N, hPN_le_SN⟩ := hP_N_p.exists_le_sylow
          have hPN_eq_SN : P_N = S_N.1 := by
            refine Subgroup.eq_of_le_of_card_ge hPN_le_SN ?_
            have hS_p : IsPGroup p (S_N.1.map N.subtype) := S_N.2.map N.subtype
            obtain ⟨Q_syl, hS_le_Q⟩ := hS_p.exists_le_sylow
            have hcard_Q : Nat.card (Q_syl : Subgroup G) = Nat.card (P : Subgroup G) := by
              obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G P Q_syl
              rw [← ha]
              exact (Nat.card_congr (Subgroup.equivMapOfInjective P.1 (MulAut.conj a).toMonoidHom
                (MulAut.conj a).injective).toEquiv).symm
            have hle1 : Nat.card (S_N : Subgroup N) ≤ Nat.card (Q_syl : Subgroup G) := by
              rw [Nat.card_congr (Subgroup.equivMapOfInjective S_N.1 N.subtype N.subtype_injective).toEquiv]
              exact Subgroup.card_le_of_le hS_le_Q
            have hcard_PN : Nat.card P_N = Nat.card (P : Subgroup G) :=
              Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP_le_N).toEquiv
            omega
          have hcomp : K₁.IsComplement' (S_N : Subgroup N) :=
            isComplement'_of_normal_pComplement hK₁_p hK₁_p' S_N
          obtain ⟨y, hyK₁, u, huS, hgu⟩ :=
            Set.mem_mul.mp (hcomp.mul_eq.symm ▸ Set.mem_univ (⟨g, hgN⟩ : N))
          have huP : (u : G) ∈ (P : Subgroup G) := by
            have : u ∈ P_N := hPN_eq_SN.symm ▸ huS
            exact this
          refine ⟨(u : G), huP, fun x hx => ?_⟩
          have hg_eq : g = (y : G) * (u : G) := (congrArg Subtype.val hgu).symm
          have hux : (u : G) * x * (u : G)⁻¹ ∈ D₁ := by
            rw [hD₁_eq_P]
            exact P.1.mul_mem (P.1.mul_mem huP (hDP hx)) (P.1.inv_mem huP)
          calc g * x * g⁻¹ = (y : G) * ((u : G) * x * (u : G)⁻¹) * (y : G)⁻¹ := by rw [hg_eq]; group
            _ = (u : G) * x * (u : G)⁻¹ := hK₁_cent y hyK₁ _ hux
        · -- Inductive step `D < P`: grow to `Q₁ = N_P(D)` and `Q₂ = N_P(D₁)` via normalizer condition!
          have : Group.IsNilpotent (P : Subgroup G) := P.2.isNilpotent
          have hnc : NormalizerCondition (P : Subgroup G) := Group.normalizerCondition_of_isNilpotent
          have hD_lt_P : D.subgroupOf (P : Subgroup G) < ⊤ := by
            refine lt_of_le_of_ne le_top fun htop => hDP_eq (le_antisymm hDP fun x hx => ?_)
            have hmem : (⟨x, hx⟩ : (P : Subgroup G)) ∈ D.subgroupOf (P : Subgroup G) :=
              htop.symm ▸ Subgroup.mem_top _
            exact hmem
          have hD₁_lt_P : D₁.subgroupOf (P : Subgroup G) < ⊤ := by
            refine lt_of_le_of_ne le_top fun htop => hDP_eq ?_
            have hD₁_eq_P : D₁ = (P : Subgroup G) := le_antisymm hD₁_le_P fun x hx => by
              have hmem : (⟨x, hx⟩ : (P : Subgroup G)) ∈ D₁.subgroupOf (P : Subgroup G) :=
                htop.symm ▸ Subgroup.mem_top _
              exact hmem
            exact Subgroup.eq_of_le_of_card_ge hDP (by rw [← hD₁_card, hD₁_eq_P])
          have hQ₁_gt := hnc (D.subgroupOf (P : Subgroup G)) hD_lt_P
          have hQ₂_gt := hnc (D₁.subgroupOf (P : Subgroup G)) hD₁_lt_P
          let Q₁ : Subgroup G :=
            (Subgroup.normalizer (D.subgroupOf (P : Subgroup G) : Set (P : Subgroup G))).map
              (P : Subgroup G).subtype
          let Q₂ : Subgroup G :=
            (Subgroup.normalizer (D₁.subgroupOf (P : Subgroup G) : Set (P : Subgroup G))).map
              (P : Subgroup G).subtype
          have hQ₁_le_P : Q₁ ≤ (P : Subgroup G) := by rintro _ ⟨x, _, rfl⟩; exact x.2
          have hQ₂_le_P : Q₂ ≤ (P : Subgroup G) := by rintro _ ⟨x, _, rfl⟩; exact x.2
          have hD_lt_Q₁ : D < Q₁ := by
            have hle : D ≤ Q₁ := fun x hx =>
              ⟨⟨x, hDP hx⟩, Subgroup.le_normalizer (show (⟨x, hDP hx⟩ : P) ∈ D.subgroupOf P from hx), rfl⟩
            refine lt_of_le_of_ne hle fun hEq => hQ₁_gt.ne' ?_
            ext ⟨x, hx⟩
            constructor
            · intro hxn
              have : x ∈ D := hEq.symm ▸ ⟨⟨x, hx⟩, hxn, rfl⟩
              exact this
            · exact fun h => Subgroup.le_normalizer h
          have hD₁_lt_Q₂ : D₁ < Q₂ := by
            have hle : D₁ ≤ Q₂ := fun x hx =>
              ⟨⟨x, hD₁_le_P hx⟩, Subgroup.le_normalizer (show (⟨x, hD₁_le_P hx⟩ : P) ∈ D₁.subgroupOf P from hx), rfl⟩
            refine lt_of_le_of_ne hle fun hEq => hQ₂_gt.ne' ?_
            ext ⟨x, hx⟩
            constructor
            · intro hxn
              have : x ∈ D₁ := hEq.symm ▸ ⟨⟨x, hx⟩, hxn, rfl⟩
              exact this
            · exact fun h => Subgroup.le_normalizer h
          have hQ₁_card_gt : Nat.card D < Nat.card Q₁ :=
            lt_of_le_of_ne (Subgroup.card_le_of_le hD_lt_Q₁.le) fun heq =>
              hD_lt_Q₁.ne (Subgroup.eq_of_le_of_card_ge hD_lt_Q₁.le heq.ge)
          have hQ₂_card_gt : Nat.card D < Nat.card Q₂ := by
            rw [← hD₁_card]
            exact lt_of_le_of_ne (Subgroup.card_le_of_le hD₁_lt_Q₂.le) fun heq =>
              hD₁_lt_Q₂.ne (Subgroup.eq_of_le_of_card_ge hD₁_lt_Q₂.le heq.ge)
          have hQ₂_le_N : Q₂ ≤ N := by
            rintro _ ⟨⟨x, hxP⟩, hxn, rfl⟩
            rw [Subgroup.mem_normalizer_iff]
            intro z
            constructor
            · intro hz
              have h1 := (Subgroup.mem_normalizer_iff.mp hxn ⟨z, hD₁_le_P hz⟩).mp hz
              exact h1
            · intro hz
              have hzP : x * z * x⁻¹ ∈ (P : Subgroup G) := hD₁_le_P hz
              have hz' : z ∈ (P : Subgroup G) := by
                have h := P.1.mul_mem (P.1.mul_mem (P.1.inv_mem hxP) hzP) hxP
                simpa [mul_assoc] using h
              exact (Subgroup.mem_normalizer_iff.mp hxn ⟨z, hz'⟩).mpr hz
          let R₁ : Subgroup G := Q₁.map (MulAut.conj g).toMonoidHom
          have hR₁_le_N : R₁ ≤ N := by
            rintro _ ⟨_, ⟨⟨q, hqP⟩, hqn, rfl⟩, rfl⟩
            rw [Subgroup.mem_normalizer_iff]
            intro z
            constructor
            · rintro ⟨x, hxD, rfl⟩
              have hqx : q * x * q⁻¹ ∈ D :=
                (Subgroup.mem_normalizer_iff.mp hqn ⟨x, hDP hxD⟩).mp hxD
              refine ⟨q * x * q⁻¹, hqx, ?_⟩
              change g * (q * x * q⁻¹) * g⁻¹ = (g * q * g⁻¹) * (g * x * g⁻¹) * (g * q * g⁻¹)⁻¹
              group
            · rintro ⟨x, hxD, hxEq⟩
              have hxEq' : g * x * g⁻¹ = (g * q * g⁻¹) * z * (g * q * g⁻¹)⁻¹ := hxEq
              have h1 : g⁻¹ * z * g ∈ (P : Subgroup G) := by
                have h2 : q * (g⁻¹ * z * g) * q⁻¹ = x := by
                  calc q * (g⁻¹ * z * g) * q⁻¹ = g⁻¹ * ((g * q * g⁻¹) * z * (g * q * g⁻¹)⁻¹) * g := by group
                    _ = g⁻¹ * (g * x * g⁻¹) * g := by rw [← hxEq']
                    _ = x := by group
                have h3 : g⁻¹ * z * g = q⁻¹ * x * q := by rw [← h2]; group
                rw [h3]
                exact P.1.mul_mem (P.1.mul_mem (P.1.inv_mem hqP) (hDP hxD)) hqP
              have h2 : q * (g⁻¹ * z * g) * q⁻¹ ∈ D := by
                have heq : q * (g⁻¹ * z * g) * q⁻¹ = x := by
                  calc q * (g⁻¹ * z * g) * q⁻¹ = g⁻¹ * ((g * q * g⁻¹) * z * (g * q * g⁻¹)⁻¹) * g := by group
                    _ = g⁻¹ * (g * x * g⁻¹) * g := by rw [← hxEq']
                    _ = x := by group
                rwa [heq]
              have h3 : g⁻¹ * z * g ∈ D :=
                (Subgroup.mem_normalizer_iff.mp hqn ⟨g⁻¹ * z * g, h1⟩).mpr h2
              exact ⟨g⁻¹ * z * g, h3, by change g * (g⁻¹ * z * g) * g⁻¹ = z; group⟩
          -- Pick Sylow `p`-subgroup `S_N` of `N` containing `Q₂.subgroupOf N`.
          have hQ₂_p_N : IsPGroup p (Q₂.subgroupOf N) :=
            IsPGroup.of_injective (P.2.to_le hQ₂_le_P)
              (Subgroup.subgroupOfEquivOfLe hQ₂_le_N).toMonoidHom
              (Subgroup.subgroupOfEquivOfLe hQ₂_le_N).injective
          obtain ⟨S_N, hQ₂_le_SN⟩ := hQ₂_p_N.exists_le_sylow
          have hR₁_p_N : IsPGroup p (R₁.subgroupOf N) :=
            IsPGroup.of_injective ((P.2.to_le hQ₁_le_P).map (MulAut.conj g).toMonoidHom)
              (Subgroup.subgroupOfEquivOfLe hR₁_le_N).toMonoidHom
              (Subgroup.subgroupOfEquivOfLe hR₁_le_N).injective
          obtain ⟨T_N, hR₁_le_TN⟩ := hR₁_p_N.exists_le_sylow
          obtain ⟨n₀, hn₀⟩ := MulAction.exists_smul_eq N T_N S_N
          -- Factor `n₀ = y₀ * s₁` with `y₀ ∈ K₁`, `s₁ ∈ S_N`, so `k₁ = s₁⁻¹ * n₀ ∈ K₁`!
          have hcomp : K₁.IsComplement' (S_N : Subgroup N) :=
            isComplement'_of_normal_pComplement hK₁_p hK₁_p' S_N
          obtain ⟨y₀, hy₀, s₁, hs₁, hys⟩ :=
            Set.mem_mul.mp (hcomp.mul_eq.symm ▸ Set.mem_univ n₀)
          let k₁ : N := s₁⁻¹ * n₀
          have hk₁_mem : k₁ ∈ K₁ := by
            have hk₁_eq : k₁ = s₁⁻¹ * y₀ * s₁ := by
              change s₁⁻¹ * n₀ = _
              rw [← hys]; group
            rw [hk₁_eq]
            simpa using hK₁_norm.conj_mem y₀ hy₀ s₁⁻¹
          -- Then `k₁ * R₁ * k₁⁻¹ ≤ S_N.1.map N.subtype`!
          let S_G : Subgroup G := S_N.1.map N.subtype
          have hk₁R₁_le_SG : ∀ x ∈ Q₁, ((k₁ : G) * g) * x * ((k₁ : G) * g)⁻¹ ∈ S_G := by
            intro x hxQ₁
            have hgxR₁ : g * x * g⁻¹ ∈ R₁ := ⟨x, hxQ₁, rfl⟩
            have hgxT : (⟨g * x * g⁻¹, hR₁_le_N hgxR₁⟩ : N) ∈ T_N.1 := hR₁_le_TN hgxR₁
            have hn₀_mem : n₀ * ⟨g * x * g⁻¹, hR₁_le_N hgxR₁⟩ * n₀⁻¹ ∈ S_N.1 := by
              rw [← hn₀]
              exact ⟨⟨g * x * g⁻¹, hR₁_le_N hgxR₁⟩, hgxT, rfl⟩
            have hk₁_memS : k₁ * ⟨g * x * g⁻¹, hR₁_le_N hgxR₁⟩ * k₁⁻¹ ∈ S_N.1 := by
              have hEq : k₁ * ⟨g * x * g⁻¹, hR₁_le_N hgxR₁⟩ * k₁⁻¹ =
                  s₁⁻¹ * (n₀ * ⟨g * x * g⁻¹, hR₁_le_N hgxR₁⟩ * n₀⁻¹) * s₁ := by
                change (s₁⁻¹ * n₀) * _ * (s₁⁻¹ * n₀)⁻¹ = _; group
              rw [hEq]
              exact S_N.1.mul_mem (S_N.1.mul_mem (S_N.1.inv_mem hs₁) hn₀_mem) hs₁
            refine ⟨_, hk₁_memS, ?_⟩
            change (k₁ : G) * (g * x * g⁻¹) * (k₁ : G)⁻¹ = ((k₁ : G) * g) * x * ((k₁ : G) * g)⁻¹
            group
          -- Conjugate `S_G` into `P` by some `a : G`.
          obtain ⟨P', hSG_le_P'⟩ := (S_N.2.map N.subtype).exists_le_sylow
          obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G P' P
          have haS_le_P : ∀ z ∈ S_G, a * z * a⁻¹ ∈ (P : Subgroup G) := fun z hz => by
            rw [← ha]
            exact ⟨z, hSG_le_P' hz, rfl⟩
          have hQ₂_le_SG : Q₂ ≤ S_G := fun z hz =>
            ⟨⟨z, hQ₂_le_N hz⟩, hQ₂_le_SN hz, rfl⟩
          -- Apply `ihk` to `(Q₂, a)` and `(Q₁, a * k₁ * g)`!
          have hQ₂_ne : Q₂ ≠ ⊥ := fun hbot => hD₁_ne (le_antisymm (hD₁_lt_Q₂.le.trans hbot.le) bot_le)
          have hQ₁_ne : Q₁ ≠ ⊥ := fun hbot => hDne (le_antisymm (hD_lt_Q₁.le.trans hbot.le) bot_le)
          have hcard_Q₁_le_P : Nat.card Q₁ ≤ Nat.card (P : Subgroup G) := Subgroup.card_le_of_le hQ₁_le_P
          have hcard_Q₂_le_P : Nat.card Q₂ ≤ Nat.card (P : Subgroup G) := Subgroup.card_le_of_le hQ₂_le_P
          have hkQ₂ : Nat.card (P : Subgroup G) - Nat.card Q₂ < k := by omega
          have hkQ₁ : Nat.card (P : Subgroup G) - Nat.card Q₁ < k := by omega
          obtain ⟨v, hvP, hv⟩ := ihk (Nat.card (P : Subgroup G) - Nat.card Q₂) hkQ₂
            Q₂ a hQ₂_le_P hQ₂_ne le_rfl (fun y hy => haS_le_P y (hQ₂_le_SG hy))
          obtain ⟨w, hwP, hw⟩ := ihk (Nat.card (P : Subgroup G) - Nat.card Q₁) hkQ₁
            Q₁ (a * (k₁ : G) * g) hQ₁_le_P hQ₁_ne le_rfl (fun x hx => by
              have h1 := haS_le_P _ (hk₁R₁_le_SG x hx)
              simpa [mul_assoc] using h1)
          refine ⟨v⁻¹ * w, P.1.mul_mem (P.1.inv_mem hvP) hwP, fun x hxD => ?_⟩
          have hgxD₁ : g * x * g⁻¹ ∈ D₁ := ⟨x, hxD, rfl⟩
          have h1 : (a * (k₁ : G) * g) * x * (a * (k₁ : G) * g)⁻¹ = w * x * w⁻¹ :=
            hw x (hD_lt_Q₁.le hxD)
          have h2 : (a * (k₁ : G) * g) * x * (a * (k₁ : G) * g)⁻¹ = v * (g * x * g⁻¹) * v⁻¹ := by
            calc (a * (k₁ : G) * g) * x * (a * (k₁ : G) * g)⁻¹
                = a * ((k₁ : G) * (g * x * g⁻¹) * (k₁ : G)⁻¹) * a⁻¹ := by group
              _ = a * (g * x * g⁻¹) * a⁻¹ := by rw [hK₁_cent k₁ hk₁_mem _ hgxD₁]
              _ = v * (g * x * g⁻¹) * v⁻¹ := hv _ (hD₁_lt_Q₂.le hgxD₁)
          rw [h2] at h1
          calc g * x * g⁻¹ = v⁻¹ * (v * (g * x * g⁻¹) * v⁻¹) * v := by group
            _ = v⁻¹ * (w * x * w⁻¹) * v := by rw [h1]
            _ = (v⁻¹ * w) * x * (v⁻¹ * w)⁻¹ := by group
    -- Apply `MonoidHom.transfer (Abelianization.of : P →* Abelianization P)`!
    let ϕ : (P : Subgroup G) →* Abelianization (P : Subgroup G) := Abelianization.of
    let T : G →* Abelianization (P : Subgroup G) := MonoidHom.transfer ϕ
    have hT_on_P : ∀ x : (P : Subgroup G), T x.1 = ϕ x ^ (P : Subgroup G).index := by
      intro x
      classical
      let : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers (x : G)) (G ⧸ (P : Subgroup G)))) :=
        Fintype.ofFinite _
      rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
      have hterm : ∀ q : Quotient (MulAction.orbitRel (Subgroup.zpowers (x : G)) (G ⧸ (P : Subgroup G))),
          ϕ ⟨q.out.out⁻¹ * (x : G) ^ Function.minimalPeriod ((x : G) • ·) q.out * q.out.out,
              QuotientGroup.out_conj_pow_minimalPeriod_mem (P : Subgroup G) (x : G) q.out⟩ =
            ϕ x ^ Function.minimalPeriod ((x : G) • ·) q.out := by
        intro q
        set m := Function.minimalPeriod ((x : G) • ·) q.out
        set g₀ := q.out.out
        have hmem : g₀⁻¹ * (x : G) ^ m * g₀ ∈ (P : Subgroup G) :=
          QuotientGroup.out_conj_pow_minimalPeriod_mem (P : Subgroup G) (x : G) q.out
        by_cases hx1 : (x : G) ^ m = 1
        · have h1 : (⟨g₀⁻¹ * (x : G) ^ m * g₀, hmem⟩ : (P : Subgroup G)) = 1 :=
            Subtype.ext (show g₀⁻¹ * (x : G) ^ m * g₀ = 1 by rw [hx1]; simp)
          have h2 : x ^ m = 1 := Subtype.ext (by simpa using hx1)
          rw [h1, map_one, ← map_pow, h2, map_one]
        · let D : Subgroup G := Subgroup.zpowers ((x : G) ^ m)
          have hDP : D ≤ (P : Subgroup G) :=
            Subgroup.zpowers_le.mpr (P.1.pow_mem x.2 m)
          have hDne : D ≠ ⊥ := fun hbot => hx1 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers _))
          have hconjP : ∀ z ∈ D, g₀⁻¹ * z * (g₀⁻¹)⁻¹ ∈ (P : Subgroup G) := by
            rintro _ ⟨r, rfl⟩
            have : g₀⁻¹ * ((x : G) ^ m) ^ r * (g₀⁻¹)⁻¹ = (g₀⁻¹ * (x : G) ^ m * g₀) ^ r := by
              have hcz := (map_zpow (MulAut.conj g₀⁻¹) ((x : G) ^ m) r)
              simpa [MulAut.conj_apply] using hcz
            rw [this]
            exact P.1.zpow_mem hmem r
          obtain ⟨u, huP, hu⟩ := hfusion_aux (Nat.card (P : Subgroup G)) D g₀⁻¹ hDP hDne
            (Nat.sub_le _ _) hconjP
          have heq_P : (⟨g₀⁻¹ * (x : G) ^ m * g₀, hmem⟩ : (P : Subgroup G)) =
              ⟨u, huP⟩ * x ^ m * ⟨u, huP⟩⁻¹ := by
            apply Subtype.ext
            simpa [inv_inv] using hu ((x : G) ^ m) (Subgroup.mem_zpowers _)
          rw [heq_P, map_mul, map_mul, map_inv, map_pow, mul_comm (ϕ ⟨u, huP⟩), mul_assoc,
            mul_inv_cancel, mul_one]
      simp_rw [hterm]
      rw [Finset.prod_pow_eq_pow_sum, ← Subgroup.index_eq_sum_minimalPeriod (P : Subgroup G) (x : G)]
    -- `Abelianization P` is a nontrivial `p`-group and `p ∤ P.index`, so `T` is surjective!
    have hP_nontriv : Nontrivial (P : Subgroup G) := by
      have : ∃ x ∈ (P : Subgroup G), x ≠ 1 := by
        by_contra h
        push Not at h
        exact hP_ne_bot (le_antisymm (fun x hx => Subgroup.mem_bot.mpr (h x hx)) bot_le)
      obtain ⟨x, hx, hx1⟩ := this
      exact ⟨⟨⟨x, hx⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
    have hcomm_lt : commutator (P : Subgroup G) < ⊤ :=
      commutator_lt_top_of_isPGroup_nontrivial P.2
    have hof_surj : Function.Surjective ϕ :=
      QuotientGroup.mk'_surjective (commutator (P : Subgroup G))
    have hAb_p : IsPGroup p (Abelianization (P : Subgroup G)) :=
      IsPGroup.of_surjective P.2 ϕ hof_surj
    have hAb_nontriv : Nontrivial (Abelianization (P : Subgroup G)) := by
      have : ∃ x : (P : Subgroup G), x ∉ commutator (P : Subgroup G) := by
        by_contra h
        push Not at h
        exact hcomm_lt.ne (top_unique fun x _ => h x)
      obtain ⟨x, hx⟩ := this
      refine ⟨⟨ϕ x, 1, fun h => hx ?_⟩⟩
      rw [← Abelianization.ker_of]
      exact h
    have hT_surj : Function.Surjective T := by
      have hbij := (hAb_p.powEquiv' P.not_dvd_index).bijective
      intro a
      obtain ⟨b, rfl⟩ := hbij.2 a
      obtain ⟨x, rfl⟩ := hof_surj b
      exact ⟨x.1, hT_on_P x⟩
    have hTker_ne_top : T.ker ≠ ⊤ := fun htop => by
      obtain ⟨a, b, hab⟩ := exists_pair_ne (Abelianization (P : Subgroup G))
      obtain ⟨g₁, rfl⟩ := hT_surj a
      obtain ⟨g₂, rfl⟩ := hT_surj b
      have h1 : T g₁ = 1 := show g₁ ∈ T.ker from htop.symm ▸ Subgroup.mem_top g₁
      have h2 : T g₂ = 1 := show g₂ ∈ T.ker from htop.symm ▸ Subgroup.mem_top g₂
      exact hab (h1.trans h2.symm)
    have hTker_bot : T.ker = ⊥ := hno_proper_norm T.ker inferInstance hTker_ne_top
    have hT_inj : Function.Injective T := (MonoidHom.ker_eq_bot_iff T).mp hTker_bot
    exact hGp (IsPGroup.of_injective hAb_p T hT_inj)

/-- **Frobenius's normal `p`-complement theorem:** if for every nontrivial `p`-subgroup `Q ≤ G`,
the quotient `N_G(Q) / C_G(Q)` (realized as `Q.normalizerMonoidHom.range`) is a `p`-group, then
`G` has a normal `p`-complement `K ⊴ G`. -/
private theorem exists_normal_complement_of_forall_normalizer_isPGroup
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hFrob : ∀ Q : Subgroup G, IsPGroup p Q → Q ≠ ⊥ →
      IsPGroup p Q.normalizerMonoidHom.range) :
    ∃ (K : Subgroup G) (_ : K.Normal), IsPGroup p (G ⧸ K) ∧ ¬ p ∣ Nat.card K :=
  exists_normal_complement_of_forall_normalizer_isPGroup_aux (Nat.card G) G le_rfl hFrob

/-! #### Automorphism order of `Z_{2^k} × Z_2` (`k ≥ 2`) and subgroup analysis of `Z_{2^k} × Z_2` and `M_{2^n}` -/

private theorem card_mulAut_two_pow_mul_two {k : ℕ} (hk : 2 ≤ k) :
    Nat.card (MulAut (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2))) = 2 ^ (k + 1) := by
  let A := Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)
  have h2k_pos : 0 < 2 ^ k := pow_pos (by decide) k
  have : NeZero (2 ^ k) := ⟨h2k_pos.ne'⟩
  have h2_dvd_2k : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have h2_mul_half : 2 * 2 ^ (k - 1) = 2 ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  let half : ZMod (2 ^ k) := ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k))
  have h2half : half + half = 0 := by
    dsimp only [half]
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff, ← two_mul, h2_mul_half]
  have hhalf_ne0 : half ≠ 0 := by
    intro h0
    have hdvd : 2 ^ k ∣ 2 ^ (k - 1) := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
    omega
  let proj2 : ZMod (2 ^ k) →+* ZMod 2 := ZMod.castHom h2_dvd_2k (ZMod 2)
  have hproj2_half : proj2 half = 0 := by
    dsimp only [proj2, half]
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact dvd_pow_self 2 (by omega)
  have hp1 : ∀ (z : A) (r : ℕ), (z ^ r).1 = z.1 ^ r := fun z r => by
    induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ, pow_succ, Prod.fst_mul, ih]
  have hp2 : ∀ (z : A) (r : ℕ), (z ^ r).2 = z.2 ^ r := fun z r => by
    induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ, pow_succ, Prod.snd_mul, ih]
  have h2_zmod2 : (2 : ZMod 2) = 0 := by decide
  let iota : ZMod 2 →+ ZMod (2 ^ k) :=
    { toFun := fun b => if b = 0 then 0 else half
      map_zero' := by simp
      map_add' := fun b₁ b₂ => by
        fin_cases b₁ <;> fin_cases b₂
        · change (if (0 : ZMod 2) + 0 = 0 then 0 else half) =
            (if (0 : ZMod 2) = 0 then 0 else half) + (if (0 : ZMod 2) = 0 then 0 else half)
          simp
        · change (if (0 : ZMod 2) + 1 = 0 then 0 else half) =
            (if (0 : ZMod 2) = 0 then 0 else half) + (if (1 : ZMod 2) = 0 then 0 else half)
          simp
        · change (if (1 : ZMod 2) + 0 = 0 then 0 else half) =
            (if (1 : ZMod 2) = 0 then 0 else half) + (if (0 : ZMod 2) = 0 then 0 else half)
          simp
        · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          change (if (1 : ZMod 2) + 1 = 0 then 0 else half) =
            (if (1 : ZMod 2) = 0 then 0 else half) + (if (1 : ZMod 2) = 0 then 0 else half)
          simp only [h11, one_ne_zero, ↓reduceIte, h2half] }
  let x : A := (Multiplicative.ofAdd 1, 1)
  let y : A := (1, Multiplicative.ofAdd 1)
  have hx_ord : orderOf x = 2 ^ k := by
    rw [orderOf_eq_iff h2k_pos]
    refine ⟨?_, ?_⟩
    · apply Prod.ext
      · apply Multiplicative.toAdd.injective
        rw [hp1]
        simp [x, nsmul_eq_mul]
      · rw [hp2]; simp [x]
    · intro r hr hrpos hpow
      have h1 := congrArg (fun p : A => Multiplicative.toAdd p.1) hpow
      rw [hp1] at h1
      simp only [toAdd_pow, nsmul_eq_mul, toAdd_ofAdd, mul_one, Prod.fst_one,
        toAdd_one, x] at h1
      have hdvd : 2 ^ k ∣ r := (ZMod.natCast_eq_zero_iff r (2 ^ k)).mp h1
      have := Nat.le_of_dvd hrpos hdvd
      omega
  have hy_sq : y ^ 2 = 1 := by
    apply Prod.ext
    · rw [hp1]; simp [y]
    · apply Multiplicative.toAdd.injective
      rw [hp2]
      simp [y, nsmul_eq_mul, h2_zmod2]
  have h2_dvd_half : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (by omega)
  have hφx_unit : ∀ φ : MulAut A, IsUnit (Multiplicative.toAdd (φ x).1) := by
    intro φ
    have hord : orderOf (φ x) = 2 ^ k := by
      change orderOf (φ.toMonoidHom x) = 2 ^ k
      rw [orderOf_injective φ.toMonoidHom φ.injective x, hx_ord]
    have hodd : ¬ 2 ∣ (Multiplicative.toAdd (φ x).1).val := by
      intro hdvd
      have hpow : (φ x) ^ (2 ^ (k - 1)) = 1 := by
        apply Prod.ext
        · apply Multiplicative.toAdd.injective
          rw [hp1]
          simp only [toAdd_pow, nsmul_eq_mul, Prod.fst_one, toAdd_one]
          rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd (φ x).1), ← Nat.cast_mul,
            ZMod.natCast_eq_zero_iff]
          rcases hdvd with ⟨t, ht⟩
          rw [ht]
          refine ⟨t, ?_⟩
          calc 2 ^ (k - 1) * (2 * t) = (2 * 2 ^ (k - 1)) * t := by ring
            _ = 2 ^ k * t := by rw [h2_mul_half]
        · apply Multiplicative.toAdd.injective
          rw [hp2]
          simp only [toAdd_pow, nsmul_eq_mul, Prod.snd_one, toAdd_one]
          rw [(ZMod.natCast_eq_zero_iff _ _).mpr h2_dvd_half, zero_mul]
      have hd := orderOf_dvd_of_pow_eq_one hpow
      rw [hord] at hd
      have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hd
      omega
    rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd (φ x).1), ZMod.isUnit_iff_coprime]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm.pow_right k
  have hφy_spec : ∀ φ : MulAut A,
      (Multiplicative.toAdd (φ y).1 = 0 ∨ Multiplicative.toAdd (φ y).1 = half) ∧
      Multiplicative.toAdd (φ y).2 = 1 := by
    intro φ
    have hsq : (φ y) ^ 2 = 1 := by rw [← map_pow, hy_sq, map_one]
    have h1 := congrArg (fun p : A => Multiplicative.toAdd p.1) hsq
    rw [hp1] at h1
    simp only [toAdd_pow, nsmul_eq_mul, Prod.fst_one, toAdd_one] at h1
    have hdvd : 2 ^ (k - 1) ∣ (Multiplicative.toAdd (φ y).1).val := by
      have hcast : ((2 * (Multiplicative.toAdd (φ y).1).val : ℕ) : ZMod (2 ^ k)) = 0 := by
        simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using h1
      have h2kdvd : 2 ^ k ∣ 2 * (Multiplicative.toAdd (φ y).1).val :=
        (ZMod.natCast_eq_zero_iff _ _).mp hcast
      have h2kdvd' : 2 * 2 ^ (k - 1) ∣ 2 * (Multiplicative.toAdd (φ y).1).val :=
        h2_mul_half.symm ▸ h2kdvd
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h2kdvd'
    have hfst : Multiplicative.toAdd (φ y).1 = 0 ∨ Multiplicative.toAdd (φ y).1 = half := by
      rcases hdvd with ⟨q, hq⟩
      have hlt : q < 2 := by
        have := (Multiplicative.toAdd (φ y).1).val_lt
        rw [hq, ← h2_mul_half] at this
        have hpos : 0 < 2 ^ (k - 1) := pow_pos (by decide) _
        nlinarith
      interval_cases q
      · left; exact (ZMod.val_eq_zero _).mp (by omega)
      · right
        rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd (φ y).1), hq, mul_one]
    refine ⟨hfst, ?_⟩
    by_contra hne1
    have h0 : Multiplicative.toAdd (φ y).2 = 0 := by
      have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h2 (Multiplicative.toAdd (φ y).2) with h0 | h1'
      · exact h0
      · exact absurd h1' hne1
    have hφx_half : (φ x) ^ (2 ^ (k - 1)) = (Multiplicative.ofAdd half, 1) := by
      apply Prod.ext
      · apply Multiplicative.toAdd.injective
        rw [hp1]
        simp only [toAdd_pow, nsmul_eq_mul, toAdd_ofAdd]
        have hu := hφx_unit φ
        have hodd : ¬ 2 ∣ (Multiplicative.toAdd (φ x).1).val := fun h2 => by
          have hcop : Nat.Coprime (Multiplicative.toAdd (φ x).1).val (2 ^ k) :=
            (ZMod.isUnit_iff_coprime (Multiplicative.toAdd (φ x).1).val (2 ^ k)).mp
              (by rwa [ZMod.natCast_zmod_val])
          have hd : 2 ∣ Nat.gcd (Multiplicative.toAdd (φ x).1).val (2 ^ k) :=
            Nat.dvd_gcd h2 h2_dvd_2k
          rw [hcop] at hd
          omega
        obtain ⟨r, hr⟩ := Nat.odd_iff.mpr (Nat.mod_two_ne_zero.mp (fun h => hodd (Nat.dvd_of_mod_eq_zero h)))
        rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd (φ x).1), hr]
        push_cast
        calc (2 : ZMod (2 ^ k)) ^ (k - 1) * (2 * (r : ZMod (2 ^ k)) + 1)
            = ((2 * 2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) * (r : ZMod (2 ^ k)) + half := by
              push_cast [half]; ring
          _ = half := by rw [h2_mul_half, ZMod.natCast_self, zero_mul, zero_add]
      · apply Multiplicative.toAdd.injective
        rw [hp2]
        simp only [toAdd_pow, nsmul_eq_mul, toAdd_one]
        rw [(ZMod.natCast_eq_zero_iff _ _).mpr h2_dvd_half, zero_mul]
    rcases hfst with hfst0 | hfst_half
    · have hφy1 : φ y = 1 := Prod.ext (Multiplicative.toAdd.injective hfst0)
        (Multiplicative.toAdd.injective h0)
      have hy1 : y = 1 := φ.injective (hφy1.trans (map_one φ).symm)
      exact one_ne_zero (congrArg (fun p : A => Multiplicative.toAdd p.2) hy1)
    · have hφy_eq : φ y = φ (x ^ (2 ^ (k - 1))) := by
        rw [map_pow, hφx_half]
        exact Prod.ext (Multiplicative.toAdd.injective hfst_half) (Multiplicative.toAdd.injective h0)
      have hy_eq : y = x ^ (2 ^ (k - 1)) := φ.injective hφy_eq
      have h2 := congrArg (fun p : A => Multiplicative.toAdd p.2) hy_eq
      rw [hp2] at h2
      simp [x, y] at h2
  let toTriple : MulAut A → (ZMod (2 ^ k))ˣ × ZMod 2 × ZMod 2 := fun φ =>
    ((hφx_unit φ).unit, Multiplicative.toAdd (φ x).2,
      if Multiplicative.toAdd (φ y).1 = 0 then 0 else 1)
  let ofTriple : (ZMod (2 ^ k))ˣ × ZMod 2 × ZMod 2 → MulAut A := fun ⟨a₁, b₁, u⟩ =>
    let ψ : A →* A :=
      { toFun := fun g =>
          (Multiplicative.ofAdd (a₁.val * Multiplicative.toAdd g.1 + iota (u * Multiplicative.toAdd g.2)),
           Multiplicative.ofAdd (b₁ * proj2 (Multiplicative.toAdd g.1) + Multiplicative.toAdd g.2))
        map_one' := by simp; rfl
        map_mul' := fun g₁ g₂ => by
          apply Prod.ext
          · apply Multiplicative.toAdd.injective
            change a₁.val * Multiplicative.toAdd (g₁.1 * g₂.1) +
                iota (u * Multiplicative.toAdd (g₁.2 * g₂.2)) =
              (a₁.val * Multiplicative.toAdd g₁.1 + iota (u * Multiplicative.toAdd g₁.2)) +
              (a₁.val * Multiplicative.toAdd g₂.1 + iota (u * Multiplicative.toAdd g₂.2))
            rw [toAdd_mul, toAdd_mul, mul_add, mul_add, map_add]
            ring
          · apply Multiplicative.toAdd.injective
            change b₁ * proj2 (Multiplicative.toAdd (g₁.1 * g₂.1)) + Multiplicative.toAdd (g₁.2 * g₂.2) =
              (b₁ * proj2 (Multiplicative.toAdd g₁.1) + Multiplicative.toAdd g₁.2) +
              (b₁ * proj2 (Multiplicative.toAdd g₂.1) + Multiplicative.toAdd g₂.2)
            rw [toAdd_mul, toAdd_mul, map_add, mul_add]
            ring }
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_one']
      intro g
      constructor
      · intro h
        have h1 : a₁.val * Multiplicative.toAdd g.1 + iota (u * Multiplicative.toAdd g.2) = 0 :=
          congrArg (fun p : A => Multiplicative.toAdd p.1) h
        have h2 : b₁ * proj2 (Multiplicative.toAdd g.1) + Multiplicative.toAdd g.2 = 0 :=
          congrArg (fun p : A => Multiplicative.toAdd p.2) h
        have hp_iota : proj2 (iota (u * Multiplicative.toAdd g.2)) = 0 := by
          change proj2 (if u * Multiplicative.toAdd g.2 = 0 then 0 else half) = 0
          split_ifs
          · exact map_zero proj2
          · exact hproj2_half
        have hp1_mul : proj2 a₁.val * proj2 (Multiplicative.toAdd g.1) = 0 := by
          have := congrArg proj2 h1
          rwa [map_add, map_mul, hp_iota, add_zero, map_zero] at this
        have hpa_unit : IsUnit (proj2 a₁.val) := a₁.isUnit.map proj2
        have hpg1 : proj2 (Multiplicative.toAdd g.1) = 0 := hpa_unit.mul_right_eq_zero.mp hp1_mul
        rw [hpg1, mul_zero, zero_add] at h2
        rw [h2, mul_zero, map_zero, add_zero] at h1
        have hg1 : Multiplicative.toAdd g.1 = 0 := a₁.isUnit.mul_right_eq_zero.mp h1
        exact Prod.ext (Multiplicative.toAdd.injective hg1) (Multiplicative.toAdd.injective h2)
      · intro h; rw [h, map_one]
    MulEquiv.ofBijective ψ (Finite.injective_iff_bijective.mp hψ_inj)
  let eAut : MulAut A ≃ (ZMod (2 ^ k))ˣ × ZMod 2 × ZMod 2 :=
    { toFun := toTriple
      invFun := ofTriple
      left_inv := fun φ => by
        apply MulEquiv.ext
        intro g
        have hg : g = x ^ (Multiplicative.toAdd g.1).val * y ^ (Multiplicative.toAdd g.2).val := by
          apply Prod.ext
          · apply Multiplicative.toAdd.injective
            rw [Prod.fst_mul, hp1, hp1]
            simp [x, y, nsmul_eq_mul]
          · apply Multiplicative.toAdd.injective
            rw [Prod.snd_mul, hp2, hp2]
            simp [x, y, nsmul_eq_mul]
        have hx_eq : ofTriple (toTriple φ) x = φ x := by
          apply Prod.ext
          · apply Multiplicative.toAdd.injective
            change Multiplicative.toAdd (φ x).1 * 1 + iota (_ * 0) = _
            simp
          · apply Multiplicative.toAdd.injective
            change Multiplicative.toAdd (φ x).2 * proj2 1 + 0 = _
            simp
        have hy_eq : ofTriple (toTriple φ) y = φ y := by
          apply Prod.ext
          · apply Multiplicative.toAdd.injective
            change Multiplicative.toAdd (φ x).1 * 0 +
              iota ((if Multiplicative.toAdd (φ y).1 = 0 then (0 : ZMod 2) else 1) * 1) = _
            simp only [mul_zero, zero_add, mul_one]
            rcases (hφy_spec φ).1 with h0 | hhalf
            · simp only [h0, ↓reduceIte, map_zero]
            · rw [hhalf]
              simp only [hhalf_ne0, ↓reduceIte]
              change (if (1 : ZMod 2) = 0 then 0 else half) = half
              simp
          · apply Multiplicative.toAdd.injective
            change Multiplicative.toAdd (φ x).2 * proj2 0 + 1 = Multiplicative.toAdd (φ y).2
            rw [map_zero, mul_zero, zero_add, (hφy_spec φ).2]
        conv_lhs => rw [hg]
        conv_rhs => rw [hg]
        rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hx_eq, hy_eq]
      right_inv := fun ⟨a₁, b₁, u⟩ => by
        refine Prod.ext (Units.ext ?_) (Prod.ext ?_ ?_)
        · change a₁.val * 1 + iota (u * 0) = a₁.val; simp
        · change b₁ * proj2 1 + 0 = b₁; simp
        · change (if a₁.val * 0 + iota (u * 1) = 0 then (0 : ZMod 2) else 1) = u
          simp only [mul_zero, zero_add, mul_one]
          have hu2 : u = 0 ∨ u = 1 := by revert u; decide
          rcases hu2 with rfl | rfl
          · simp
          · change (if (if (1 : ZMod 2) = 0 then 0 else half) = 0 then (0 : ZMod 2) else 1) = 1
            simp [hhalf_ne0] }
  rw [Nat.card_congr eAut, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
    ZMod.card_units_eq_totient, ZMod.card,
    Nat.totient_prime_pow Nat.prime_two (by omega : 0 < k)]
  have hexp : k - 1 + 2 = k + 1 := by omega
  calc 2 ^ (k - 1) * (2 - 1) * (2 * 2) = 2 ^ (k - 1) * 2 ^ 2 := by ring
    _ = 2 ^ (k - 1 + 2) := (pow_add 2 (k - 1) 2).symm
    _ = 2 ^ (k + 1) := by rw [hexp]

private theorem isPGroup_mulAut_two_pow_mul_two {k : ℕ} (hk : 2 ≤ k) :
    IsPGroup 2 (MulAut (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2))) :=
  IsPGroup.of_card (card_mulAut_two_pow_mul_two hk)

private theorem isPGroup_mulAut_modularTwoGroup {n : ℕ} (hn : 4 ≤ n) :
    IsPGroup 2 (MulAut (ModularPGroup 2 n)) := by
  refine IsPGroup.of_card (n := n) ?_
  have h := card_mulAut_modularPGroup Nat.prime_two (by omega : 3 ≤ n) (fun _ => hn)
  simpa using h

/-- For `A = Z_{2^k} × Z_2` (`k ≥ 2`), let `Ω₁(A) = {x : A | x^2 = 1} ≃* V₄`.
Every subgroup `Q ≤ A` either has `IsPGroup 2 (MulAut Q)` or equals `Ω₁(A)`. -/
private def omega1TwoPowMulTwo (k : ℕ) :
    Subgroup (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)) where
  carrier := {x | x ^ 2 = 1}
  one_mem' := one_pow 2
  mul_mem' {x y} hx hy := by
    change (x * y) ^ 2 = 1
    rw [mul_pow, hx, hy, one_mul]
  inv_mem' {x} hx := by
    change x⁻¹ ^ 2 = 1
    rw [inv_pow, hx, inv_one]

private theorem omega1TwoPowMulTwo_equiv_kleinFour {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (omega1TwoPowMulTwo k ≃* KleinFour) := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have h2_mul : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  let half : ZMod (2 ^ k) := ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k))
  have h2half : half + half = 0 := by
    dsimp only [half]; rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff, ← two_mul, h2_mul]
  have hhalf_ne0 : half ≠ 0 := by
    intro h0
    have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    omega
  have h2_zmod2 : (2 : ZMod 2) = 0 := by decide
  have hmem_iff : ∀ x : Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2),
      x ∈ omega1TwoPowMulTwo k ↔
        Multiplicative.toAdd x.1 = 0 ∨ Multiplicative.toAdd x.1 = half := by
    intro x
    change x ^ 2 = 1 ↔ _
    rw [sq, Prod.ext_iff]
    have h2nd : x.2 * x.2 = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, ← two_mul, h2_zmod2, zero_mul, toAdd_one]
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_one, Prod.snd_one, h2nd, and_true]
    constructor
    · intro h1
      have h1' := congrArg Multiplicative.toAdd h1
      rw [toAdd_mul, ← two_mul, toAdd_one] at h1'
      have hcast : ((2 * (Multiplicative.toAdd x.1).val : ℕ) : ZMod (2 ^ k)) = 0 := by
        simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using h1'
      have hdvd : 2 ^ (k - 1) ∣ (Multiplicative.toAdd x.1).val := by
        have h := (ZMod.natCast_eq_zero_iff _ _).mp hcast
        have h' : 2 * 2 ^ (k - 1) ∣ 2 * (Multiplicative.toAdd x.1).val := h2_mul.symm ▸ h
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h'
      rcases hdvd with ⟨q, hq⟩
      have hlt : q < 2 := by
        have := (Multiplicative.toAdd x.1).val_lt
        rw [hq, ← h2_mul] at this
        have hpos : 0 < 2 ^ (k - 1) := pow_pos (by decide) _
        nlinarith
      interval_cases q
      · left; exact (ZMod.val_eq_zero _).mp (by omega)
      · right; rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x.1), hq, mul_one]
    · rintro (h0 | hh)
      · apply Multiplicative.toAdd.injective
        simp [h0]
      · apply Multiplicative.toAdd.injective
        rw [toAdd_mul, hh, h2half, toAdd_one]
  refine ⟨{
    toFun := fun x => (if Multiplicative.toAdd x.1.1 = 0 then 1 else Multiplicative.ofAdd 1, x.1.2)
    invFun := fun v => ⟨(if v.1 = 1 then 1 else Multiplicative.ofAdd half, v.2), by
      rw [hmem_iff]
      split_ifs
      · left; rfl
      · right; rfl⟩
    left_inv := fun ⟨x, hx⟩ => by
      apply Subtype.ext; apply Prod.ext
      · rcases (hmem_iff x).mp hx with h0 | hh
        · simp [h0]; exact Multiplicative.toAdd.injective h0.symm
        · have hne1 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
          simp [hh, hhalf_ne0, hne1]
          exact Multiplicative.toAdd.injective hh.symm
      · rfl
    right_inv := fun ⟨a, b⟩ => by
      apply Prod.ext
      · have hcases : a = 1 ∨ a = Multiplicative.ofAdd 1 := by revert a; decide
        rcases hcases with rfl | rfl
        · simp
        · have hne1 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
          simp [hne1, hhalf_ne0]
      · rfl
    map_mul' := fun ⟨x, hx⟩ ⟨y, hy⟩ => by
      apply Prod.ext
      · rcases (hmem_iff x).mp hx with hx0 | hxh <;> rcases (hmem_iff y).mp hy with hy0 | hyh
        · simp [hx0, hy0]
        · simp [hx0, hyh, hhalf_ne0]
        · simp [hxh, hy0, hhalf_ne0]
        · change (if Multiplicative.toAdd (x.1 * y.1) = 0 then (1 : Multiplicative (ZMod 2))
            else Multiplicative.ofAdd 1) =
            (if Multiplicative.toAdd x.1 = 0 then 1 else Multiplicative.ofAdd 1) *
            (if Multiplicative.toAdd y.1 = 0 then 1 else Multiplicative.ofAdd 1)
          rw [toAdd_mul, hxh, hyh, h2half]
          simp only [hhalf_ne0, ↓reduceIte]
          decide
      · rfl }⟩

private theorem subgroup_two_pow_mul_two_aut_isPGroup_or_eq_omega1 {k : ℕ} (hk : 2 ≤ k)
    (Q : Subgroup (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2))) :
    IsPGroup 2 (MulAut Q) ∨ Q = omega1TwoPowMulTwo k := by
  let A := Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hA_p : IsPGroup 2 A := by
    refine IsPGroup.of_card (n := k + 1) ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_multiplicative,
      Fintype.card_multiplicative, ZMod.card, ZMod.card, pow_succ]
  have hQ_p : IsPGroup 2 Q := IsPGroup.of_injective hA_p Q.subtype Q.subtype_injective
  let sndHom : A →* Multiplicative (ZMod 2) := MonoidHom.snd _ _
  let C : Subgroup A := sndHom.ker
  have hC_cyc : IsCyclic C := by
    let eC : C ≃* Multiplicative (ZMod (2 ^ k)) :=
      { toFun := fun c => c.1.1
        invFun := fun a => ⟨(a, 1), rfl⟩
        left_inv := fun ⟨⟨_, _⟩, h⟩ => Subtype.ext (Prod.ext rfl h.symm)
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    exact (isCyclic_iff_of_mulEquiv eC).mpr inferInstance
  by_cases hQC : Q ≤ C
  · left
    have hQcyc : IsCyclic Q :=
      isCyclic_of_injective (Subgroup.inclusion hQC) (Subgroup.inclusion_injective hQC)
    exact isPGroup_mulAut_of_isCyclic_isPGroup hQ_p hQcyc
  · -- `¬ Q ≤ C`, so `Q ⊓ C` has index `2` in `Q` and is cyclic of order `2^j`.
    let πQ : Q →* Multiplicative (ZMod 2) := sndHom.comp Q.subtype
    have hπQ_surj : Function.Surjective πQ := by
      have hex : ∃ q ∈ Q, q ∉ C := by
        by_contra h; push Not at h; exact hQC h
      obtain ⟨q, hqQ, hqC⟩ := hex
      have hq2 : q.2 = Multiplicative.ofAdd 1 := by
        have hcases : ∀ b : Multiplicative (ZMod 2), b = 1 ∨ b = Multiplicative.ofAdd 1 := by decide
        rcases hcases q.2 with h1 | h2
        · exact absurd h1 hqC
        · exact h2
      intro b
      have hcases : b = 1 ∨ b = Multiplicative.ofAdd 1 := by revert b; decide
      rcases hcases with rfl | rfl
      · exact ⟨1, map_one πQ⟩
      · exact ⟨⟨q, hqQ⟩, hq2⟩
    have hidx : πQ.ker.index = 2 := by
      rw [Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πQ hπQ_surj).toEquiv,
        Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    have hker_cyc : IsCyclic πQ.ker := by
      let f : πQ.ker →* C :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      exact isCyclic_of_injective f (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun c : C => (c : A)) h)))
    have hker_p : IsPGroup 2 πQ.ker := IsPGroup.of_injective hQ_p πQ.ker.subtype πQ.ker.subtype_injective
    obtain ⟨j, hj⟩ := hker_p.exists_card_eq
    have hQ_card : Nat.card Q = 2 ^ (j + 1) := by
      have hlag := Subgroup.card_mul_index πQ.ker
      rw [hj, hidx, ← pow_succ] at hlag
      exact hlag.symm
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · left
      have hQcyc : IsCyclic Q := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact isCyclic_of_prime_card (by simpa using hQ_card)
      exact isPGroup_mulAut_of_isCyclic_isPGroup hQ_p hQcyc
    · -- `j ≥ 1`: pick `q ∈ Q \ C` and generator `c` of `πQ.ker`.
      obtain ⟨q, hqQ, hqC⟩ : ∃ q ∈ Q, q ∉ C := by
        by_contra h; push Not at h; exact hQC h
      have h2_zmod2 : (2 : ZMod 2) = 0 := by decide
      have hq_sq_mem : (⟨q, hqQ⟩ : Q) ^ 2 ∈ πQ.ker := by
        change (q ^ 2).2 = 1
        rw [sq, Prod.snd_mul]
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, ← two_mul, h2_zmod2, zero_mul, toAdd_one]
      obtain ⟨c, hc_gen⟩ := hker_cyc.exists_generator
      have hc_ord : orderOf c = 2 ^ j := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hc_gen, hj]
      obtain ⟨r, hr⟩ := hc_gen ⟨⟨q, hqQ⟩ ^ 2, hq_sq_mem⟩
      -- Convert `r : ℤ` to `rNat : ℕ` with `c ^ rNat = ⟨q, hqQ⟩ ^ 2`.
      have hrNat : ∃ rNat : ℕ, c ^ rNat = ⟨⟨q, hqQ⟩ ^ 2, hq_sq_mem⟩ := by
        have hpos : 0 < 2 ^ j := pow_pos (by decide) j
        have hnonneg : 0 ≤ r % ((2 ^ j : ℕ) : ℤ) := Int.emod_nonneg r (by positivity)
        refine ⟨(r % ((2 ^ j : ℕ) : ℤ)).toNat, ?_⟩
        rw [← hr]
        change c ^ (r % ((2 ^ j : ℕ) : ℤ)).toNat = c ^ r
        have hdiv : r = ((2 ^ j : ℕ) : ℤ) * (r / ((2 ^ j : ℕ) : ℤ)) + r % ((2 ^ j : ℕ) : ℤ) :=
          (Int.mul_ediv_add_emod r ((2 ^ j : ℕ) : ℤ)).symm
        have hc_pow : c ^ (2 ^ j) = 1 := by rw [← hc_ord]; exact pow_orderOf_eq_one c
        have hc_zpow : c ^ ((2 ^ j : ℕ) : ℤ) = 1 := by rw [zpow_natCast, hc_pow]
        conv_rhs => rw [hdiv, zpow_add, zpow_mul, hc_zpow, one_zpow, one_mul]
        rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg]
      obtain ⟨rNat, hrNat⟩ := hrNat
      by_cases hrodd : Odd rNat
      · -- `q^2` generates `πQ.ker`, so `orderOf ⟨q, hqQ⟩ = 2^(j+1) = |Q|`, hence `Q` is cyclic!
        left
        have hq2_ord : orderOf ((⟨q, hqQ⟩ : Q) ^ 2) = 2 ^ j := by
          have h1 : orderOf (c ^ rNat) = 2 ^ j := by
            rw [orderOf_pow, hc_ord]
            have hcop : Nat.Coprime (2 ^ j) rNat :=
              ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
                Nat.not_even_iff_odd.mpr hrodd (even_iff_two_dvd.mpr h2))).pow_left j
            rw [hcop.gcd_eq_one, Nat.div_one]
          have h2 : orderOf (⟨⟨q, hqQ⟩ ^ 2, hq_sq_mem⟩ : πQ.ker) = 2 ^ j := hrNat ▸ h1
          rwa [← Subgroup.orderOf_coe] at h2
        have hq_ord : orderOf (⟨q, hqQ⟩ : Q) = 2 ^ (j + 1) := by
          have hpow : orderOf ((⟨q, hqQ⟩ : Q) ^ 2) =
              orderOf (⟨q, hqQ⟩ : Q) / Nat.gcd (orderOf (⟨q, hqQ⟩ : Q)) 2 := orderOf_pow _
          rw [hq2_ord] at hpow
          have hdvd_card : orderOf (⟨q, hqQ⟩ : Q) ∣ 2 ^ (j + 1) := by
            rw [← hQ_card]; exact orderOf_dvd_natCard (⟨q, hqQ⟩ : Q)
          have h2_dvd_ord : 2 ∣ orderOf (⟨q, hqQ⟩ : Q) := by
            by_contra hndvd
            have hcop : Nat.Coprime (orderOf (⟨q, hqQ⟩ : Q)) 2 :=
              (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd).symm
            have h1 := Nat.eq_one_of_dvd_one ((hcop.pow_right (j + 1)).gcd_eq_one ▸
              Nat.dvd_gcd dvd_rfl hdvd_card)
            rw [h1, Nat.gcd_one_left, Nat.div_one] at hpow
            have : 2 ^ j ≥ 2 := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hjpos)
            omega
          have hgcd : Nat.gcd (orderOf (⟨q, hqQ⟩ : Q)) 2 = 2 := Nat.gcd_eq_right h2_dvd_ord
          rw [hgcd] at hpow
          have hmul := Nat.div_mul_cancel h2_dvd_ord
          rw [← hpow, ← pow_succ] at hmul
          exact hmul.symm
        have hQcyc : IsCyclic Q := isCyclic_of_orderOf_eq_card (⟨q, hqQ⟩ : Q) (by
          rw [hq_ord, hQ_card])
        exact isPGroup_mulAut_of_isCyclic_isPGroup hQ_p hQcyc
      · -- `Even rNat`: `y = q * c^(-s)` is an involution in `Q \ C`, giving `Q ≃* Z_{2^j} × Z_2`!
        obtain ⟨s, hs⟩ := Nat.not_odd_iff_even.mp hrodd
        let yQ : Q := ⟨q, hqQ⟩ * (c.1 ^ s)⁻¹
        have hyQ_sq : yQ ^ 2 = 1 := by
          have hcomm : Commute (⟨q, hqQ⟩ : Q) (c.1 ^ s)⁻¹ := Commute.all _ _
          rw [hcomm.mul_pow, inv_pow, ← pow_mul, mul_comm s 2, two_mul, ← hs]
          have hcs : (c.1 : Q) ^ rNat = (⟨q, hqQ⟩ : Q) ^ 2 := by
            have := congrArg Subtype.val hrNat
            simpa using this
          rw [hcs, mul_inv_cancel]
        have hyQ_not_ker : yQ ∉ πQ.ker := by
          intro hmem
          have hq_mem : (⟨q, hqQ⟩ : Q) ∈ πQ.ker := by
            have h1 := πQ.ker.mul_mem hmem (πQ.ker.pow_mem c.2 s)
            simpa [yQ, mul_assoc] using h1
          exact hqC hq_mem
        -- Construct `eQ : Multiplicative (ZMod (2 ^ j)) × Multiplicative (ZMod 2) ≃* Q`.
        have : NeZero (2 ^ j) := ⟨pow_ne_zero j (by decide)⟩
        have hc_val_ord : orderOf (c.1 : Q) = 2 ^ j := by
          rwa [Subgroup.orderOf_coe]
        have hc_pow_2j : (c.1 : Q) ^ (2 ^ j) = 1 := by rw [← hc_val_ord]; exact pow_orderOf_eq_one _
        let φ : (Multiplicative (ZMod (2 ^ j)) × Multiplicative (ZMod 2)) →* Q :=
          { toFun := fun p => c.1 ^ (Multiplicative.toAdd p.1).val *
              yQ ^ (Multiplicative.toAdd p.2).val
            map_one' := by simp
            map_mul' := fun p₁ p₂ => by
              have h1 : c.1 ^ (Multiplicative.toAdd (p₁.1 * p₂.1)).val =
                  c.1 ^ (Multiplicative.toAdd p₁.1).val * c.1 ^ (Multiplicative.toAdd p₂.1).val := by
                change c.1 ^ (Multiplicative.toAdd p₁.1 + Multiplicative.toAdd p₂.1).val = _
                rw [ZMod.val_add, pow_mod_of_pow_eq_one_aux hc_pow_2j, pow_add]
              have h2 : yQ ^ (Multiplicative.toAdd (p₁.2 * p₂.2)).val =
                  yQ ^ (Multiplicative.toAdd p₁.2).val * yQ ^ (Multiplicative.toAdd p₂.2).val := by
                change yQ ^ (Multiplicative.toAdd p₁.2 + Multiplicative.toAdd p₂.2).val = _
                rw [ZMod.val_add, pow_mod_of_pow_eq_one_aux hyQ_sq, pow_add]
              change c.1 ^ (Multiplicative.toAdd (p₁.1 * p₂.1)).val *
                  yQ ^ (Multiplicative.toAdd (p₁.2 * p₂.2)).val = _
              rw [h1, h2]
              have hcomm : c.1 ^ (Multiplicative.toAdd p₂.1).val * yQ ^ (Multiplicative.toAdd p₁.2).val =
                  yQ ^ (Multiplicative.toAdd p₁.2).val * c.1 ^ (Multiplicative.toAdd p₂.1).val :=
                mul_comm _ _
              calc _ = c.1 ^ (Multiplicative.toAdd p₁.1).val *
                      (c.1 ^ (Multiplicative.toAdd p₂.1).val * yQ ^ (Multiplicative.toAdd p₁.2).val) *
                      yQ ^ (Multiplicative.toAdd p₂.2).val := by group
                _ = c.1 ^ (Multiplicative.toAdd p₁.1).val *
                      (yQ ^ (Multiplicative.toAdd p₁.2).val * c.1 ^ (Multiplicative.toAdd p₂.1).val) *
                      yQ ^ (Multiplicative.toAdd p₂.2).val := by rw [hcomm]
                _ = _ := by group }
        have hφ_inj : Function.Injective φ := by
          rw [injective_iff_map_eq_one']
          intro p
          constructor
          · intro hp1
            have hp2_0 : Multiplicative.toAdd p.2 = 0 := by
              have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
              rcases h2 (Multiplicative.toAdd p.2) with h0 | h1
              · exact h0
              · exfalso
                apply hyQ_not_ker
                have hEq : yQ = (c.1 ^ (Multiplicative.toAdd p.1).val)⁻¹ := by
                  have : c.1 ^ (Multiplicative.toAdd p.1).val * yQ = 1 := by
                    simpa [φ, h1, ZMod.val_one] using hp1
                  exact eq_inv_of_mul_eq_one_right this
                rw [hEq]
                exact πQ.ker.inv_mem (πQ.ker.pow_mem c.2 _)
            have hc1 : c.1 ^ (Multiplicative.toAdd p.1).val = 1 := by
              simpa [φ, hp2_0] using hp1
            have hdvd : 2 ^ j ∣ (Multiplicative.toAdd p.1).val := by
              have h := orderOf_dvd_of_pow_eq_one hc1
              rwa [hc_val_ord] at h
            have hp1_0 : Multiplicative.toAdd p.1 = 0 := by
              apply (ZMod.val_eq_zero _).mp
              rcases Nat.eq_zero_or_pos (Multiplicative.toAdd p.1).val with h0 | hpos
              · exact h0
              · have := Nat.le_of_dvd hpos hdvd; have := (Multiplicative.toAdd p.1).val_lt; omega
            exact Prod.ext (Multiplicative.toAdd.injective hp1_0)
              (Multiplicative.toAdd.injective hp2_0)
          · intro h; rw [h, map_one]
        let : Fintype Q := Fintype.ofFinite Q
        let eQ : (Multiplicative (ZMod (2 ^ j)) × Multiplicative (ZMod 2)) ≃* Q :=
          MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by
            rw [Fintype.card_prod, Fintype.card_multiplicative, Fintype.card_multiplicative,
              ZMod.card, ZMod.card, ← pow_succ, ← hQ_card, Nat.card_eq_fintype_card]⟩)
        by_cases hj2 : 2 ≤ j
        · left
          have hcard_aut : Nat.card (MulAut Q) = 2 ^ (j + 1) := by
            rw [← card_mulAut_congr eQ]
            exact card_mulAut_two_pow_mul_two hj2
          exact IsPGroup.of_card hcard_aut
        · right
          have hj1 : j = 1 := by omega
          have hQ4 : Nat.card Q = 4 := by rw [hQ_card, hj1]; norm_num
          have hQ_le_om : Q ≤ omega1TwoPowMulTwo k := by
            intro z hz
            obtain ⟨p, hp⟩ := eQ.surjective ⟨z, hz⟩
            have hz2 : (⟨z, hz⟩ : Q) ^ 2 = 1 := by
              rw [← hp, ← map_pow]
              have hp2 : p ^ 2 = 1 := by
                rw [sq]
                apply Prod.ext
                · apply Multiplicative.toAdd.injective
                  rw [Prod.fst_mul, toAdd_mul, ← two_mul]
                  have h20 : (2 : ZMod (2 ^ j)) = 0 := by rw [hj1]; decide
                  rw [h20, zero_mul]
                  rfl
                · apply Multiplicative.toAdd.injective
                  rw [Prod.snd_mul, toAdd_mul, ← two_mul, h2_zmod2, zero_mul]
                  rfl
              rw [hp2, map_one]
            exact congrArg Subtype.val hz2
          obtain ⟨eOm⟩ := omega1TwoPowMulTwo_equiv_kleinFour (by omega : 1 ≤ k)
          have hOm4 : Nat.card (omega1TwoPowMulTwo k) = 4 := by
            rw [Nat.card_congr eOm.toEquiv, Nat.card_eq_fintype_card]; decide
          exact Subgroup.eq_of_le_of_card_ge hQ_le_om (by rw [hQ4, hOm4])

/-- The abelian index-2 subgroup `H_even = {⟨a, b⟩ | 2 ∣ a.val}` of `ModularPGroup 2 n` (`n ≥ 4`),
isomorphic to `Z_{2^(n-2)} × Z_2`, and its involution subgroup `Ω₁(M_{2^n}) ≃* V₄`. -/
private def modularTwoEvenSubgroup (n : ℕ) : Subgroup (ModularPGroup 2 n) where
  carrier := {g | 2 ∣ g.fst.val}
  one_mem' := by change 2 ∣ (0 : ZMod (2 ^ (n - 1))).val; simp
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change 2 ∣ (g₁.fst + g₂.fst * modTwist 2 n g₁.snd).val
    by_cases hn : 3 ≤ n
    · have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (by decide)⟩
      have hdvd : 2 ∣ 2 ^ (n - 1) := dvd_pow_self 2 (by omega)
      let π : ZMod (2 ^ (n - 1)) →+* ZMod 2 := ZMod.castHom hdvd (ZMod 2)
      have hiff : ∀ a : ZMod (2 ^ (n - 1)), 2 ∣ a.val ↔ π a = 0 := fun a => by
        conv_rhs => rw [← ZMod.natCast_zmod_val a]
        rw [map_natCast, ZMod.natCast_eq_zero_iff]
      rw [hiff, map_add, map_mul, (hiff g₁.fst).mp h₁, (hiff g₂.fst).mp h₂, zero_mul, add_zero]
    · have htw : modTwist 2 n g₁.snd = 1 := by simp [modTwist, hn]
      rw [htw, mul_one]
      have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (by decide)⟩
      by_cases hn1 : 2 ≤ n
      · have hdvd : 2 ∣ 2 ^ (n - 1) := dvd_pow_self 2 (by omega)
        let π : ZMod (2 ^ (n - 1)) →+* ZMod 2 := ZMod.castHom hdvd (ZMod 2)
        have hiff : ∀ a : ZMod (2 ^ (n - 1)), 2 ∣ a.val ↔ π a = 0 := fun a => by
          conv_rhs => rw [← ZMod.natCast_zmod_val a]
          rw [map_natCast, ZMod.natCast_eq_zero_iff]
        rw [hiff, map_add, (hiff g₁.fst).mp h₁, (hiff g₂.fst).mp h₂, add_zero]
      · have h0 : n - 1 = 0 := by omega
        have h1 : 2 ^ (n - 1) = 1 := by rw [h0, pow_zero]
        have hval0 : ∀ a : ZMod (2 ^ (n - 1)), a.val = 0 := fun a => by
          have := a.val_lt; omega
        rw [hval0]; exact dvd_zero 2
  inv_mem' {g} hg := by
    change 2 ∣ (-(g.fst * modTwist 2 n (-g.snd))).val
    by_cases hn1 : 2 ≤ n
    · have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (by decide)⟩
      have hdvd : 2 ∣ 2 ^ (n - 1) := dvd_pow_self 2 (by omega)
      let π : ZMod (2 ^ (n - 1)) →+* ZMod 2 := ZMod.castHom hdvd (ZMod 2)
      have hiff : ∀ a : ZMod (2 ^ (n - 1)), 2 ∣ a.val ↔ π a = 0 := fun a => by
        conv_rhs => rw [← ZMod.natCast_zmod_val a]
        rw [map_natCast, ZMod.natCast_eq_zero_iff]
      rw [hiff, map_neg, map_mul, (hiff g.fst).mp hg, zero_mul, neg_zero]
    · have h0 : n - 1 = 0 := by omega
      have h1 : 2 ^ (n - 1) = 1 := by rw [h0, pow_zero]
      have hval0 : ∀ a : ZMod (2 ^ (n - 1)), a.val = 0 := fun a => by
        have := a.val_lt; omega
      rw [hval0]; exact dvd_zero 2

private def modularTwoEvenEquiv {n : ℕ} (hn : 4 ≤ n) :
    modularTwoEvenSubgroup n ≃*
      (Multiplicative (ZMod (2 ^ (n - 2))) × Multiplicative (ZMod 2)) := by
  have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (by decide)⟩
  have : NeZero (2 ^ (n - 2)) := ⟨pow_ne_zero (n - 2) (by decide)⟩
  have h2m : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have htw_even : ∀ (a : ZMod (2 ^ (n - 1))) (b : ZMod 2),
      2 ∣ a.val → a * modTwist 2 n b = a := by
    intro a b ha
    simp only [modTwist, show 3 ≤ n by omega, show (0 : ℕ) < 2 by decide, and_self, ↓reduceIte]
    have hmul0 : a * ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) = 0 := by
      rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      rcases ha with ⟨t, ht⟩
      rw [ht]
      refine ⟨t, ?_⟩
      calc 2 * t * 2 ^ (n - 2) = (2 * 2 ^ (n - 2)) * t := by ring
        _ = 2 ^ (n - 1) * t := by rw [h2m]
    calc a * (1 + (b.val : ZMod (2 ^ (n - 1))) * ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))))
        = a + (b.val : ZMod (2 ^ (n - 1))) * (a * ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1)))) := by ring
      _ = a := by rw [hmul0, mul_zero, add_zero]
  exact
    { toFun := fun g =>
        (Multiplicative.ofAdd ((g.1.fst.val / 2 : ℕ) : ZMod (2 ^ (n - 2))),
         Multiplicative.ofAdd g.1.snd)
      invFun := fun p =>
        ⟨⟨((2 * (Multiplicative.toAdd p.1).val : ℕ) : ZMod (2 ^ (n - 1))),
          Multiplicative.toAdd p.2⟩, by
          change 2 ∣ (((2 * (Multiplicative.toAdd p.1).val : ℕ) : ZMod (2 ^ (n - 1)))).val
          have hlt : 2 * (Multiplicative.toAdd p.1).val < 2 ^ (n - 1) := by
            rw [← h2m]; exact Nat.mul_lt_mul_of_pos_left (Multiplicative.toAdd p.1).val_lt (by decide)
          rw [ZMod.val_natCast_of_lt hlt]
          exact dvd_mul_right 2 _⟩
      left_inv := fun ⟨⟨a, b⟩, ha⟩ => by
        apply Subtype.ext; apply ModularPGroup.ext
        · have hlt : a.val / 2 < 2 ^ (n - 2) := by
            rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2), mul_comm, h2m]
            exact a.val_lt
          change ((2 * (((a.val / 2 : ℕ) : ZMod (2 ^ (n - 2))).val) : ℕ) : ZMod (2 ^ (n - 1))) = a
          rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel' ha, ZMod.natCast_zmod_val]
        · rfl
      right_inv := fun ⟨a, b⟩ => by
        apply Prod.ext
        · apply Multiplicative.toAdd.injective
          have hlt : 2 * (Multiplicative.toAdd a).val < 2 ^ (n - 1) := by
            rw [← h2m]; exact Nat.mul_lt_mul_of_pos_left (Multiplicative.toAdd a).val_lt (by decide)
          change (((((2 * (Multiplicative.toAdd a).val : ℕ) : ZMod (2 ^ (n - 1))).val) / 2 : ℕ) :
              ZMod (2 ^ (n - 2))) = Multiplicative.toAdd a
          rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]
        · rfl
      map_mul' := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ => by
        apply Prod.ext
        · apply Multiplicative.toAdd.injective
          change ((((g₁.fst + g₂.fst * modTwist 2 n g₁.snd).val / 2 : ℕ)) : ZMod (2 ^ (n - 2))) =
            ((g₁.fst.val / 2 : ℕ) : ZMod (2 ^ (n - 2))) + ((g₂.fst.val / 2 : ℕ) : ZMod (2 ^ (n - 2)))
          rw [htw_even g₂.fst g₁.snd hg₂]
          rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
          have hdiv_mod : (g₁.fst + g₂.fst).val = (g₁.fst.val + g₂.fst.val) % (2 ^ (n - 1)) :=
            ZMod.val_add g₁.fst g₂.fst
          rcases hg₁ with ⟨t₁, ht₁⟩
          rcases hg₂ with ⟨t₂, ht₂⟩
          have hdiv1 : g₁.fst.val / 2 = t₁ := by rw [ht₁]; exact Nat.mul_div_right t₁ (by decide)
          have hdiv2 : g₂.fst.val / 2 = t₂ := by rw [ht₂]; exact Nat.mul_div_right t₂ (by decide)
          rw [hdiv1, hdiv2, hdiv_mod, ht₁, ht₂, ← mul_add, ← h2m,
            Nat.mul_mod_mul_left, Nat.mul_div_right _ (by decide)]
          exact Nat.mod_modEq _ _
        · rfl }

private theorem modularTwoGroup_orderOf_of_not_even {n : ℕ} (hn : 4 ≤ n)
    (g : ModularPGroup 2 n) (hodd : ¬ 2 ∣ g.fst.val) :
    orderOf g = 2 ^ (n - 1) := by
  have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (by decide)⟩
  have h2m : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have hgsq : g ^ 2 = ⟨g.fst * (2 + (g.snd.val : ZMod (2 ^ (n - 1))) *
      ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1)))), 0⟩ := by
    rw [sq]
    apply ModularPGroup.ext
    · change g.fst + g.fst * modTwist 2 n g.snd = _
      simp only [modTwist, show 3 ≤ n by omega, show (0 : ℕ) < 2 by decide, and_self, ↓reduceIte]
      ring
    · change g.snd + g.snd = 0
      generalize g.snd = b; fin_cases b <;> decide
  have hpow_zero : ∀ (c : ZMod (2 ^ (n - 1))) (r : ℕ),
      (⟨c, 0⟩ : ModularPGroup 2 n) ^ r = ⟨(r : ZMod (2 ^ (n - 1))) * c, 0⟩ := by
    intro c r
    induction r with
    | zero =>
      apply ModularPGroup.ext
      · change (0 : ZMod (2 ^ (n - 1))) = ((0 : ℕ) : ZMod (2 ^ (n - 1))) * c
        simp
      · rfl
    | succ r ih =>
      rw [pow_succ, ih]
      apply ModularPGroup.ext
      · change ((r : ZMod (2 ^ (n - 1))) * c) + c * modTwist 2 n 0 = _
        have htw0 : modTwist 2 n 0 = 1 := by simp [modTwist]
        rw [htw0]; push_cast; ring
      · change (0 : ZMod 2) + 0 = 0
        simp
  have hpow_hi : g ^ (2 ^ (n - 1)) = 1 := by
    have hmul : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) := h2m
    rw [← hmul, pow_mul, hgsq, hpow_zero]
    apply ModularPGroup.ext
    · change ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) *
          (g.fst * (2 + (g.snd.val : ZMod (2 ^ (n - 1))) * ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))))) = 0
      have h1 : ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) * 2 = 0 := by
        rw [show (2 : ZMod (2 ^ (n - 1))) = ((2 : ℕ) : ZMod (2 ^ (n - 1))) from rfl,
          ← Nat.cast_mul, mul_comm, h2m, ZMod.natCast_self]
      have h2 : ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) *
          ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) = 0 := by
        rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← pow_add]
        exact Nat.pow_dvd_pow 2 (by omega)
      calc _ = g.fst * (((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) * 2) +
            g.fst * (g.snd.val : ZMod (2 ^ (n - 1))) *
              (((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) *
                ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1)))) := by ring
        _ = 0 := by rw [h1, h2]; ring
    · rfl
  have hpow_lo : g ^ (2 ^ (n - 2)) ≠ 1 := by
    have hmul : 2 * 2 ^ (n - 3) = 2 ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
    rw [← hmul, pow_mul, hgsq, hpow_zero]
    intro h1
    have hfst0 : ((2 ^ (n - 3) : ℕ) : ZMod (2 ^ (n - 1))) *
        (g.fst * (2 + (g.snd.val : ZMod (2 ^ (n - 1))) *
          ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))))) = 0 :=
      congrArg ModularPGroup.fst h1
    have hkill : ((2 ^ (n - 3) : ℕ) : ZMod (2 ^ (n - 1))) *
        ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← pow_add]
      exact Nat.pow_dvd_pow 2 (by omega)
    have hsimp : ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) * g.fst = 0 := by
      have h2eq : ((2 ^ (n - 3) : ℕ) : ZMod (2 ^ (n - 1))) * 2 =
          ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) := by
        rw [show (2 : ZMod (2 ^ (n - 1))) = ((2 : ℕ) : ZMod (2 ^ (n - 1))) from rfl,
          ← Nat.cast_mul, mul_comm, hmul]
      calc ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) * g.fst
          = g.fst * (((2 ^ (n - 3) : ℕ) : ZMod (2 ^ (n - 1))) * 2) +
            g.fst * (g.snd.val : ZMod (2 ^ (n - 1))) *
              (((2 ^ (n - 3) : ℕ) : ZMod (2 ^ (n - 1))) *
                ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1)))) := by rw [h2eq, hkill]; ring
        _ = ((2 ^ (n - 3) : ℕ) : ZMod (2 ^ (n - 1))) *
              (g.fst * (2 + (g.snd.val : ZMod (2 ^ (n - 1))) *
                ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))))) := by ring
        _ = 0 := hfst0
    rw [← ZMod.natCast_zmod_val g.fst, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hsimp
    have hsimp' : 2 ^ (n - 2) * 2 ∣ 2 ^ (n - 2) * g.fst.val := by
      rwa [mul_comm (2 ^ (n - 2)) 2, h2m]
    exact hodd ((Nat.mul_dvd_mul_iff_left (pow_pos (by decide) (n - 2))).mp hsimp')
  have hdvd : orderOf g ∣ 2 ^ (n - 1) := orderOf_dvd_of_pow_eq_one hpow_hi
  obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hr_eq' : r = n - 1 := by
    by_contra hne
    have hle : r ≤ n - 2 := by omega
    have hdiv : 2 ^ r ∣ 2 ^ (n - 2) := Nat.pow_dvd_pow 2 hle
    rcases hdiv with ⟨t, ht⟩
    apply hpow_lo
    rw [ht, pow_mul, ← hr_eq, pow_orderOf_eq_one, one_pow]
  rw [hr_eq, hr_eq']

private theorem modularTwoGroup_subgroup_aut_isPGroup_or_omega1 {n : ℕ} (hn : 4 ≤ n)
    (Q : Subgroup (ModularPGroup 2 n)) :
    IsPGroup 2 (MulAut Q) ∨
      Q = (omega1TwoPowMulTwo (n - 2)).map
        ((modularTwoEvenSubgroup n).subtype.comp (modularTwoEvenEquiv hn).symm.toMonoidHom) := by
  let M := ModularPGroup 2 n
  have hM_card : Nat.card M = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, card_modularPGroup (by omega)]
  have hM_p : IsPGroup 2 M := isPGroup_modularPGroup Nat.prime_two (by omega)
  by_cases hQtop : Q = ⊤
  · left
    have e : Q ≃* M := (MulEquiv.subgroupCongr hQtop).trans Subgroup.topEquiv
    have hcard : Nat.card (MulAut Q) = Nat.card (MulAut M) := card_mulAut_congr e
    refine IsPGroup.of_card (n := n) ?_
    rw [hcard]
    have h := card_mulAut_modularPGroup Nat.prime_two (by omega : 3 ≤ n) (fun _ => hn)
    simpa using h
  · by_cases hQeven : Q ≤ modularTwoEvenSubgroup n
    · -- Reduce to `Z_{2^(n-2)} × Z_2` via `modularTwoEvenEquiv hn`!
      let Q' : Subgroup (Multiplicative (ZMod (2 ^ (n - 2))) × Multiplicative (ZMod 2)) :=
        (Q.subgroupOf (modularTwoEvenSubgroup n)).map (modularTwoEvenEquiv hn).toMonoidHom
      have eQQ' : Q ≃* Q' :=
        (Subgroup.subgroupOfEquivOfLe hQeven).symm.trans
          (Subgroup.equivMapOfInjective _ (modularTwoEvenEquiv hn).toMonoidHom
            (modularTwoEvenEquiv hn).injective)
      rcases subgroup_two_pow_mul_two_aut_isPGroup_or_eq_omega1 (by omega : 2 ≤ n - 2) Q' with
        hQp | hQom
      · left
        have hcard : Nat.card (MulAut Q) = Nat.card (MulAut Q') := card_mulAut_congr eQQ'
        obtain ⟨r, hr⟩ := hQp.exists_card_eq
        exact IsPGroup.of_card (hcard.trans hr)
      · right
        ext x
        simp only [Subgroup.mem_map, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          Subgroup.coe_subtype]
        constructor
        · intro hx
          have hx' : modularTwoEvenEquiv hn ⟨x, hQeven hx⟩ ∈ Q' := ⟨⟨x, hQeven hx⟩, hx, rfl⟩
          rw [hQom] at hx'
          exact ⟨modularTwoEvenEquiv hn ⟨x, hQeven hx⟩, hx', by simp⟩
        · rintro ⟨v, hv, rfl⟩
          rw [← hQom] at hv
          rcases hv with ⟨y, hyQ, hyEq⟩
          have heq : (modularTwoEvenEquiv hn).symm v = y := by
            rw [← hyEq]
            exact (modularTwoEvenEquiv hn).symm_apply_apply y
          rw [heq]
          exact hyQ
    · -- `¬ Q ≤ H_even` and `Q ≠ ⊤`: pick `g ∈ Q \ H_even`; `orderOf g = 2^(n-1) = |Q|`, so `Q` is cyclic!
      left
      have hex : ∃ g ∈ Q, ¬ 2 ∣ g.fst.val := by
        by_contra h; push Not at h; exact hQeven h
      obtain ⟨g, hgQ, hodd⟩ := hex
      have hord : orderOf (⟨g, hgQ⟩ : Q) = 2 ^ (n - 1) := by
        rw [← Subgroup.orderOf_coe]
        exact modularTwoGroup_orderOf_of_not_even hn g hodd
      have hdvd : Nat.card Q ∣ 2 ^ n := by
        rw [← hM_card]; exact Subgroup.card_subgroup_dvd_card Q
      obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      have hr_lt : r < n := by
        by_contra hge
        have hreq : r = n := by omega
        exact hQtop (Subgroup.eq_top_of_le_card Q (by rw [hr_eq, hreq, hM_card]))
      have hord_le : 2 ^ (n - 1) ≤ 2 ^ r := by
        rw [← hord, ← hr_eq]
        exact Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard (⟨g, hgQ⟩ : Q))
      have hr_ge : n - 1 ≤ r := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hord_le
      have hr_eq' : r = n - 1 := by omega
      have hQcyc : IsCyclic Q := isCyclic_of_orderOf_eq_card (⟨g, hgQ⟩ : Q) (by
        rw [hord, hr_eq, hr_eq'])
      exact isPGroup_mulAut_of_isCyclic_isPGroup (IsPGroup.of_injective hM_p Q.subtype Q.subtype_injective) hQcyc

/-- `modularTwoEvenSubgroup n` is contained in the centralizer of `Ω₁(M_{2^n})`, and in fact
equals `C_{M_{2^n}}(Ω₁(M_{2^n}))` (both have index `2`, and `M_{2^n}` is non-abelian). -/
private theorem modularTwoEven_eq_centralizer_omega1 {n : ℕ} (hn : 4 ≤ n) :
    let Ω₁ := (omega1TwoPowMulTwo (n - 2)).map
      ((modularTwoEvenSubgroup n).subtype.comp (modularTwoEvenEquiv hn).symm.toMonoidHom)
    modularTwoEvenSubgroup n = Subgroup.centralizer (Ω₁ : Set (ModularPGroup 2 n)) := by
  intro Ω₁
  have hle : modularTwoEvenSubgroup n ≤ Subgroup.centralizer (Ω₁ : Set (ModularPGroup 2 n)) := by
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    rintro y ⟨v, _, rfl⟩
    have hy : ((modularTwoEvenEquiv hn).symm v : ModularPGroup 2 n) ∈ modularTwoEvenSubgroup n :=
      ((modularTwoEvenEquiv hn).symm v).2
    have hcomm : (⟨_, hy⟩ : modularTwoEvenSubgroup n) * ⟨x, hx⟩ =
        ⟨x, hx⟩ * ⟨_, hy⟩ := by
      apply (modularTwoEvenEquiv hn).injective
      rw [map_mul, map_mul, mul_comm]
    exact congrArg Subtype.val hcomm
  refine le_antisymm hle ?_
  by_contra hnot
  have hcard_even : Nat.card (modularTwoEvenSubgroup n) = 2 ^ (n - 1) := by
    rw [Nat.card_congr (modularTwoEvenEquiv hn).toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_multiplicative, Fintype.card_multiplicative,
      ZMod.card, ZMod.card, ← pow_succ]
    congr 1; omega
  have hcard_M : Nat.card (ModularPGroup 2 n) = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, card_modularPGroup (by omega)]
  have hcent_gt : 2 ^ (n - 1) < Nat.card (Subgroup.centralizer (Ω₁ : Set (ModularPGroup 2 n))) := by
    rw [← hcard_even]
    exact lt_of_le_of_ne (Subgroup.card_le_of_le hle) fun heq =>
      hnot (Subgroup.eq_of_le_of_card_ge hle heq.ge).symm.le
  have hcent_dvd : Nat.card (Subgroup.centralizer (Ω₁ : Set (ModularPGroup 2 n))) ∣ 2 ^ n := by
    rw [← hcard_M]; exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hcent_dvd
  have hr_eq_n : r = n := by
    have : n - 1 < r := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hr_eq ▸ hcent_gt)
    omega
  have hcent_top : Subgroup.centralizer (Ω₁ : Set (ModularPGroup 2 n)) = ⊤ :=
    Subgroup.eq_top_of_le_card _ (by rw [hr_eq, hr_eq_n, hcard_M])
  -- Then `⟨0, 1⟩ ∈ Ω₁` is central in `ModularPGroup 2 n`, contradicting `⟨1, 0⟩ * ⟨0, 1⟩ ≠ ⟨0, 1⟩ * ⟨1, 0⟩`!
  have h01_mem : (⟨0, 1⟩ : ModularPGroup 2 n) ∈ Ω₁ := by
    refine ⟨(1, Multiplicative.ofAdd 1), ?_, ?_⟩
    · change ((1 : Multiplicative (ZMod (2 ^ (n - 2)))), Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1
      rw [sq]
      apply Prod.ext
      · simp
      · apply Multiplicative.toAdd.injective
        have h2_zmod2 : (2 : ZMod 2) = 0 := by decide
        rw [Prod.snd_mul, toAdd_mul, ← two_mul, h2_zmod2, zero_mul]
        rfl
    · apply ModularPGroup.ext <;> simp [modularTwoEvenEquiv]
  have hcomm := Subgroup.mem_centralizer_iff.mp
    (hcent_top.symm ▸ Subgroup.mem_top (⟨1, 0⟩ : ModularPGroup 2 n))
    (⟨0, 1⟩ : ModularPGroup 2 n) h01_mem
  have hfst := congrArg ModularPGroup.fst hcomm
  change (0 : ZMod (2 ^ (n - 1))) + 1 * modTwist 2 n 1 = 1 + 0 * modTwist 2 n 0 at hfst
  simp only [zero_add, add_zero, one_mul, zero_mul, modTwist, show 3 ≤ n by omega,
    show (0 : ℕ) < 2 by decide, and_self, ↓reduceIte, ZMod.val_one, Nat.cast_one] at hfst
  have h0 : ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) = 0 := by linear_combination hfst
  have hdvd : 2 ^ (n - 1) ∣ 2 ^ (n - 2) := (ZMod.natCast_eq_zero_iff _ _).mp h0
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
  omega

/-- If `P : Sylow 2 G` is isomorphic to `Z_{2^k} × Z_2` (`k ≥ 2`) or `ModularPGroup 2 n` (`n ≥ 4`),
then `G` automatically has a normal `2`-complement `K ⊴ G` with `K.IsComplement' (P : Subgroup G)`
and `Odd (Nat.card K)`. -/
theorem exists_normal_two_complement_of_sylowTwo_twoPowMulTwo_or_modular
    {G : Type*} [Group G] [Fintype G] (P : Sylow 2 G)
    (hP : (∃ k : ℕ, 2 ≤ k ∧
            Nonempty (P ≃* (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)))) ∨
          (∃ n : ℕ, 4 ≤ n ∧ Nonempty (P ≃* ModularPGroup 2 n))) :
    ∃ K : Subgroup G, K.Normal ∧ K.IsComplement' (P : Subgroup G) ∧ Odd (Nat.card K) := by
  have hFrob : ∀ Q : Subgroup G, IsPGroup 2 Q → Q ≠ ⊥ →
      IsPGroup 2 Q.normalizerMonoidHom.range := by
    intro Q hQp hQne
    by_contra hnot2
    -- Conjugate `Q` into `P` via Sylow's theorem.
    obtain ⟨P', hQleP'⟩ := hQp.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P' P
    let Q' : Subgroup G := Q.map (MulAut.conj g).toMonoidHom
    have hQ'leP : Q' ≤ (P : Subgroup G) := by
      rintro _ ⟨q, hq, rfl⟩
      rw [← hg]; exact ⟨q, hQleP' hq, rfl⟩
    let eQQ' : Q ≃* Q' := Subgroup.equivMapOfInjective Q (MulAut.conj g).toMonoidHom
      (MulAut.conj g).injective
    have hnot2' : ¬ IsPGroup 2 Q'.normalizerMonoidHom.range := by
      intro h2'
      apply hnot2
      have hle : Q.normalizerMonoidHom.range.map (MulAut.congr eQQ').toMonoidHom ≤
          Q'.normalizerMonoidHom.range := by
        rintro _ ⟨_, ⟨⟨n, hn⟩, rfl⟩, rfl⟩
        have hgn : g * n * g⁻¹ ∈ Subgroup.normalizer (Q' : Set G) := by
          rw [Subgroup.mem_normalizer_iff]
          intro z
          constructor
          · rintro ⟨q, hq, rfl⟩
            refine ⟨n * q * n⁻¹, (Subgroup.mem_normalizer_iff.mp hn q).mp hq, ?_⟩
            change g * (n * q * n⁻¹) * g⁻¹ = (g * n * g⁻¹) * (g * q * g⁻¹) * (g * n * g⁻¹)⁻¹
            group
          · rintro ⟨q, hq, hEq⟩
            have hEq' : g * q * g⁻¹ = (g * n * g⁻¹) * z * (g * n * g⁻¹)⁻¹ := hEq
            have h1 : g⁻¹ * z * g ∈ Q := by
              have h2 : n * (g⁻¹ * z * g) * n⁻¹ = q := by
                calc n * (g⁻¹ * z * g) * n⁻¹ = g⁻¹ * ((g * n * g⁻¹) * z * (g * n * g⁻¹)⁻¹) * g := by group
                  _ = g⁻¹ * (g * q * g⁻¹) * g := by rw [← hEq']
                  _ = q := by group
              exact (Subgroup.mem_normalizer_iff.mp hn (g⁻¹ * z * g)).mpr (h2.symm ▸ hq)
            exact ⟨g⁻¹ * z * g, h1, by change g * (g⁻¹ * z * g) * g⁻¹ = z; group⟩
        refine ⟨⟨g * n * g⁻¹, hgn⟩, ?_⟩
        apply MulEquiv.ext
        intro q'
        obtain ⟨q, rfl⟩ := eQQ'.surjective q'
        apply Subtype.ext
        simp only [MulEquiv.coe_toMonoidHom, MulAut.congr_apply, MulEquiv.trans_apply,
          MulEquiv.symm_apply_apply]
        change (g * n * g⁻¹) * (g * q.1 * g⁻¹) * (g * n * g⁻¹)⁻¹ = g * (n * q.1 * n⁻¹) * g⁻¹
        group
      let f : Q.normalizerMonoidHom.range →* Q'.normalizerMonoidHom.range :=
        { toFun := fun φ => ⟨MulAut.congr eQQ' φ.1, hle ⟨φ.1, φ.2, rfl⟩⟩
          map_one' := Subtype.ext (map_one (MulAut.congr eQQ'))
          map_mul' := fun x y => Subtype.ext (map_mul (MulAut.congr eQQ') x.1 y.1) }
      exact IsPGroup.of_injective h2' f
        (fun _ _ h => Subtype.ext ((MulAut.congr eQQ').injective (congrArg Subtype.val h)))
    have hnotAut : ¬ IsPGroup 2 (MulAut Q') := fun h =>
      hnot2' (IsPGroup.of_injective h Q'.normalizerMonoidHom.range.subtype
        Q'.normalizerMonoidHom.range.subtype_injective)
    -- Extract the common structure: `Q' ≃* V₄`, `P ≤ N_G(Q')`, and `S := P ⊓ C_G(Q') ≃* Z_{2^m} × Z_2` (`m ≥ 2`).
    have hStruct : Nonempty (Q' ≃* KleinFour) ∧ (P : Subgroup G) ≤ Subgroup.normalizer (Q' : Set G) ∧
        ∃ m : ℕ, 2 ≤ m ∧
          Nonempty ((P.1 ⊓ Subgroup.centralizer (Q' : Set G) : Subgroup G) ≃*
            (Multiplicative (ZMod (2 ^ m)) × Multiplicative (ZMod 2))) := by
      rcases hP with ⟨k, hk, ⟨eP⟩⟩ | ⟨n, hn, ⟨eP⟩⟩
      · let Q_A := (Q'.subgroupOf P.1).map eP.toMonoidHom
        have eQ'QA : Q' ≃* Q_A :=
          (Subgroup.subgroupOfEquivOfLe hQ'leP).symm.trans
            (Subgroup.equivMapOfInjective _ eP.toMonoidHom eP.injective)
        rcases subgroup_two_pow_mul_two_aut_isPGroup_or_eq_omega1 hk Q_A with h2QA | hQA_om
        · exfalso
          apply hnotAut
          obtain ⟨r, hr⟩ := h2QA.exists_card_eq
          exact IsPGroup.of_card ((card_mulAut_congr eQ'QA).trans hr)
        · obtain ⟨eOm⟩ := omega1TwoPowMulTwo_equiv_kleinFour (by omega : 1 ≤ k)
          have hP_comm : ∀ x ∈ (P : Subgroup G), ∀ y ∈ (P : Subgroup G), x * y = y * x := fun x hx y hy => by
            have h := congrArg (fun z : P => (z : G))
              (eP.injective (by rw [map_mul, map_mul, mul_comm] : eP (⟨x, hx⟩ * ⟨y, hy⟩) = eP (⟨y, hy⟩ * ⟨x, hx⟩)))
            exact h
          have hP_cent : (P : Subgroup G) ≤ Subgroup.centralizer (Q' : Set G) := fun x hx =>
            Subgroup.mem_centralizer_iff.mpr fun q hq => hP_comm q (hQ'leP hq) x hx
          have hP_norm : (P : Subgroup G) ≤ Subgroup.normalizer (Q' : Set G) := fun x hx => by
            rw [Subgroup.mem_normalizer_iff]
            intro q
            constructor
            · intro hq
              have hcomm : x * q = q * x := hP_comm x hx q (hQ'leP hq)
              simpa [hcomm] using hq
            · intro hxq
              have hxqP : x * q * x⁻¹ ∈ (P : Subgroup G) := hQ'leP hxq
              have hqP : q ∈ (P : Subgroup G) := by
                have h := P.1.mul_mem (P.1.mul_mem (P.1.inv_mem hx) hxqP) hx
                simpa [mul_assoc] using h
              have hcomm : x * q = q * x := hP_comm x hx q hqP
              simpa [hcomm] using hxq
          have hinf_eq : (P.1 ⊓ Subgroup.centralizer (Q' : Set G) : Subgroup G) = P.1 :=
            inf_eq_left.mpr hP_cent
          exact ⟨⟨eQ'QA.trans ((MulEquiv.subgroupCongr hQA_om).trans eOm)⟩, hP_norm,
            k, hk, ⟨(MulEquiv.subgroupCongr hinf_eq).trans eP⟩⟩
      · let Q_M := (Q'.subgroupOf P.1).map eP.toMonoidHom
        have eQ'QM : Q' ≃* Q_M :=
          (Subgroup.subgroupOfEquivOfLe hQ'leP).symm.trans
            (Subgroup.equivMapOfInjective _ eP.toMonoidHom eP.injective)
        rcases modularTwoGroup_subgroup_aut_isPGroup_or_omega1 hn Q_M with h2QM | hQM_om
        · exfalso
          apply hnotAut
          obtain ⟨r, hr⟩ := h2QM.exists_card_eq
          exact IsPGroup.of_card ((card_mulAut_congr eQ'QM).trans hr)
        · obtain ⟨eOm⟩ := omega1TwoPowMulTwo_equiv_kleinFour (by omega : 1 ≤ n - 2)
          have eQM_om : Q_M ≃* omega1TwoPowMulTwo (n - 2) :=
            (MulEquiv.subgroupCongr hQM_om).trans
              (Subgroup.equivMapOfInjective (omega1TwoPowMulTwo (n - 2))
                ((modularTwoEvenSubgroup n).subtype.comp (modularTwoEvenEquiv hn).symm.toMonoidHom)
                ((modularTwoEvenSubgroup n).subtype_injective.comp (modularTwoEvenEquiv hn).symm.injective)).symm
          -- `Q_M` is characteristic in `M` (`{x | x^2 = 1}`), hence normal in `M`, so `P ≤ N_G(Q')`!
          have hQM_sq : ∀ x : ModularPGroup 2 n, x ∈ Q_M ↔ x ^ 2 = 1 := by
            intro x
            rw [hQM_om]
            constructor
            · rintro ⟨v, hv, rfl⟩
              have h1 : ((modularTwoEvenSubgroup n).subtype.comp (modularTwoEvenEquiv hn).symm.toMonoidHom v) ^ 2 = 1 := by
                rw [← map_pow, hv, map_one]
              exact h1
            · intro hx2
              have hx_even : x ∈ modularTwoEvenSubgroup n := by
                by_contra hodd
                have hord := modularTwoGroup_orderOf_of_not_even hn x hodd
                have hd := orderOf_dvd_of_pow_eq_one hx2
                rw [hord] at hd
                have h8 : 8 ≤ 2 ^ (n - 1) :=
                  le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
                have := Nat.le_of_dvd (by decide) hd
                omega
              refine ⟨modularTwoEvenEquiv hn ⟨x, hx_even⟩, ?_, ?_⟩
              · change (modularTwoEvenEquiv hn ⟨x, hx_even⟩) ^ 2 = 1
                rw [← map_pow]
                have h1 : (⟨x, hx_even⟩ : modularTwoEvenSubgroup n) ^ 2 = 1 := Subtype.ext hx2
                rw [h1, map_one]
              · simp
          have hP_norm : (P : Subgroup G) ≤ Subgroup.normalizer (Q' : Set G) := by
            intro x hxP
            rw [Subgroup.mem_normalizer_iff]
            intro z
            constructor
            · intro hz
              have hxzP : x * z * x⁻¹ ∈ (P : Subgroup G) :=
                P.1.mul_mem (P.1.mul_mem hxP (hQ'leP hz)) (P.1.inv_mem hxP)
              have hz_sq : eP ⟨z, hQ'leP hz⟩ ^ 2 = 1 := (hQM_sq _).mp ⟨⟨z, hQ'leP hz⟩, hz, rfl⟩
              have hxz_sq : eP ⟨x * z * x⁻¹, hxzP⟩ ^ 2 = 1 := by
                have h1 : (⟨x * z * x⁻¹, hxzP⟩ : P) = ⟨x, hxP⟩ * ⟨z, hQ'leP hz⟩ * ⟨x, hxP⟩⁻¹ :=
                  Subtype.ext rfl
                rw [h1, map_mul, map_mul, map_inv, conj_pow, hz_sq]; group
              have hmemQM : eP ⟨x * z * x⁻¹, hxzP⟩ ∈ Q_M := (hQM_sq _).mpr hxz_sq
              rcases hmemQM with ⟨y, hyQ', hyEq⟩
              have hyval : (y : G) = x * z * x⁻¹ := congrArg Subtype.val (eP.injective hyEq)
              exact hyval ▸ hyQ'
            · intro hxz
              have hxzP : x * z * x⁻¹ ∈ (P : Subgroup G) := hQ'leP hxz
              have hzP : z ∈ (P : Subgroup G) := by
                have h := P.1.mul_mem (P.1.mul_mem (P.1.inv_mem hxP) hxzP) hxP
                simpa [mul_assoc] using h
              have hxz_sq : eP ⟨x * z * x⁻¹, hxzP⟩ ^ 2 = 1 := (hQM_sq _).mp ⟨⟨x * z * x⁻¹, hxzP⟩, hxz, rfl⟩
              have hz_sq : eP ⟨z, hzP⟩ ^ 2 = 1 := by
                have h1 : (⟨z, hzP⟩ : P) = ⟨x, hxP⟩⁻¹ * ⟨x * z * x⁻¹, hxzP⟩ * ⟨x, hxP⟩ :=
                  Subtype.ext (by change z = x⁻¹ * (x * z * x⁻¹) * x; group)
                rw [h1, map_mul, map_mul, map_inv]
                calc ((eP ⟨x, hxP⟩)⁻¹ * eP ⟨x * z * x⁻¹, hxzP⟩ * eP ⟨x, hxP⟩) ^ 2
                    = (eP ⟨x, hxP⟩)⁻¹ * (eP ⟨x * z * x⁻¹, hxzP⟩ ^ 2) * eP ⟨x, hxP⟩ := by
                      rw [sq, sq]; group
                  _ = 1 := by rw [hxz_sq]; group
              have hmemQM : eP ⟨z, hzP⟩ ∈ Q_M := (hQM_sq _).mpr hz_sq
              rcases hmemQM with ⟨y, hyQ', hyEq⟩
              have hyval : (y : G) = z := congrArg Subtype.val (eP.injective hyEq)
              exact hyval ▸ hyQ'
          -- `P ⊓ C_G(Q')` corresponds under `eP` to `C_M(Q_M) = modularTwoEvenSubgroup n ≃* Z_{2^(n-2)} × Z_2`!
          have hcent_eq : (P.1 ⊓ Subgroup.centralizer (Q' : Set G)).subgroupOf P.1 =
              (modularTwoEvenSubgroup n).comap eP.toMonoidHom := by
            rw [modularTwoEven_eq_centralizer_omega1 hn]
            ext ⟨x, hxP⟩
            simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf, hxP, true_and,
              Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, Subgroup.mem_centralizer_iff,
              SetLike.mem_coe]
            constructor
            · intro hx y hy
              rw [← hQM_om] at hy
              rcases hy with ⟨q, hqQ', rfl⟩
              change eP q * eP ⟨x, hxP⟩ = eP ⟨x, hxP⟩ * eP q
              rw [← map_mul, ← map_mul]
              exact congrArg eP (Subtype.ext (hx q.1 hqQ'))
            · intro hx q hqQ'
              have hqM : eP ⟨q, hQ'leP hqQ'⟩ ∈ (omega1TwoPowMulTwo (n - 2)).map
                  ((modularTwoEvenSubgroup n).subtype.comp (modularTwoEvenEquiv hn).symm.toMonoidHom) :=
                hQM_om ▸ ⟨⟨q, hQ'leP hqQ'⟩, hqQ', rfl⟩
              have hcomm := hx _ hqM
              rw [← map_mul, ← map_mul] at hcomm
              exact congrArg Subtype.val (eP.injective hcomm)
          let eS : (P.1 ⊓ Subgroup.centralizer (Q' : Set G) : Subgroup G) ≃*
              (Multiplicative (ZMod (2 ^ (n - 2))) × Multiplicative (ZMod 2)) :=
            ((Subgroup.subgroupOfEquivOfLe inf_le_left).symm.trans
              (MulEquiv.subgroupCongr hcent_eq)).trans
              ({ toFun := fun x => modularTwoEvenEquiv hn ⟨eP x.1, x.2⟩
                 invFun := fun v => ⟨eP.symm ((modularTwoEvenEquiv hn).symm v).1, by
                   change eP (eP.symm _) ∈ modularTwoEvenSubgroup n
                   rw [eP.apply_symm_apply]; exact ((modularTwoEvenEquiv hn).symm v).2⟩
                 left_inv := fun x => Subtype.ext (by
                   simp only [(modularTwoEvenEquiv hn).symm_apply_apply, eP.symm_apply_apply])
                 right_inv := fun v => by
                   change modularTwoEvenEquiv hn ⟨eP (eP.symm ((modularTwoEvenEquiv hn).symm v).1), _⟩ = v
                   have h1 : (⟨eP (eP.symm ((modularTwoEvenEquiv hn).symm v).1), by
                       rw [eP.apply_symm_apply]; exact ((modularTwoEvenEquiv hn).symm v).2⟩ :
                       modularTwoEvenSubgroup n) = (modularTwoEvenEquiv hn).symm v :=
                     Subtype.ext (eP.apply_symm_apply _)
                   rw [h1, (modularTwoEvenEquiv hn).apply_symm_apply]
                 map_mul' := fun x y => by
                   rw [← map_mul]
                   congr 1
                   apply Subtype.ext
                   exact map_mul eP x.1 y.1 })
          exact ⟨⟨eQ'QM.trans (eQM_om.trans eOm)⟩, hP_norm, n - 2, by omega, ⟨eS⟩⟩
    obtain ⟨⟨eV4⟩, hP_norm, m, hm2, ⟨eS⟩⟩ := hStruct
    -- Now apply Frattini's argument to `C ⊴ N` (`N = N_G(Q')`, `C = C_G(Q')`, Sylow `2`-subgroup `S = P ⊓ C`)!
    let N : Subgroup G := Subgroup.normalizer (Q' : Set G)
    let C_N : Subgroup N := Q'.normalizerMonoidHom.ker
    have hC_N_norm : C_N.Normal := inferInstance
    let S_G : Subgroup G := P.1 ⊓ Subgroup.centralizer (Q' : Set G)
    let S_C : Subgroup C_N :=
      { carrier := {x | x.1.1 ∈ P.1}
        one_mem' := P.1.one_mem
        mul_mem' := fun hx hy => P.1.mul_mem hx hy
        inv_mem' := fun hx => P.1.inv_mem hx }
    -- Show `S_C` is a Sylow `2`-subgroup of `C_N` (`Nat.card S_C = |S_G|`, `¬ 2 ∣ S_C.index`).
    have hSC_p : IsPGroup 2 S_C := by
      let f : S_C →* (P : Subgroup G) :=
        { toFun := fun x => ⟨x.1.1.1, x.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      exact IsPGroup.of_injective P.2 f
        (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun p : (P : Subgroup G) => (p : G)) h))))
    have hSC_idx_odd : ¬ 2 ∣ S_C.index := by
      -- `[C_N : S_C] = [C_N : P_N ⊓ C_N]` divides `[N : P_N]` which divides `[G : P]`, odd!
      let P_N : Subgroup N := P.1.subgroupOf N
      have hPN_idx_odd : ¬ 2 ∣ P_N.index := by
        have hdvd : P_N.index ∣ (P : Subgroup G).index := by
          have h1 := Subgroup.card_mul_index P_N
          have h2 := Subgroup.card_mul_index (P : Subgroup G)
          have hcardPN : Nat.card P_N = Nat.card (P : Subgroup G) :=
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP_norm).toEquiv
          rw [hcardPN] at h1
          have hN_dvd : Nat.card N ∣ Nat.card G := Subgroup.card_subgroup_dvd_card N
          rw [← h1, ← h2] at hN_dvd
          exact (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp hN_dvd
        intro h2; exact P.not_dvd_index (h2.trans hdvd)
      have hSC_eq_inf : Nat.card S_C = Nat.card (P_N ⊓ C_N : Subgroup N) := by
        let e : S_C ≃ (P_N ⊓ C_N : Subgroup N) :=
          { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
            invFun := fun y => ⟨⟨y.1, y.2.2⟩, y.2.1⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Nat.card_congr e
      have hidx_dvd : S_C.index ∣ P_N.index := by
        have hcard_q : Nat.card (C_N ⧸ S_C) ∣ Nat.card (N ⧸ P_N) := by
          have hlag1 := Subgroup.card_mul_index S_C
          rw [Subgroup.index_eq_card] at hlag1
          have hcard_sup : Nat.card (P_N ⊔ C_N : Subgroup N) * Nat.card (P_N ⊓ C_N : Subgroup N) =
              Nat.card P_N * Nat.card C_N := by
            have h1 := Subgroup.card_mul_index (C_N.subgroupOf (P_N ⊔ C_N))
            have h2 := Subgroup.card_mul_index (C_N.subgroupOf P_N)
            have hq : Nat.card ((P_N ⊔ C_N : Subgroup N) ⧸ C_N.subgroupOf (P_N ⊔ C_N)) =
                Nat.card (P_N ⧸ C_N.subgroupOf P_N) :=
              (Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalQuotient P_N C_N).toEquiv).symm
            rw [Subgroup.index_eq_card, hq, ← Subgroup.index_eq_card] at h1
            have hc1 : Nat.card (C_N.subgroupOf (P_N ⊔ C_N)) = Nat.card C_N :=
              Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
            have hc2 : Nat.card (C_N.subgroupOf P_N) = Nat.card (P_N ⊓ C_N : Subgroup N) := by
              let e : C_N.subgroupOf P_N ≃ (P_N ⊓ C_N : Subgroup N) :=
                { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
                  invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              exact Nat.card_congr e
            rw [hc1] at h1
            rw [hc2] at h2
            calc Nat.card (P_N ⊔ C_N : Subgroup N) * Nat.card (P_N ⊓ C_N : Subgroup N)
                = (Nat.card C_N * (C_N.subgroupOf P_N).index) * Nat.card (P_N ⊓ C_N : Subgroup N) := by rw [← h1]
              _ = Nat.card C_N * (Nat.card (P_N ⊓ C_N : Subgroup N) * (C_N.subgroupOf P_N).index) := by ring
              _ = Nat.card C_N * Nat.card P_N := by rw [h2]
              _ = Nat.card P_N * Nat.card C_N := mul_comm _ _
          have hdvd_sup : Nat.card (P_N ⊔ C_N : Subgroup N) ∣ Nat.card N :=
            Subgroup.card_subgroup_dvd_card _
          have hlagN := Subgroup.card_mul_index P_N
          rw [Subgroup.index_eq_card] at hlagN
          rw [← hSC_eq_inf] at hcard_sup
          rw [← hlag1] at hcard_sup
          have hmul : Nat.card (P_N ⊔ C_N : Subgroup N) = Nat.card P_N * Nat.card (C_N ⧸ S_C) :=
            Nat.eq_of_mul_eq_mul_right Nat.card_pos (by
              calc Nat.card (P_N ⊔ C_N : Subgroup N) * Nat.card S_C
                  = Nat.card P_N * (Nat.card S_C * Nat.card (C_N ⧸ S_C)) := hcard_sup
                _ = (Nat.card P_N * Nat.card (C_N ⧸ S_C)) * Nat.card S_C := by ring)
          rw [hmul, ← hlagN] at hdvd_sup
          exact (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp hdvd_sup
        rwa [Subgroup.index_eq_card, Subgroup.index_eq_card]
      intro h2; exact hPN_idx_odd (h2.trans hidx_dvd)
    let S_syl_C : Sylow 2 C_N :=
      { toSubgroup := S_C
        isPGroup' := hSC_p
        is_maximal' := fun {T} hTp hle => by
          refine le_antisymm ?_ hle
          have hcard_le : Nat.card T ≤ Nat.card S_C := by
            obtain ⟨a, ha⟩ := hSC_p.exists_card_eq
            obtain ⟨b, hb⟩ := hTp.exists_card_eq
            have hlag := Subgroup.card_mul_index S_C
            have hdT : Nat.card T ∣ Nat.card C_N := Subgroup.card_subgroup_dvd_card T
            rw [← hlag, ha, hb] at hdT
            have hcop : Nat.Coprime (2 ^ b) S_C.index :=
              (Nat.prime_two.coprime_iff_not_dvd.mpr hSC_idx_odd).pow_left b
            have hdvd : 2 ^ b ∣ 2 ^ a := hcop.dvd_of_dvd_mul_right hdT
            rw [ha, hb]
            exact Nat.le_of_dvd (pow_pos (by decide) a) hdvd
          exact (Subgroup.eq_of_le_of_card_ge hle hcard_le).symm.le }
    -- Apply Frattini's argument: `N = N_N(S_C.map C_N.subtype) ⊔ C_N`.
    have hFrat := Sylow.normalizer_sup_eq_top S_syl_C
    -- Since `|Aut Q'| = 6` and `¬ IsPGroup 2 (Q'.normalizerMonoidHom.range)`, `3 ∣ |Q'.normalizerMonoidHom.range|`!
    have h3_dvd_range : 3 ∣ Nat.card Q'.normalizerMonoidHom.range := by
      have hdvd6 : Nat.card Q'.normalizerMonoidHom.range ∣ 6 := by
        have h := Subgroup.card_subgroup_dvd_card Q'.normalizerMonoidHom.range
        rwa [card_mulAut_congr eV4, card_mulAut_kleinFour] at h
      have hle6 : Nat.card Q'.normalizerMonoidHom.range ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
      have hpos : 0 < Nat.card Q'.normalizerMonoidHom.range := Nat.card_pos
      interval_cases h : Nat.card Q'.normalizerMonoidHom.range
      · exact absurd (IsPGroup.of_card (n := 0) (by simpa using h)) hnot2'
      · exact absurd (IsPGroup.of_card (n := 1) (by simpa using h)) hnot2'
      · exact dvd_rfl
      · exact absurd hdvd6 (by decide)
      · exact absurd hdvd6 (by decide)
      · decide
    -- Pick an element `α ∈ Q'.normalizerMonoidHom.range` of order `3` by Cauchy's theorem.
    let instF : Fintype Q'.normalizerMonoidHom.range := Fintype.ofFinite _
    obtain ⟨α, hα_ord⟩ := @exists_prime_orderOf_dvd_card _ _ instF 3 ⟨by decide⟩
      (by rwa [← @Nat.card_eq_fintype_card _ instF])
    -- Lift `α` to an element `y ∈ N_N(S_C.map C_N.subtype)` via Frattini!
    have hS_map_eq : ((S_syl_C : Subgroup C_N).map C_N.subtype).map N.subtype = S_G := by
      ext z
      simp only [Subgroup.mem_map, Subgroup.coe_subtype, S_G, Subgroup.mem_inf]
      constructor
      · rintro ⟨_, ⟨⟨⟨w, hwN⟩, hwC⟩, hwP, rfl⟩, rfl⟩
        have hwC' : w ∈ Subgroup.centralizer (Q' : Set G) := by
          have h := Subgroup.normalizerMonoidHom_ker (H := Q')
          have hwC1 : (⟨w, hwN⟩ : N) ∈ Q'.normalizerMonoidHom.ker := hwC
          rw [h] at hwC1
          exact hwC1
        exact ⟨hwP, hwC'⟩
      · rintro ⟨hzP, hzC⟩
        have hzC' : (⟨z, hP_norm hzP⟩ : N) ∈ C_N := by
          change (⟨z, hP_norm hzP⟩ : N) ∈ Q'.normalizerMonoidHom.ker
          rw [Subgroup.normalizerMonoidHom_ker]
          exact hzC
        exact ⟨⟨z, hP_norm hzP⟩, ⟨⟨⟨z, hP_norm hzP⟩, hzC'⟩, hzP, rfl⟩, rfl⟩
    obtain ⟨x_N, hx_N⟩ := α.2
    have hx_mem : x_N ∈ C_N ⊔ Subgroup.normalizer (((S_syl_C : Subgroup C_N).map C_N.subtype : Subgroup N) : Set N) := by
      rw [sup_comm]
      exact hFrat.symm ▸ Subgroup.mem_top x_N
    -- Since `C_N ⊴ N`, `x_N = c_N * y_N` with `c_N ∈ C_N` and `y_N ∈ N_N(S_N)`.
    obtain ⟨c_N, hc_N, y_N, hy_N, hxyc⟩ :=
      (mem_sup_iff_mul_of_norm (fun _ _ c hc => hC_N_norm.conj_mem c hc _)).mp hx_mem
    have hy_act : Q'.normalizerMonoidHom y_N = α.1 := by
      have hc1 : Q'.normalizerMonoidHom c_N = 1 := hc_N
      rw [← hx_N, hxyc, map_mul, hc1, one_mul]
    have hy_norm_SG : y_N.1 ∈ Subgroup.normalizer (S_G : Set G) := by
      rw [← hS_map_eq, Subgroup.mem_normalizer_iff]
      intro z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨y_N * w * y_N⁻¹, (Subgroup.mem_normalizer_iff.mp hy_N w).mp hw, rfl⟩
      · rintro ⟨w, hw, hEq⟩
        have hw' : y_N⁻¹ * w * y_N ∈ (S_syl_C : Subgroup C_N).map C_N.subtype :=
          (Subgroup.mem_normalizer_iff.mp hy_N (y_N⁻¹ * w * y_N)).mpr (by
            have hconj : y_N * (y_N⁻¹ * w * y_N) * y_N⁻¹ = w := by group
            rwa [hconj])
        refine ⟨y_N⁻¹ * w * y_N, hw', ?_⟩
        change (y_N.1)⁻¹ * w.1 * y_N.1 = z
        have h1 : y_N.1 * z * y_N.1⁻¹ = w.1 := hEq.symm
        rw [← h1]; group
    -- Conjugation by `y_N.1` on `S_G` has order divisible by `3` (since it restricts to `α` on `Q' ≤ S_G`)!
    have hQ'_le_SG : Q' ≤ S_G := le_inf hQ'leP (fun q hq => by
      rw [Subgroup.mem_centralizer_iff]
      intro q' hq'
      have hcomm : eV4 ⟨q', hq'⟩ * eV4 ⟨q, hq⟩ = eV4 ⟨q, hq⟩ * eV4 ⟨q', hq'⟩ := mul_comm _ _
      rw [← map_mul, ← map_mul] at hcomm
      exact congrArg Subtype.val (eV4.injective hcomm))
    set β : MulAut S_G := S_G.normalizerMonoidHom ⟨y_N.1, hy_norm_SG⟩
    have h3_dvd_ordβ : 3 ∣ orderOf β := by
      have hα_pow : α.1 ^ orderOf β = 1 := by
        apply MulEquiv.ext
        intro q
        have hβpow : β ^ orderOf β = 1 := pow_orderOf_eq_one β
        have hact_pow : ∀ r : ℕ, ((α.1 ^ r) q : G) = ((β ^ r) ⟨q.1, hQ'_le_SG q.2⟩ : G) := by
          intro r
          induction r with
          | zero => rfl
          | succ r ihr =>
            rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply]
            have h1 : (α.1 ((α.1 ^ r) q) : G) = y_N.1 * ((α.1 ^ r) q : G) * y_N.1⁻¹ := by
              rw [← hy_act]; rfl
            rw [h1, ihr]; rfl
        apply Subtype.ext
        rw [hact_pow (orderOf β), hβpow]
        rfl
      have hord_α : orderOf α.1 = 3 := by rwa [Subgroup.orderOf_coe]
      rw [← hord_α]
      exact orderOf_dvd_of_pow_eq_one hα_pow
    have h3_dvd_autS : 3 ∣ Nat.card (MulAut S_G) :=
      h3_dvd_ordβ.trans (orderOf_dvd_natCard β)
    rw [card_mulAut_congr eS, card_mulAut_two_pow_mul_two hm2] at h3_dvd_autS
    have h3_dvd_2 : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3_dvd_autS
    exact absurd h3_dvd_2 (by decide)
  -- Apply Frobenius's normal `2`-complement theorem!
  obtain ⟨K, hKnorm, hKQ_p, hKodd⟩ := exists_normal_complement_of_forall_normalizer_isPGroup hFrob
  refine ⟨K, hKnorm, isComplement'_of_normal_pComplement hKQ_p hKodd P, ?_⟩
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact hKodd

/-! ### Disjoint normalizer-towers and cyclic-maximal Sylow `2`-subgroup bounds -/

/-! #### Disjoint normalizer-tower framework (`localTower` and `normalSylowTwoTower`) -/

private theorem normal_of_index_eq_two {G : Type*} [Group G] {A : Subgroup G}
    (hidx : A.index = 2) : A.Normal := by
  constructor
  intro a ha g
  by_cases hg : g ∈ A
  · exact A.mul_mem (A.mul_mem hg ha) (A.inv_mem hg)
  · classical
    by_contra hna
    have hcard : Nat.card (G ⧸ A) = 2 := by rw [← Subgroup.index_eq_card, hidx]
    have hfin : Finite (G ⧸ A) := Nat.finite_of_card_ne_zero (by omega)
    let : Fintype (G ⧸ A) := Fintype.ofFinite _
    have htwo : ∀ x : G ⧸ A, x = QuotientGroup.mk (1 : G) ∨ x = QuotientGroup.mk g := by
      have hgne : (QuotientGroup.mk g : G ⧸ A) ≠ QuotientGroup.mk (1 : G) := by
        intro h1
        have hmem : g⁻¹ * 1 ∈ A := QuotientGroup.eq.mp h1
        exact hg (by simpa using A.inv_mem hmem)
      have hsub : ({QuotientGroup.mk (1 : G), QuotientGroup.mk g} : Finset (G ⧸ A)) = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_pair hgne.symm, ← Nat.card_eq_fintype_card, hcard]
      intro x
      have hx : x ∈ ({QuotientGroup.mk (1 : G), QuotientGroup.mk g} : Finset (G ⧸ A)) :=
        hsub.symm ▸ Finset.mem_univ x
      simpa using hx
    rcases htwo (QuotientGroup.mk (g * a * g⁻¹)) with h1 | h2
    · have hmem : (g * a * g⁻¹)⁻¹ * 1 ∈ A := QuotientGroup.eq.mp h1
      exact hna (by simpa using A.inv_mem hmem)
    · have hmem : g⁻¹ * (g * a * g⁻¹) ∈ A := QuotientGroup.eq.mp h2.symm
      have hag : a * g⁻¹ ∈ A := by simpa [mul_assoc] using hmem
      have hg_inv : g⁻¹ ∈ A := by
        have h := A.mul_mem (A.inv_mem ha) hag
        simpa [mul_assoc] using h
      exact hg (by simpa using A.inv_mem hg_inv)

private def localTower {G : Type*} [Group G] (Q : Subgroup G) : Set (Subgroup G) :=
  {M : Subgroup G | Q ≤ M ∧ M ≤ Subgroup.normalizer (Q : Set G) ∧ Odd (Q.subgroupOf M).index}

private def normalSylowTwoTower {G : Type*} [Group G] (Q : Subgroup G) : Set (Subgroup G) :=
  {M : Subgroup G | ∃ g : G, M ∈ localTower (Q.map (MulAut.conj g).toMonoidHom)}

private theorem eq_of_mem_localTower_both {G : Type*} [Group G] [Finite G]
    {Q₁ Q₂ M : Subgroup G} (hQ₁ : IsPGroup 2 Q₁) (hQ₂ : IsPGroup 2 Q₂)
    (hM₁ : M ∈ localTower Q₁) (hM₂ : M ∈ localTower Q₂) : Q₁ = Q₂ := by
  have hle : ∀ {A B : Subgroup G}, IsPGroup 2 A → IsPGroup 2 B →
      M ∈ localTower A → M ∈ localTower B → B ≤ A := by
    intro A B _ hBp hMA hMB
    let AM : Subgroup M := A.subgroupOf M
    have hAM_norm : AM.Normal :=
      ⟨fun ⟨q, hqM⟩ hqA ⟨m, hmM⟩ => (Subgroup.mem_normalizer_iff.mp (hMA.2.1 hmM) q).mp hqA⟩
    obtain ⟨b, hb⟩ := hBp.exists_card_eq
    intro x hxB
    have hxM : x ∈ M := hMB.1 hxB
    have hq1 : QuotientGroup.mk' AM ⟨x, hxM⟩ = 1 := by
      have hd1 : orderOf (QuotientGroup.mk' AM ⟨x, hxM⟩) ∣ 2 ^ b := by
        have h1 := orderOf_map_dvd (QuotientGroup.mk' AM) ⟨x, hxM⟩
        have h2 : orderOf (⟨x, hxM⟩ : M) ∣ 2 ^ b := by
          rw [← Subgroup.orderOf_coe]
          have h3 : orderOf (⟨x, hxB⟩ : B) ∣ Nat.card B := orderOf_dvd_natCard (⟨x, hxB⟩ : B)
          rwa [← Subgroup.orderOf_coe, hb] at h3
        exact h1.trans h2
      have hd2 : orderOf (QuotientGroup.mk' AM ⟨x, hxM⟩) ∣ AM.index := by
        rw [Subgroup.index_eq_card]
        exact orderOf_dvd_natCard (QuotientGroup.mk' AM ⟨x, hxM⟩)
      have hcop : Nat.Coprime (2 ^ b) AM.index :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
          Nat.not_even_iff_odd.mpr hMA.2.2 (even_iff_two_dvd.mpr h2)).pow_left b
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
    exact (QuotientGroup.eq_one_iff (⟨x, hxM⟩ : M)).mp hq1
  exact le_antisymm (hle hQ₂ hQ₁ hM₂ hM₁) (hle hQ₁ hQ₂ hM₁ hM₂)

private theorem disjoint_normalSylowTwoTower_of_card_ne {G : Type*} [Group G] [Finite G]
    {Q₁ Q₂ : Subgroup G} (hQ₁ : IsPGroup 2 Q₁) (hQ₂ : IsPGroup 2 Q₂)
    (hne : Nat.card Q₁ ≠ Nat.card Q₂) :
    Disjoint (normalSylowTwoTower Q₁) (normalSylowTwoTower Q₂) := by
  rw [Set.disjoint_left]
  rintro M ⟨g₁, hM₁⟩ ⟨g₂, hM₂⟩
  have hEq := eq_of_mem_localTower_both
    (hQ₁.map (MulAut.conj g₁).toMonoidHom) (hQ₂.map (MulAut.conj g₂).toMonoidHom) hM₁ hM₂
  have hc1 : Nat.card (Q₁.map (MulAut.conj g₁).toMonoidHom) = Nat.card Q₁ :=
    (Nat.card_congr (Subgroup.equivMapOfInjective Q₁ (MulAut.conj g₁).toMonoidHom
      (MulAut.conj g₁).injective).toEquiv).symm
  have hc2 : Nat.card (Q₂.map (MulAut.conj g₂).toMonoidHom) = Nat.card Q₂ :=
    (Nat.card_congr (Subgroup.equivMapOfInjective Q₂ (MulAut.conj g₂).toMonoidHom
      (MulAut.conj g₂).injective).toEquiv).symm
  exact hne (by rw [← hc1, hEq, hc2])

private theorem not_isCyclic_of_mem_normalSylowTwoTower {G : Type*} [Group G]
    {Q M : Subgroup G} (hQnc : ¬ IsCyclic Q) (hM : M ∈ normalSylowTwoTower Q) :
    ¬ IsCyclic M := by
  rcases hM with ⟨g, hMg⟩
  intro hMcyc
  let Q' := Q.map (MulAut.conj g).toMonoidHom
  have hQ'cyc : IsCyclic Q' :=
    isCyclic_of_injective (Subgroup.inclusion hMg.1) (Subgroup.inclusion_injective hMg.1)
  have eQ : Q ≃* Q' := Subgroup.equivMapOfInjective Q (MulAut.conj g).toMonoidHom
    (MulAut.conj g).injective
  exact hQnc ((isCyclic_iff_of_mulEquiv eQ).mpr hQ'cyc)

private theorem mem_localTower_conj_iff {G : Type*} [Group G] (Q M : Subgroup G) (g : G) :
    M.map (MulAut.conj g).toMonoidHom ∈ localTower (Q.map (MulAut.conj g).toMonoidHom) ↔
      M ∈ localTower Q := by
  let φ := (MulAut.conj g).toMonoidHom
  have hle_iff : Q.map φ ≤ M.map φ ↔ Q ≤ M := by
    constructor
    · intro h x hx
      have hx' : φ x ∈ Q.map φ := ⟨x, hx, rfl⟩
      rcases h hx' with ⟨y, hy, hyEq⟩
      exact ((MulAut.conj g).injective hyEq) ▸ hy
    · intro h z hz
      rcases hz with ⟨x, hx, rfl⟩
      exact ⟨x, h hx, rfl⟩
  have hnorm_iff : M.map φ ≤ Subgroup.normalizer ((Q.map φ : Subgroup G) : Set G) ↔
      M ≤ Subgroup.normalizer (Q : Set G) := by
    constructor
    · intro h m hm
      rw [Subgroup.mem_normalizer_iff]
      intro q
      have hm' : φ m ∈ M.map φ := ⟨m, hm, rfl⟩
      have h1 := Subgroup.mem_normalizer_iff.mp (h hm') (g * q * g⁻¹)
      have hL : g * q * g⁻¹ ∈ Q.map φ ↔ q ∈ Q := by
        constructor
        · rintro ⟨x, hx, hxEq⟩
          have hxEq' : g * x * g⁻¹ = g * q * g⁻¹ := hxEq
          have : x = q := by
            calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
              _ = g⁻¹ * (g * q * g⁻¹) * g := by rw [hxEq']
              _ = q := by group
          exact this ▸ hx
        · intro hq; exact ⟨q, hq, rfl⟩
      have hR : (g * m * g⁻¹) * (g * q * g⁻¹) * (g * m * g⁻¹)⁻¹ ∈ Q.map φ ↔ m * q * m⁻¹ ∈ Q := by
        have hEq : (g * m * g⁻¹) * (g * q * g⁻¹) * (g * m * g⁻¹)⁻¹ = g * (m * q * m⁻¹) * g⁻¹ := by group
        rw [hEq]
        constructor
        · rintro ⟨x, hx, hxEq⟩
          have hxEq' : g * x * g⁻¹ = g * (m * q * m⁻¹) * g⁻¹ := hxEq
          have : x = m * q * m⁻¹ := by
            calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
              _ = g⁻¹ * (g * (m * q * m⁻¹) * g⁻¹) * g := by rw [hxEq']
              _ = m * q * m⁻¹ := by group
          exact this ▸ hx
        · intro hmq; exact ⟨m * q * m⁻¹, hmq, rfl⟩
      rw [← hL, ← hR]
      exact h1
    · intro h w hw
      rcases hw with ⟨m, hm, rfl⟩
      rw [Subgroup.mem_normalizer_iff]
      intro z
      have h1 := Subgroup.mem_normalizer_iff.mp (h hm) (g⁻¹ * z * g)
      have hL : z ∈ Q.map φ ↔ g⁻¹ * z * g ∈ Q := by
        constructor
        · rintro ⟨x, hx, hxEq⟩
          have hxEq' : g * x * g⁻¹ = z := hxEq
          have : g⁻¹ * z * g = x := by rw [← hxEq']; group
          exact this.symm ▸ hx
        · intro hq; exact ⟨g⁻¹ * z * g, hq, by change g * (g⁻¹ * z * g) * g⁻¹ = z; group⟩
      have hR : (g * m * g⁻¹) * z * (g * m * g⁻¹)⁻¹ ∈ Q.map φ ↔ m * (g⁻¹ * z * g) * m⁻¹ ∈ Q := by
        have hEq : (g * m * g⁻¹) * z * (g * m * g⁻¹)⁻¹ = g * (m * (g⁻¹ * z * g) * m⁻¹) * g⁻¹ := by group
        rw [hEq]
        constructor
        · rintro ⟨x, hx, hxEq⟩
          have hxEq' : g * x * g⁻¹ = g * (m * (g⁻¹ * z * g) * m⁻¹) * g⁻¹ := hxEq
          have : x = m * (g⁻¹ * z * g) * m⁻¹ := by
            calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
              _ = g⁻¹ * (g * (m * (g⁻¹ * z * g) * m⁻¹) * g⁻¹) * g := by rw [hxEq']
              _ = m * (g⁻¹ * z * g) * m⁻¹ := by group
          exact this ▸ hx
        · intro hq; exact ⟨m * (g⁻¹ * z * g) * m⁻¹, hq, rfl⟩
      change z ∈ Q.map φ ↔ (g * m * g⁻¹) * z * (g * m * g⁻¹)⁻¹ ∈ Q.map φ
      rw [hL, hR]
      exact h1
  have hidx_eq : ((Q.map φ).subgroupOf (M.map φ)).index = (Q.subgroupOf M).index := by
    let eM : M ≃* M.map φ := Subgroup.equivMapOfInjective M φ (MulAut.conj g).injective
    have hcomap : ((Q.map φ).subgroupOf (M.map φ)).comap eM.toMonoidHom = Q.subgroupOf M := by
      ext ⟨m, hm⟩
      simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, Subgroup.mem_subgroupOf]
      change g * m * g⁻¹ ∈ Q.map φ ↔ m ∈ Q
      constructor
      · rintro ⟨x, hx, hxEq⟩
        have hxEq' : g * x * g⁻¹ = g * m * g⁻¹ := hxEq
        have : x = m := by
          calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
            _ = g⁻¹ * (g * m * g⁻¹) * g := by rw [hxEq']
            _ = m := by group
        exact this ▸ hx
      · intro hq; exact ⟨m, hq, rfl⟩
    rw [Subgroup.index_eq_card, Subgroup.index_eq_card, ← hcomap]
    let eQ : M ⧸ ((Q.map φ).subgroupOf (M.map φ)).comap eM.toMonoidHom ≃
        M.map φ ⧸ (Q.map φ).subgroupOf (M.map φ) :=
      { toFun := Quotient.lift (fun x => QuotientGroup.mk (eM x)) fun x y h => by
          rw [QuotientGroup.eq]
          have h' : x⁻¹ * y ∈ ((Q.map φ).subgroupOf (M.map φ)).comap eM.toMonoidHom :=
            QuotientGroup.leftRel_apply.mp h
          change (eM x)⁻¹ * eM y ∈ (Q.map φ).subgroupOf (M.map φ)
          rw [← map_inv, ← map_mul]
          exact h'
        invFun := Quotient.lift (fun y => QuotientGroup.mk (eM.symm y)) fun x y h => by
          rw [QuotientGroup.eq]
          have h' : x⁻¹ * y ∈ (Q.map φ).subgroupOf (M.map φ) :=
            QuotientGroup.leftRel_apply.mp h
          change eM ((eM.symm x)⁻¹ * eM.symm y) ∈ (Q.map φ).subgroupOf (M.map φ)
          rw [map_mul, map_inv, eM.apply_symm_apply, eM.apply_symm_apply]
          exact h'
        left_inv := fun q => by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          change QuotientGroup.mk (eM.symm (eM x)) = QuotientGroup.mk x
          rw [eM.symm_apply_apply]
        right_inv := fun q => by
          obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
          change QuotientGroup.mk (eM (eM.symm y)) = QuotientGroup.mk y
          rw [eM.apply_symm_apply] }
    exact (Nat.card_congr eQ).symm
  dsimp only [localTower]
  change (Q.map φ ≤ M.map φ ∧ M.map φ ≤ Subgroup.normalizer ((Q.map φ : Subgroup G) : Set G) ∧
      Odd ((Q.map φ).subgroupOf (M.map φ)).index) ↔
    (Q ≤ M ∧ M ≤ Subgroup.normalizer (Q : Set G) ∧ Odd (Q.subgroupOf M).index)
  rw [hle_iff, hnorm_iff, hidx_eq]

open Classical in
private theorem card_mul_localTower_eq_card_normalizer_mul_normalSylowTwoTower
    {G : Type*} [Group G] [Fintype G] (Q : Subgroup G) (hQp : IsPGroup 2 Q) :
    Fintype.card G * (∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q),
        Nat.card (MulAut M)) =
      Nat.card (Subgroup.normalizer (Q : Set G)) *
        (∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ normalSylowTwoTower Q),
          Nat.card (MulAut M)) := by
  let N : Subgroup G := Subgroup.normalizer (Q : Set G)
  let ConjClass := {Q' : Subgroup G // ∃ g : G, Q' = Q.map (MulAut.conj g).toMonoidHom}
  let : Fintype ConjClass := Fintype.ofFinite _
  -- Orbit-stabilizer: `|ConjClass| * |N| = |G|`.
  have hconj_eq_iff : ∀ g₁ g₂ : G,
      Q.map (MulAut.conj g₁).toMonoidHom = Q.map (MulAut.conj g₂).toMonoidHom ↔
        g₁⁻¹ * g₂ ∈ N := by
    intro g₁ g₂
    rw [Subgroup.mem_normalizer_iff]
    constructor
    · intro hEq q
      constructor
      · intro hq
        have hmem : g₂ * q * g₂⁻¹ ∈ Q.map (MulAut.conj g₁).toMonoidHom :=
          hEq.symm ▸ ⟨q, hq, rfl⟩
        rcases hmem with ⟨x, hx, hxEq⟩
        have hxEq' : g₁ * x * g₁⁻¹ = g₂ * q * g₂⁻¹ := hxEq
        have : (g₁⁻¹ * g₂) * q * (g₁⁻¹ * g₂)⁻¹ = x := by
          calc (g₁⁻¹ * g₂) * q * (g₁⁻¹ * g₂)⁻¹ = g₁⁻¹ * (g₂ * q * g₂⁻¹) * g₁ := by group
            _ = g₁⁻¹ * (g₁ * x * g₁⁻¹) * g₁ := by rw [← hxEq']
            _ = x := by group
        exact this.symm ▸ hx
      · intro hq
        have hmem : g₁ * ((g₁⁻¹ * g₂) * q * (g₁⁻¹ * g₂)⁻¹) * g₁⁻¹ ∈ Q.map (MulAut.conj g₂).toMonoidHom :=
          hEq ▸ ⟨_, hq, rfl⟩
        rcases hmem with ⟨x, hx, hxEq⟩
        have hxEq' : g₂ * x * g₂⁻¹ = g₁ * ((g₁⁻¹ * g₂) * q * (g₁⁻¹ * g₂)⁻¹) * g₁⁻¹ := hxEq
        have : q = x := by
          calc q = g₂⁻¹ * (g₁ * ((g₁⁻¹ * g₂) * q * (g₁⁻¹ * g₂)⁻¹) * g₁⁻¹) * g₂ := by group
            _ = g₂⁻¹ * (g₂ * x * g₂⁻¹) * g₂ := by rw [← hxEq']
            _ = x := by group
        exact this.symm ▸ hx
    · intro hN
      ext z
      constructor
      · rintro ⟨q, hq, rfl⟩
        have hq' : (g₁⁻¹ * g₂)⁻¹ * q * (g₁⁻¹ * g₂) ∈ Q :=
          (hN ((g₁⁻¹ * g₂)⁻¹ * q * (g₁⁻¹ * g₂))).mpr (by
            have hEq : (g₁⁻¹ * g₂) * ((g₁⁻¹ * g₂)⁻¹ * q * (g₁⁻¹ * g₂)) * (g₁⁻¹ * g₂)⁻¹ = q := by group
            rwa [hEq])
        refine ⟨(g₁⁻¹ * g₂)⁻¹ * q * (g₁⁻¹ * g₂), hq', ?_⟩
        change g₂ * ((g₁⁻¹ * g₂)⁻¹ * q * (g₁⁻¹ * g₂)) * g₂⁻¹ = g₁ * q * g₁⁻¹
        group
      · rintro ⟨q, hq, rfl⟩
        refine ⟨(g₁⁻¹ * g₂) * q * (g₁⁻¹ * g₂)⁻¹, (hN q).mp hq, ?_⟩
        change g₁ * ((g₁⁻¹ * g₂) * q * (g₁⁻¹ * g₂)⁻¹) * g₁⁻¹ = g₂ * q * g₂⁻¹
        group
  have hcard_conj : Fintype.card ConjClass * Nat.card N = Fintype.card G := by
    let e : (G ⧸ N) ≃ ConjClass :=
      Equiv.ofBijective
        (Quotient.lift (fun g : G => (⟨Q.map (MulAut.conj g).toMonoidHom, ⟨g, rfl⟩⟩ : ConjClass))
          fun g₁ g₂ h => Subtype.ext ((hconj_eq_iff g₁ g₂).mpr (QuotientGroup.leftRel_apply.mp h)))
        ⟨fun q₁ q₂ hEq => by
            obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
            obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
            change (⟨Q.map (MulAut.conj g₁).toMonoidHom, ⟨g₁, rfl⟩⟩ : ConjClass) =
              ⟨Q.map (MulAut.conj g₂).toMonoidHom, ⟨g₂, rfl⟩⟩ at hEq
            exact QuotientGroup.eq.mpr ((hconj_eq_iff g₁ g₂).mp (congrArg Subtype.val hEq)),
         fun ⟨Q', g, hg⟩ => ⟨QuotientGroup.mk g, Subtype.ext hg.symm⟩⟩
    have hlag := Subgroup.card_mul_index N
    rw [Subgroup.index_eq_card, Nat.card_congr e, Nat.card_eq_fintype_card (α := ConjClass),
      Nat.card_eq_fintype_card (α := G)] at hlag
    rw [mul_comm]
    exact hlag
  -- Each conjugate `Q'` has the exact same local tower sum as `Q`.
  have hsum_eq : ∀ Q' : ConjClass,
      ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q'.1), Nat.card (MulAut M) =
        ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q), Nat.card (MulAut M) := by
    rintro ⟨Q', g, rfl⟩
    refine (Finset.sum_bij (fun (M : Subgroup G) _ => M.map (MulAut.conj g).toMonoidHom) ?_ ?_ ?_ ?_).symm
    · intro M hM
      rw [Finset.mem_filter] at hM ⊢
      exact ⟨Finset.mem_univ _, (mem_localTower_conj_iff Q M g).mpr hM.2⟩
    · intro M₁ _ M₂ _ hEq
      ext x
      have h1 : g * x * g⁻¹ ∈ M₁.map (MulAut.conj g).toMonoidHom ↔
          g * x * g⁻¹ ∈ M₂.map (MulAut.conj g).toMonoidHom := by rw [hEq]
      have hiff : ∀ M : Subgroup G, g * x * g⁻¹ ∈ M.map (MulAut.conj g).toMonoidHom ↔ x ∈ M := fun M => by
        constructor
        · rintro ⟨y, hy, hyEq⟩
          have hyEq' : g * y * g⁻¹ = g * x * g⁻¹ := hyEq
          have : y = x := by
            calc y = g⁻¹ * (g * y * g⁻¹) * g := by group
              _ = g⁻¹ * (g * x * g⁻¹) * g := by rw [hyEq']
              _ = x := by group
          exact this ▸ hy
        · intro hx; exact ⟨x, hx, rfl⟩
      rwa [hiff, hiff] at h1
    · intro M' hM'
      rw [Finset.mem_filter] at hM'
      let M := M'.map (MulAut.conj g⁻¹).toMonoidHom
      have hmap : M.map (MulAut.conj g).toMonoidHom = M' := by
        ext z
        simp only [M, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          simpa [mul_assoc] using hw
        · intro hz
          exact ⟨g⁻¹ * z * g, ⟨z, hz, by group⟩, by group⟩
      refine ⟨M, ?_, hmap⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (mem_localTower_conj_iff Q M g).mp (hmap.symm ▸ hM'.2)⟩
    · intro M _
      exact card_mulAut_congr (Subgroup.equivMapOfInjective M (MulAut.conj g).toMonoidHom
        (MulAut.conj g).injective)
  -- Partition `normalSylowTwoTower Q` as the disjoint union of `localTower Q'` over `Q' : ConjClass`.
  have hbiUnion : Finset.univ.filter (fun M : Subgroup G => M ∈ normalSylowTwoTower Q) =
      (Finset.univ : Finset ConjClass).biUnion
        (fun Q' => Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q'.1)) := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    change (∃ g : G, M ∈ localTower (Q.map (MulAut.conj g).toMonoidHom)) ↔
      ∃ Q' : ConjClass, M ∈ localTower Q'.1
    constructor
    · rintro ⟨g, hMg⟩
      exact ⟨⟨Q.map (MulAut.conj g).toMonoidHom, ⟨g, rfl⟩⟩, hMg⟩
    · rintro ⟨⟨Q', g, rfl⟩, hMQ'⟩
      exact ⟨g, hMQ'⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset ConjClass)
      (fun Q' : ConjClass => Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q'.1)) := by
    intro Q₁ _ Q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro M hM₁ hM₂
    rw [Finset.mem_filter] at hM₁ hM₂
    obtain ⟨g₁, hg₁⟩ := Q₁.2
    obtain ⟨g₂, hg₂⟩ := Q₂.2
    have hEq := eq_of_mem_localTower_both
      (hg₁.symm ▸ hQp.map (MulAut.conj g₁).toMonoidHom)
      (hg₂.symm ▸ hQp.map (MulAut.conj g₂).toMonoidHom) hM₁.2 hM₂.2
    exact hne (Subtype.ext hEq)
  rw [hbiUnion, Finset.sum_biUnion hdisj]
  have hsum_const : ∑ Q' : ConjClass,
      ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q'.1), Nat.card (MulAut M) =
      Fintype.card ConjClass *
        (∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q), Nat.card (MulAut M)) := by
    rw [Finset.sum_congr rfl (fun Q' _ => hsum_eq Q'), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hsum_const, ← mul_assoc, mul_comm (Nat.card N) (Fintype.card ConjClass), hcard_conj]

open Classical in
private theorem gaussFun_ge_one_add_localTower {G : Type*} [Group G] [Fintype G]
    (Q : Subgroup G) (hQp : IsPGroup 2 Q) (hQnc : ¬ IsCyclic Q) :
    1 + ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q),
          Nat.card (MulAut M) : ℕ) : ℚ) /
        (Nat.card (Subgroup.normalizer (Q : Set G)) : ℚ) ≤ gaussFun G := by
  rw [gaussFun_eq_one_add]
  have hsub : Finset.univ.filter (fun M : Subgroup G => M ∈ normalSylowTwoTower Q) ⊆
      Finset.univ.filter (fun M : Subgroup G => ¬ IsCyclic M) := by
    intro M hM
    rw [Finset.mem_filter] at hM ⊢
    exact ⟨Finset.mem_univ _, not_isCyclic_of_mem_normalSylowTwoTower hQnc hM.2⟩
  have hle_sum : ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ normalSylowTwoTower Q),
      Nat.card (MulAut M) ≤ noncyclicGaussSum G :=
    Finset.sum_le_sum_of_subset hsub
  have hid := card_mul_localTower_eq_card_normalizer_mul_normalSylowTwoTower Q hQp
  have hGpos : (0 : ℚ) < (Fintype.card G : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hNpos : (0 : ℚ) < (Nat.card (Subgroup.normalizer (Q : Set G)) : ℚ) :=
    Nat.cast_pos.mpr Nat.card_pos
  have hle_q : ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q),
        Nat.card (MulAut M) : ℕ) : ℚ) /
      (Nat.card (Subgroup.normalizer (Q : Set G)) : ℚ) ≤
      (noncyclicGaussSum G : ℚ) / (Fintype.card G : ℚ) := by
    rw [div_le_div_iff₀ hNpos hGpos]
    have hnat : Fintype.card G *
        (∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q), Nat.card (MulAut M)) ≤
        Nat.card (Subgroup.normalizer (Q : Set G)) * noncyclicGaussSum G := by
      rw [hid]
      exact Nat.mul_le_mul_left _ hle_sum
    have hq : ((Fintype.card G *
        (∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q), Nat.card (MulAut M)) : ℕ) : ℚ) ≤
        ((Nat.card (Subgroup.normalizer (Q : Set G)) * noncyclicGaussSum G : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul] at hq
    linarith
  linarith

open Classical in
private theorem gaussFun_ge_one_add_two_localTowers {G : Type*} [Group G] [Fintype G]
    (Q₁ Q₂ : Subgroup G) (hQ₁p : IsPGroup 2 Q₁) (hQ₁nc : ¬ IsCyclic Q₁)
    (hQ₂p : IsPGroup 2 Q₂) (hQ₂nc : ¬ IsCyclic Q₂) (hne : Nat.card Q₁ ≠ Nat.card Q₂) :
    1 + ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q₁),
            Nat.card (MulAut M) : ℕ) : ℚ) /
          (Nat.card (Subgroup.normalizer (Q₁ : Set G)) : ℚ) +
        ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q₂),
            Nat.card (MulAut M) : ℕ) : ℚ) /
          (Nat.card (Subgroup.normalizer (Q₂ : Set G)) : ℚ) ≤ gaussFun G := by
  rw [gaussFun_eq_one_add]
  let S₁ := Finset.univ.filter (fun M : Subgroup G => M ∈ normalSylowTwoTower Q₁)
  let S₂ := Finset.univ.filter (fun M : Subgroup G => M ∈ normalSylowTwoTower Q₂)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro M hM₁ hM₂
    rw [Finset.mem_filter] at hM₁ hM₂
    exact Set.disjoint_left.mp (disjoint_normalSylowTwoTower_of_card_ne hQ₁p hQ₂p hne) hM₁.2 hM₂.2
  have hsub : S₁ ∪ S₂ ⊆ Finset.univ.filter (fun M : Subgroup G => ¬ IsCyclic M) := by
    intro M hM
    rw [Finset.mem_union] at hM
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hM with h1 | h2
    · exact not_isCyclic_of_mem_normalSylowTwoTower hQ₁nc (Finset.mem_filter.mp h1).2
    · exact not_isCyclic_of_mem_normalSylowTwoTower hQ₂nc (Finset.mem_filter.mp h2).2
  have hsum_le : (∑ M ∈ S₁, Nat.card (MulAut M)) + (∑ M ∈ S₂, Nat.card (MulAut M)) ≤
      noncyclicGaussSum G := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset hsub
  have hid₁ := card_mul_localTower_eq_card_normalizer_mul_normalSylowTwoTower Q₁ hQ₁p
  have hid₂ := card_mul_localTower_eq_card_normalizer_mul_normalSylowTwoTower Q₂ hQ₂p
  have hGpos : (0 : ℚ) < (Fintype.card G : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hN₁pos : (0 : ℚ) < (Nat.card (Subgroup.normalizer (Q₁ : Set G)) : ℚ) :=
    Nat.cast_pos.mpr Nat.card_pos
  have hN₂pos : (0 : ℚ) < (Nat.card (Subgroup.normalizer (Q₂ : Set G)) : ℚ) :=
    Nat.cast_pos.mpr Nat.card_pos
  have heq₁ : ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q₁),
        Nat.card (MulAut M) : ℕ) : ℚ) /
      (Nat.card (Subgroup.normalizer (Q₁ : Set G)) : ℚ) =
      ((∑ M ∈ S₁, Nat.card (MulAut M) : ℕ) : ℚ) / (Fintype.card G : ℚ) := by
    rw [div_eq_div_iff hN₁pos.ne' hGpos.ne']
    have hq : ((Fintype.card G *
        (∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q₁), Nat.card (MulAut M)) : ℕ) : ℚ) =
        ((Nat.card (Subgroup.normalizer (Q₁ : Set G)) *
        (∑ M ∈ S₁, Nat.card (MulAut M)) : ℕ) : ℚ) := by exact_mod_cast hid₁
    rw [Nat.cast_mul, Nat.cast_mul] at hq
    linarith
  have heq₂ : ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q₂),
        Nat.card (MulAut M) : ℕ) : ℚ) /
      (Nat.card (Subgroup.normalizer (Q₂ : Set G)) : ℚ) =
      ((∑ M ∈ S₂, Nat.card (MulAut M) : ℕ) : ℚ) / (Fintype.card G : ℚ) := by
    rw [div_eq_div_iff hN₂pos.ne' hGpos.ne']
    have hq : ((Fintype.card G *
        (∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q₂), Nat.card (MulAut M)) : ℕ) : ℚ) =
        ((Nat.card (Subgroup.normalizer (Q₂ : Set G)) *
        (∑ M ∈ S₂, Nat.card (MulAut M)) : ℕ) : ℚ) := by exact_mod_cast hid₂
    rw [Nat.cast_mul, Nat.cast_mul] at hq
    linarith
  rw [heq₁, heq₂]
  have hsum_q : ((∑ M ∈ S₁, Nat.card (MulAut M) : ℕ) : ℚ) +
      ((∑ M ∈ S₂, Nat.card (MulAut M) : ℕ) : ℚ) ≤ (noncyclicGaussSum G : ℚ) := by
    exact_mod_cast hsum_le
  have hdiv : ((∑ M ∈ S₁, Nat.card (MulAut M) : ℕ) : ℚ) / (Fintype.card G : ℚ) +
      ((∑ M ∈ S₂, Nat.card (MulAut M) : ℕ) : ℚ) / (Fintype.card G : ℚ) ≤
      (noncyclicGaussSum G : ℚ) / (Fintype.card G : ℚ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hsum_q hGpos.le
  linarith

/-! #### Local tower lower bounds: central complements, `V₄`, and `Q₈` -/

private theorem sup_map_mem_localTower {G : Type*} [Group G] [Finite G]
    (Q H : Subgroup G) (hHnorm : H ≤ Subgroup.normalizer (Q : Set G))
    (hinf : Q ⊓ H = ⊥) (hHodd : Odd (Nat.card H)) (L : Subgroup H) :
    Q ⊔ L.map H.subtype ∈ localTower Q := by
  let L_G := L.map H.subtype
  have hL_le_H : L_G ≤ H := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hnorm_L : ∀ l ∈ L_G, ∀ q ∈ Q, l * q * l⁻¹ ∈ Q := fun l hl q hq =>
    (Subgroup.mem_normalizer_iff.mp (hHnorm (hL_le_H hl)) q).mp hq
  refine ⟨le_sup_left, sup_le Subgroup.le_normalizer (hL_le_H.trans hHnorm), ?_⟩
  -- Compute `(Q.subgroupOf (Q ⊔ L_G)).index = Nat.card L_G`, which divides odd `Nat.card H`.
  have hQ_norm_sup : (Q.subgroupOf (Q ⊔ L_G)).Normal :=
    ⟨fun ⟨q, hqM⟩ hqQ ⟨m, hmM⟩ =>
      (Subgroup.mem_normalizer_iff.mp (sup_le Subgroup.le_normalizer (hL_le_H.trans hHnorm) hmM) q).mp hqQ⟩
  have hinf_QL : Q ⊓ L_G = ⊥ :=
    eq_bot_iff.mpr (hinf ▸ inf_le_inf_left Q hL_le_H)
  have hidx_eq : (Q.subgroupOf (Q ⊔ L_G)).index = Nat.card L_G := by
    let π : L_G →* (Q ⊔ L_G : Subgroup G) ⧸ Q.subgroupOf (Q ⊔ L_G) :=
      (QuotientGroup.mk' (Q.subgroupOf (Q ⊔ L_G))).comp (Subgroup.inclusion le_sup_right)
    have hπ_inj : Function.Injective π := by
      rw [injective_iff_map_eq_one']
      intro l
      constructor
      · intro h1
        have hlQ : (l : G) ∈ Q :=
          (QuotientGroup.eq_one_iff (⟨l.1, Subgroup.mem_sup_right l.2⟩ : (Q ⊔ L_G : Subgroup G))).mp h1
        exact Subtype.ext (Subgroup.mem_bot.mp (hinf_QL ▸ ⟨hlQ, l.2⟩))
      · intro h1; rw [h1, map_one]
    have hπ_surj : Function.Surjective π := by
      intro x
      obtain ⟨⟨m, hm⟩, rfl⟩ := QuotientGroup.mk'_surjective (Q.subgroupOf (Q ⊔ L_G)) x
      obtain ⟨q, hq, l, hl, hEq⟩ := (mem_sup_iff_mul_of_norm hnorm_L).mp hm
      refine ⟨⟨l, hl⟩, ?_⟩
      change QuotientGroup.mk (⟨l, Subgroup.mem_sup_right hl⟩ : (Q ⊔ L_G : Subgroup G)) =
        QuotientGroup.mk ⟨m, hm⟩
      rw [QuotientGroup.eq]
      change (l⁻¹ * m : G) ∈ Q
      have : l⁻¹ * m = l⁻¹ * q * l := by rw [hEq]; group
      rw [this]
      simpa using (Subgroup.mem_normalizer_iff.mp (hHnorm (hL_le_H (L_G.inv_mem hl))) q).mp hq
    rw [Subgroup.index_eq_card]
    exact (Nat.card_congr (MulEquiv.ofBijective π ⟨hπ_inj, hπ_surj⟩).toEquiv).symm
  rw [hidx_eq]
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  have hdvd : Nat.card L_G ∣ Nat.card H := Subgroup.card_dvd_of_le hL_le_H
  exact Nat.not_even_iff_odd.mpr hHodd (even_iff_two_dvd.mpr (h2.trans hdvd))

open Classical in
private theorem localTower_sum_ge_of_central_complement {G : Type*} [Group G] [Fintype G]
    (Q H : Subgroup G) (hQp : IsPGroup 2 Q)
    (hHnorm : H ≤ Subgroup.normalizer (Q : Set G)) (hinf : Q ⊓ H = ⊥)
    (hHodd : Odd (Nat.card H)) (hcent : H ≤ Subgroup.centralizer (Q : Set G)) :
    Nat.card (MulAut Q) * Nat.card H ≤
      ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q),
        Nat.card (MulAut M) := by
  let : Fintype H := Fintype.ofFinite H
  have hnorm : ∀ h ∈ H, ∀ q ∈ Q, h * q * h⁻¹ ∈ Q := fun h hh q hq =>
    (Subgroup.mem_normalizer_iff.mp (hHnorm hh) q).mp hq
  let mapL : Subgroup H → Subgroup G := fun L => Q ⊔ L.map H.subtype
  have hmap_mem : ∀ L : Subgroup H, mapL L ∈ localTower Q :=
    fun L => sup_map_mem_localTower Q H hHnorm hinf hHodd L
  have hmap_inj : Function.Injective mapL := by
    intro L₁ L₂ hEq
    have h1 := congrArg (fun K : Subgroup G => K ⊓ H) hEq
    have hL₁_le : L₁.map H.subtype ≤ H := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hL₂_le : L₂.map H.subtype ≤ H := by rintro _ ⟨x, _, rfl⟩; exact x.2
    rw [sup_inf_right_eq_of_norm_disj hnorm hinf hL₁_le,
      sup_inf_right_eq_of_norm_disj hnorm hinf hL₂_le] at h1
    ext ⟨x, hx⟩
    have hx_iff : x ∈ L₁.map H.subtype ↔ x ∈ L₂.map H.subtype := by rw [h1]
    simp only [Subgroup.mem_map, Subgroup.coe_subtype] at hx_iff
    constructor
    · intro hL1
      rcases hx_iff.mp ⟨⟨x, hx⟩, hL1, rfl⟩ with ⟨y, hy, hyEq⟩
      exact (Subtype.ext hyEq : y = ⟨x, hx⟩) ▸ hy
    · intro hL2
      rcases hx_iff.mpr ⟨⟨x, hx⟩, hL2, rfl⟩ with ⟨y, hy, hyEq⟩
      exact (Subtype.ext hyEq : y = ⟨x, hx⟩) ▸ hy
  have hcard_mapL : ∀ L : Subgroup H,
      Nat.card (MulAut (mapL L)) = Nat.card (MulAut Q) * Nat.card (MulAut L) := by
    intro L
    let Φ : Q × L →* mapL L :=
      { toFun := fun p => ⟨p.1.1 * p.2.1.1,
          (mapL L).mul_mem (Subgroup.mem_sup_left p.1.2)
            (Subgroup.mem_sup_right ⟨p.2.1, p.2.2, rfl⟩)⟩
        map_one' := Subtype.ext (one_mul 1)
        map_mul' := fun p₁ p₂ => Subtype.ext (by
          have hcomm : (p₂.1 : G) * (p₁.2.1 : G) = (p₁.2.1 : G) * (p₂.1 : G) :=
            Subgroup.mem_centralizer_iff.mp (hcent p₁.2.1.2) p₂.1.1 p₂.1.2
          change (p₁.1.1 * p₂.1.1) * (p₁.2.1.1 * p₂.2.1.1) =
            (p₁.1.1 * p₁.2.1.1) * (p₂.1.1 * p₂.2.1.1)
          calc (p₁.1.1 * p₂.1.1) * (p₁.2.1.1 * p₂.2.1.1)
              = p₁.1.1 * (p₂.1.1 * p₁.2.1.1) * p₂.2.1.1 := by group
            _ = p₁.1.1 * (p₁.2.1.1 * p₂.1.1) * p₂.2.1.1 := by rw [hcomm]
            _ = (p₁.1.1 * p₁.2.1.1) * (p₂.1.1 * p₂.2.1.1) := by group) }
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_one']
      intro ⟨q, l⟩
      constructor
      · intro h1
        have hval : (q : G) * (l.1 : G) = 1 := congrArg Subtype.val h1
        have hqH : (q : G) ∈ H := by
          have : (q : G) = (l.1 : G)⁻¹ := eq_inv_of_mul_eq_one_left hval
          rw [this]; exact H.inv_mem l.1.2
        have hq1 : (q : G) = 1 := Subgroup.mem_bot.mp (hinf ▸ ⟨q.2, hqH⟩)
        have hl1 : (l.1 : G) = 1 := by rwa [hq1, one_mul] at hval
        exact Prod.ext (Subtype.ext hq1) (Subtype.ext (Subtype.ext hl1))
      · intro h; rw [h, map_one]
    have hΦ_surj : Function.Surjective Φ := by
      rintro ⟨m, hm⟩
      have hL_le : L.map H.subtype ≤ H := by rintro _ ⟨x, _, rfl⟩; exact x.2
      obtain ⟨q, hq, _, ⟨l, hl, rfl⟩, rfl⟩ :=
        (mem_sup_iff_mul_of_norm (fun l hl => hnorm l (hL_le hl))).mp hm
      exact ⟨(⟨q, hq⟩, ⟨l, hl⟩), rfl⟩
    let eM : Q × L ≃* mapL L := MulEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
    have hcop : Nat.Coprime (Nat.card Q) (Nat.card L) := by
      obtain ⟨a, ha⟩ := hQp.exists_card_eq
      rw [ha]
      refine (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 => ?_).pow_left a
      have hdvd : Nat.card L ∣ Nat.card H := Subgroup.card_subgroup_dvd_card L
      exact Nat.not_even_iff_odd.mpr hHodd (even_iff_two_dvd.mpr (h2.trans hdvd))
    rw [← card_mulAut_congr eM, card_mulAut_prod_of_coprime hcop]
  have hsub : (Finset.univ.filter (fun L : Subgroup H => IsCyclic L)).image mapL ⊆
      Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q) := by
    intro M hM
    rcases Finset.mem_image.mp hM with ⟨L, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap_mem L⟩
  calc Nat.card (MulAut Q) * Nat.card H
      = Nat.card (MulAut Q) * Fintype.card H := by rw [Nat.card_eq_fintype_card (α := H)]
    _ = Nat.card (MulAut Q) *
          ∑ L ∈ Finset.univ.filter (fun L : Subgroup H => IsCyclic L), Nat.card (MulAut L) := by
        rw [cyclic_gaussSum_eq_card H]
    _ = ∑ L ∈ Finset.univ.filter (fun L : Subgroup H => IsCyclic L),
          Nat.card (MulAut (mapL L)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun L _ => (hcard_mapL L).symm
    _ = ∑ M ∈ (Finset.univ.filter (fun L : Subgroup H => IsCyclic L)).image mapL,
          Nat.card (MulAut M) :=
        (Finset.sum_image (f := fun M : Subgroup G => Nat.card (MulAut M))
          fun _ _ _ _ h => hmap_inj h).symm
    _ ≤ ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q),
          Nat.card (MulAut M) := Finset.sum_le_sum_of_subset hsub

open Classical in
private theorem localTower_sum_ge_of_sylow_mulAut_isPGroup {G : Type*} [Group G] [Fintype G]
    (P : Sylow 2 G) (hAutP : IsPGroup 2 (MulAut P)) :
    Nat.card (MulAut P) * Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) ≤
      Nat.card (P : Subgroup G) *
        (∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
          Nat.card (MulAut M)) := by
  let N : Subgroup G := Subgroup.normalizer ((P : Subgroup G) : Set G)
  let P_N : Subgroup N := (P : Subgroup G).subgroupOf N
  have hP_le_N : (P : Subgroup G) ≤ N := Subgroup.le_normalizer
  have hPN_norm : P_N.Normal :=
    ⟨fun ⟨q, _⟩ hq ⟨n, hn⟩ => (Subgroup.mem_normalizer_iff.mp hn q).mp hq⟩
  have hcard_PN : Nat.card P_N = Nat.card (P : Subgroup G) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP_le_N).toEquiv
  have hPN_idx_odd : ¬ 2 ∣ P_N.index := by
    have hdvd : P_N.index ∣ (P : Subgroup G).index := by
      have h1 := Subgroup.card_mul_index P_N
      have h2 := Subgroup.card_mul_index (P : Subgroup G)
      rw [hcard_PN] at h1
      have hN_dvd : Nat.card N ∣ Nat.card G := Subgroup.card_subgroup_dvd_card N
      rw [← h1, ← h2] at hN_dvd
      exact (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp hN_dvd
    intro h2; exact P.not_dvd_index (h2.trans hdvd)
  have hcop : Nat.Coprime (Nat.card P_N) P_N.index := by
    obtain ⟨a, ha⟩ := P.2.exists_card_eq
    rw [hcard_PN, ha]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hPN_idx_odd).pow_left a
  obtain ⟨H_N, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  let H : Subgroup G := H_N.map N.subtype
  have hH_le_N : H ≤ N := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hHR : Nat.card H_N = P_N.index := hcomp.card_right
  have hH_card : Nat.card H = P_N.index := by
    have hc1 : Nat.card H = Nat.card H_N :=
      (Nat.card_congr (Subgroup.equivMapOfInjective H_N N.subtype N.subtype_injective).toEquiv).symm
    rw [hc1, hHR]
  have hH_odd : Odd (Nat.card H) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd, hH_card]; exact hPN_idx_odd
  have hinf : (P : Subgroup G) ⊓ H = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxP, ⟨hN, hhN, rfl⟩⟩
    have hmem : hN ∈ P_N ⊓ H_N := ⟨hxP, hhN⟩
    rw [disjoint_iff.mp hcomp.disjoint, Subgroup.mem_bot] at hmem
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hmem)
  have hcent : H ≤ Subgroup.centralizer ((P : Subgroup G) : Set G) := by
    rintro _ ⟨hN, hhN, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    intro q hq
    have hact1 : (P : Subgroup G).normalizerMonoidHom hN = 1 := by
      have hd1 : orderOf ((P : Subgroup G).normalizerMonoidHom hN) ∣ Nat.card H_N := by
        have h1 := orderOf_map_dvd (P : Subgroup G).normalizerMonoidHom hN
        have h2 : orderOf hN ∣ Nat.card H_N := by
          have h := orderOf_dvd_natCard (⟨hN, hhN⟩ : H_N)
          rwa [← Subgroup.orderOf_coe] at h
        exact h1.trans h2
      obtain ⟨r, hr⟩ := hAutP.exists_card_eq
      have hd2 : orderOf ((P : Subgroup G).normalizerMonoidHom hN) ∣ 2 ^ r := by
        rw [← hr]; exact orderOf_dvd_natCard _
      have hcop' : Nat.Coprime (Nat.card H_N) (2 ^ r) := by
        rw [hHR]
        exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hPN_idx_odd).symm).pow_right r
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop'.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
    have hcomm := congrArg (fun f : MulAut (P : Subgroup G) => (f ⟨q, hq⟩ : G)) hact1
    change hN.1 * q * hN.1⁻¹ = q at hcomm
    calc q * hN.1 = (hN.1 * q * hN.1⁻¹) * hN.1 := by rw [hcomm]
      _ = hN.1 * q := by group
  have hlag : Nat.card (P : Subgroup G) * Nat.card H = Nat.card N := by
    rw [← hcard_PN, hH_card]
    exact Subgroup.card_mul_index P_N
  have hle := localTower_sum_ge_of_central_complement (P : Subgroup G) H P.2 hH_le_N hinf hH_odd hcent
  calc Nat.card (MulAut P) * Nat.card N
      = Nat.card (MulAut P) * (Nat.card (P : Subgroup G) * Nat.card H) := by rw [hlag]
    _ = Nat.card (P : Subgroup G) * (Nat.card (MulAut P) * Nat.card H) := by ring
    _ ≤ Nat.card (P : Subgroup G) *
          (∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
            Nat.card (MulAut M)) := Nat.mul_le_mul_left _ hle

private theorem zpowers_vfourCycle_card :
    Nat.card (Subgroup.zpowers vfourCycle) = 3 := by
  have hord : orderOf vfourCycle = 3 := by
    rw [orderOf_eq_iff (by decide : 0 < 3)]
    refine ⟨vfourCycle_pow_three, fun m hm hmpos hpow => ?_⟩
    interval_cases m
    · have h1 := congrArg (fun f : MulAut KleinFour => f (Multiplicative.ofAdd 1, 1)) hpow
      exact absurd h1 (by decide)
    · have h1 := congrArg (fun f : MulAut KleinFour => f (Multiplicative.ofAdd 1, 1)) hpow
      exact absurd h1 (by decide)
  rw [Nat.card_zpowers, hord]

private theorem zpowers_vfourCycle_le_of_three_dvd (R : Subgroup (MulAut KleinFour))
    (h3 : 3 ∣ Nat.card R) : Subgroup.zpowers vfourCycle ≤ R := by
  have hidx : (Subgroup.zpowers vfourCycle).index = 2 := by
    have hlag := Subgroup.card_mul_index (Subgroup.zpowers vfourCycle)
    rw [zpowers_vfourCycle_card, card_mulAut_kleinFour] at hlag
    omega
  have hnorm : (Subgroup.zpowers vfourCycle).Normal := normal_of_index_eq_two hidx
  let instF : Fintype R := Fintype.ofFinite R
  obtain ⟨σ, hσ_ord⟩ := @exists_prime_orderOf_dvd_card _ _ instF 3 ⟨by decide⟩
    (by rwa [← @Nat.card_eq_fintype_card _ instF])
  have hσ_val_ord : orderOf σ.1 = 3 := by rwa [Subgroup.orderOf_coe]
  obtain ⟨γ, hγ⟩ := vfourAut_order3_conj σ.1 hσ_val_ord
  have hσ_mem : σ.1 ∈ Subgroup.zpowers vfourCycle := by
    have hEq : σ.1 = γ⁻¹ * vfourCycle * γ := by rw [← hγ]; group
    rw [hEq]
    simpa using hnorm.conj_mem vfourCycle (Subgroup.mem_zpowers vfourCycle) γ⁻¹
  have hle : Subgroup.zpowers σ.1 ≤ Subgroup.zpowers vfourCycle := Subgroup.zpowers_le.mpr hσ_mem
  have heq : Subgroup.zpowers σ.1 = Subgroup.zpowers vfourCycle :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [zpowers_vfourCycle_card, Nat.card_zpowers, hσ_val_ord])
  rw [← heq]
  exact Subgroup.zpowers_le.mpr σ.2

open Classical in
private theorem localTower_sum_ge_of_vfour_odd_index_centralizer {G : Type*} [Group G] [Fintype G]
    (Q : Subgroup G) (eV4 : Q ≃* KleinFour)
    (hnot2 : ¬ IsPGroup 2 Q.normalizerMonoidHom.range)
    (hcent_n8 : ¬ 8 ∣ Nat.card (Subgroup.centralizer (Q : Set G))) :
    (5 * Nat.card (Subgroup.normalizer (Q : Set G)) ≤
      4 * ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q),
            Nat.card (MulAut M)) ∧
    (¬ 2 ∣ Nat.card Q.normalizerMonoidHom.range →
      5 * Nat.card (Subgroup.normalizer (Q : Set G)) ≤
        2 * ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q),
              Nat.card (MulAut M)) := by
  let N : Subgroup G := Subgroup.normalizer (Q : Set G)
  have hQcard : Nat.card Q = 4 := by
    rw [Nat.card_congr eV4.toEquiv, Nat.card_eq_fintype_card]; decide
  have hQ_le_cent : Q ≤ Subgroup.centralizer (Q : Set G) := fun q hq => by
    rw [Subgroup.mem_centralizer_iff]
    intro q' hq'
    have hcomm : eV4 ⟨q', hq'⟩ * eV4 ⟨q, hq⟩ = eV4 ⟨q, hq⟩ * eV4 ⟨q', hq'⟩ := mul_comm _ _
    rw [← map_mul, ← map_mul] at hcomm
    exact congrArg Subtype.val (eV4.injective hcomm)
  have hrange_cases : Nat.card Q.normalizerMonoidHom.range = 3 ∨
      Nat.card Q.normalizerMonoidHom.range = 6 := by
    have hdvd6 : Nat.card Q.normalizerMonoidHom.range ∣ 6 := by
      have h := Subgroup.card_subgroup_dvd_card Q.normalizerMonoidHom.range
      rwa [card_mulAut_congr eV4, card_mulAut_kleinFour] at h
    have hle6 : Nat.card Q.normalizerMonoidHom.range ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
    have hpos : 0 < Nat.card Q.normalizerMonoidHom.range := Nat.card_pos
    interval_cases h : Nat.card Q.normalizerMonoidHom.range
    · exact absurd (IsPGroup.of_card (n := 0) (by simpa using h)) hnot2
    · exact absurd (IsPGroup.of_card (n := 1) (by simpa using h)) hnot2
    · left; rfl
    · exact absurd hdvd6 (by decide)
    · exact absurd hdvd6 (by decide)
    · right; rfl
  let A₃Q : Subgroup (MulAut Q) := (Subgroup.zpowers vfourCycle).comap (MulAut.congr eV4).toMonoidHom
  have hA₃Q_card : Nat.card A₃Q = 3 := by
    let e : A₃Q ≃ Subgroup.zpowers vfourCycle :=
      { toFun := fun x => ⟨MulAut.congr eV4 x.1, x.2⟩
        invFun := fun y => ⟨(MulAut.congr eV4).symm y.1, by
          change MulAut.congr eV4 ((MulAut.congr eV4).symm y.1) ∈ Subgroup.zpowers vfourCycle
          rw [(MulAut.congr eV4).apply_symm_apply]; exact y.2⟩
        left_inv := fun x => Subtype.ext ((MulAut.congr eV4).symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext ((MulAut.congr eV4).apply_symm_apply y.1) }
    rw [Nat.card_congr e, zpowers_vfourCycle_card]
  have hA₃Q_le : A₃Q ≤ Q.normalizerMonoidHom.range := by
    let R := Q.normalizerMonoidHom.range.map (MulAut.congr eV4).toMonoidHom
    have hR3 : 3 ∣ Nat.card R := by
      have hc : Nat.card R = Nat.card Q.normalizerMonoidHom.range :=
        (Nat.card_congr (Subgroup.equivMapOfInjective _ (MulAut.congr eV4).toMonoidHom
          (MulAut.congr eV4).injective).toEquiv).symm
      rw [hc]
      rcases hrange_cases with h3 | h6
      · rw [h3]
      · rw [h6]; decide
    have hleR := zpowers_vfourCycle_le_of_three_dvd R hR3
    intro φ hφ
    rcases hleR hφ with ⟨ψ, hψ, hEq⟩
    exact ((MulAut.congr eV4).injective hEq) ▸ hψ
  let N₀ : Subgroup N := A₃Q.comap Q.normalizerMonoidHom
  have hker_card : Nat.card Q.normalizerMonoidHom.ker = Nat.card (Subgroup.centralizer (Q : Set G)) := by
    have hle : Subgroup.centralizer (Q : Set G) ≤ N := fun x hx => by
      rw [Subgroup.mem_normalizer_iff]
      intro q
      constructor
      · intro hq
        have h1 : x * q * x⁻¹ = q := by rw [← Subgroup.mem_centralizer_iff.mp hx q hq]; group
        rwa [h1]
      · intro hxq
        have h2 : (x * q * x⁻¹) * x = x * (x * q * x⁻¹) := Subgroup.mem_centralizer_iff.mp hx _ hxq
        have h3 : q = x * q * x⁻¹ := by
          calc q = x⁻¹ * ((x * q * x⁻¹) * x) := by group
            _ = x⁻¹ * (x * (x * q * x⁻¹)) := by rw [h2]
            _ = x * q * x⁻¹ := by group
        exact h3.symm ▸ hxq
    rw [Subgroup.normalizerMonoidHom_ker]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have hN_card : Nat.card N = Nat.card (Subgroup.centralizer (Q : Set G)) *
      Nat.card Q.normalizerMonoidHom.range := by
    have hlag := Subgroup.card_mul_index Q.normalizerMonoidHom.ker
    rw [hker_card, Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange Q.normalizerMonoidHom).toEquiv] at hlag
    exact hlag.symm
  have hN₀_card : Nat.card N₀ = Nat.card (Subgroup.centralizer (Q : Set G)) * 3 := by
    let ψ : N₀ →* A₃Q :=
      { toFun := fun x => ⟨Q.normalizerMonoidHom x.1, x.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ _ _) }
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨φ, hφ⟩
      obtain ⟨n, hn⟩ := hA₃Q_le hφ
      exact ⟨⟨n, show Q.normalizerMonoidHom n ∈ A₃Q by rw [hn]; exact hφ⟩, Subtype.ext hn⟩
    have hkerψ : Nat.card ψ.ker = Nat.card Q.normalizerMonoidHom.ker := by
      let eK : ψ.ker ≃ Q.normalizerMonoidHom.ker :=
        { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
          invFun := fun y => ⟨⟨y.1, by change Q.normalizerMonoidHom y.1 ∈ A₃Q; rw [y.2]; exact A₃Q.one_mem⟩,
            Subtype.ext y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Nat.card_congr eK
    have hlag := Subgroup.card_mul_index ψ.ker
    rw [hkerψ, hker_card, Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv,
      hA₃Q_card] at hlag
    exact hlag.symm
  have hQ_le_N₀ : Q ≤ N₀.map N.subtype := fun q hq => by
    have hqN : q ∈ N := Subgroup.le_normalizer hq
    refine ⟨⟨q, hqN⟩, ?_, rfl⟩
    change Q.normalizerMonoidHom ⟨q, hqN⟩ ∈ A₃Q
    have h1 : Q.normalizerMonoidHom ⟨q, hqN⟩ = 1 := by
      rw [← MonoidHom.mem_ker, Subgroup.normalizerMonoidHom_ker]
      exact hQ_le_cent hq
    rw [h1]; exact A₃Q.one_mem
  let N₀_G : Subgroup G := N₀.map N.subtype
  have hN₀G_card : Nat.card N₀_G = Nat.card (Subgroup.centralizer (Q : Set G)) * 3 := by
    have hc : Nat.card N₀_G = Nat.card N₀ :=
      (Nat.card_congr (Subgroup.equivMapOfInjective N₀ N.subtype N.subtype_injective).toEquiv).symm
    rw [hc, hN₀_card]
  have hN₀G_le_N : N₀_G ≤ N := by rintro _ ⟨x, _, rfl⟩; exact x.2
  let Q_N₀ : Subgroup N₀_G := Q.subgroupOf N₀_G
  have hQN₀_norm : Q_N₀.Normal :=
    ⟨fun ⟨q, _⟩ hq ⟨m, hm⟩ => (Subgroup.mem_normalizer_iff.mp (hN₀G_le_N hm) q).mp hq⟩
  have hQN₀_card : Nat.card Q_N₀ = 4 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ_le_N₀).toEquiv, hQcard]
  have hQN₀_idx_odd : ¬ 2 ∣ Q_N₀.index := by
    intro h2
    have hlag := Subgroup.card_mul_index Q_N₀
    rw [hQN₀_card, hN₀G_card] at hlag
    rcases h2 with ⟨t, ht⟩
    rw [ht] at hlag
    have h8 : 8 ∣ Nat.card (Subgroup.centralizer (Q : Set G)) * 3 := ⟨t, by linarith⟩
    exact hcent_n8 ((by decide : Nat.Coprime 8 3).dvd_of_dvd_mul_right h8)
  have hcop : Nat.Coprime (Nat.card Q_N₀) Q_N₀.index := by
    rw [hQN₀_card]
    have : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [this]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hQN₀_idx_odd).pow_left 2
  obtain ⟨H₀_N, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  let H₀ : Subgroup G := H₀_N.map N₀_G.subtype
  have hH₀_le_N : H₀ ≤ N := by rintro _ ⟨x, _, rfl⟩; exact hN₀G_le_N x.2
  have hH₀_card : Nat.card H₀ = Q_N₀.index := by
    have hc : Nat.card H₀ = Nat.card H₀_N :=
      (Nat.card_congr (Subgroup.equivMapOfInjective H₀_N N₀_G.subtype N₀_G.subtype_injective).toEquiv).symm
    rw [hc]; exact hcomp.card_right
  have h4H₀ : 4 * Nat.card H₀ = Nat.card (Subgroup.centralizer (Q : Set G)) * 3 := by
    have hlag := Subgroup.card_mul_index Q_N₀
    rw [hQN₀_card, hN₀G_card, ← hH₀_card] at hlag
    exact hlag
  have hH₀_odd : Odd (Nat.card H₀) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd, hH₀_card]; exact hQN₀_idx_odd
  have hinf : Q ⊓ H₀ = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxQ, ⟨h, hh, rfl⟩⟩
    have hmem : h ∈ Q_N₀ ⊓ H₀_N := ⟨hxQ, hh⟩
    rw [disjoint_iff.mp hcomp.disjoint, Subgroup.mem_bot] at hmem
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hmem)
  have hH₀_nontriv : ¬ H₀ ≤ Subgroup.centralizer (Q : Set G) := by
    intro hleC
    have hN₀_le_C : N₀_G ≤ Subgroup.centralizer (Q : Set G) := by
      intro x hx
      obtain ⟨q, hq, h, hh, hEq⟩ := Set.mem_mul.mp (hcomp.mul_eq.symm ▸ Set.mem_univ (⟨x, hx⟩ : N₀_G))
      have hxEq : x = (q : G) * (h : G) := (congrArg Subtype.val hEq).symm
      rw [hxEq]
      exact (Subgroup.centralizer (Q : Set G)).mul_mem (hQ_le_cent hq) (hleC ⟨h, hh, rfl⟩)
    have hle_card : Nat.card N₀_G ≤ Nat.card (Subgroup.centralizer (Q : Set G)) :=
      Subgroup.card_le_of_le hN₀_le_C
    rw [hN₀G_card] at hle_card
    have hpos : 0 < Nat.card (Subgroup.centralizer (Q : Set G)) := Nat.card_pos
    omega
  -- Apply `local_tower_sum_ge_vfour` to `(Q, H₀)`!
  let instFQ : Fintype Q := Fintype.ofFinite Q
  let instFH : Fintype H₀ := Fintype.ofFinite H₀
  have h10 := @local_tower_sum_ge_vfour G _ _ Q H₀ instFQ instFH eV4
    (fun h hh q hq => (Subgroup.mem_normalizer_iff.mp (hH₀_le_N hh) q).mp hq)
    hinf (by rwa [← @Nat.card_eq_fintype_card _ instFH]) hH₀_nontriv
  rw [← @Nat.card_eq_fintype_card _ instFH] at h10
  have hsub : Finset.univ.filter (fun K : Subgroup G =>
        ∃ L : Subgroup H₀, IsCyclic L ∧ K = Q ⊔ L.map H₀.subtype) ⊆
      Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q) := by
    intro K hK
    rw [Finset.mem_filter] at hK ⊢
    rcases hK.2 with ⟨L, _, rfl⟩
    exact ⟨Finset.mem_univ _, sup_map_mem_localTower Q H₀ hH₀_le_N hinf hH₀_odd L⟩
  have hsum_ge : 10 * Nat.card H₀ ≤
      ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q), Nat.card (MulAut M) :=
    h10.trans (Finset.sum_le_sum_of_subset hsub)
  constructor
  · rcases hrange_cases with h3 | h6
    · rw [hN_card, h3]; omega
    · rw [hN_card, h6]; omega
  · intro hn2
    rcases hrange_cases with h3 | h6
    · rw [hN_card, h3]; omega
    · exact absurd (by rw [h6]; decide) hn2

private def q8ToV4 : QuaternionGroup 2 →* KleinFour where
  toFun
    | .a i => (1, Multiplicative.ofAdd (i.val : ZMod 2))
    | .xa i => (Multiplicative.ofAdd 1, Multiplicative.ofAdd (i.val : ZMod 2))
  map_one' := rfl
  map_mul' := by decide

private def q8Sec : KleinFour → QuaternionGroup 2 := fun v =>
  if v.1 = 1 then
    if v.2 = 1 then .a 0 else .a 1
  else
    if v.2 = 1 then .xa 0 else .xa 1

private theorem q8ToV4_q8Sec (v : KleinFour) : q8ToV4 (q8Sec v) = v := by
  revert v; decide

private theorem q8ToV4_ker_eq_center (x : QuaternionGroup 2) :
    q8ToV4 x = 1 ↔ x ∈ Subgroup.center (QuaternionGroup 2) := by
  rw [Subgroup.mem_center_iff]
  revert x; decide

private theorem q8ToV4_aut_q8Sec (φ : MulAut (QuaternionGroup 2)) (x : QuaternionGroup 2) :
    q8ToV4 (φ (q8Sec (q8ToV4 x))) = q8ToV4 (φ x) := by
  have hker : q8ToV4 (q8Sec (q8ToV4 x) * x⁻¹) = 1 := by
    rw [map_mul, map_inv, q8ToV4_q8Sec, mul_inv_cancel]
  have hcent : q8Sec (q8ToV4 x) * x⁻¹ ∈ Subgroup.center (QuaternionGroup 2) :=
    (q8ToV4_ker_eq_center _).mp hker
  have hφcent : φ (q8Sec (q8ToV4 x) * x⁻¹) ∈ Subgroup.center (QuaternionGroup 2) := by
    rw [Subgroup.mem_center_iff]
    intro y
    obtain ⟨z, rfl⟩ := φ.surjective y
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hcent z]
  have h1 : q8ToV4 (φ (q8Sec (q8ToV4 x))) * (q8ToV4 (φ x))⁻¹ = 1 := by
    rw [← map_inv, ← map_mul, ← map_inv, ← map_mul]
    exact (q8ToV4_ker_eq_center _).mpr hφcent
  exact eq_of_mul_inv_eq_one h1

private def q8AutToV4Aut : MulAut (QuaternionGroup 2) →* MulAut KleinFour where
  toFun φ :=
    { toFun := fun v => q8ToV4 (φ (q8Sec v))
      invFun := fun v => q8ToV4 (φ.symm (q8Sec v))
      left_inv := fun v => by
        dsimp only
        rw [q8ToV4_aut_q8Sec, φ.symm_apply_apply, q8ToV4_q8Sec]
      right_inv := fun v => by
        dsimp only
        rw [q8ToV4_aut_q8Sec, φ.apply_symm_apply, q8ToV4_q8Sec]
      map_mul' := fun v₁ v₂ => by
        have hsec : q8ToV4 (q8Sec v₁ * q8Sec v₂) = v₁ * v₂ := by
          rw [map_mul, q8ToV4_q8Sec, q8ToV4_q8Sec]
        rw [← hsec, q8ToV4_aut_q8Sec, map_mul, map_mul] }
  map_one' := by
    apply MulEquiv.ext; intro v
    exact q8ToV4_q8Sec v
  map_mul' φ₁ φ₂ := by
    apply MulEquiv.ext; intro v
    exact (q8ToV4_aut_q8Sec φ₁ (φ₂ (q8Sec v))).symm

private def q8SwapFun : QuaternionGroup 2 → QuaternionGroup 2
  | .a 0 => .a 0
  | .a 1 => .xa 0
  | .a 2 => .a 2
  | .a 3 => .xa 2
  | .xa 0 => .a 1
  | .xa 1 => .xa 3
  | .xa 2 => .a 3
  | .xa 3 => .xa 1

private def q8Swap : MulAut (QuaternionGroup 2) where
  toFun := q8SwapFun
  invFun := q8SwapFun
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

private theorem q8AutToV4Aut_conj (q : QuaternionGroup 2) :
    q8AutToV4Aut (MulAut.conj q) = 1 := by
  apply MulEquiv.ext; intro v
  change q8ToV4 (q * q8Sec v * q⁻¹) = v
  rw [map_mul, map_mul, map_inv, q8ToV4_q8Sec, mul_comm (q8ToV4 q), mul_assoc, mul_inv_cancel, mul_one]

private theorem q8AutToV4Aut_q8Swap : q8AutToV4Aut q8Swap = vfourSwap := by
  apply MulEquiv.ext
  intro v; revert v; decide

open Classical in
private theorem localTower_sum_ge_of_qeight_index_two {G : Type*} [Group G] [Fintype G]
    (Q : Subgroup G) (eQ8 : Q ≃* QuaternionGroup 2)
    (hnot2 : ¬ IsPGroup 2 Q.normalizerMonoidHom.range)
    (hcent_n4 : ¬ 4 ∣ Nat.card (Subgroup.centralizer (Q : Set G))) :
    Nat.card (Subgroup.normalizer (Q : Set G)) ≤
      ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q),
        Nat.card (MulAut M) := by
  let N : Subgroup G := Subgroup.normalizer (Q : Set G)
  have hQcard : Nat.card Q = 8 := by
    rw [Nat.card_congr eQ8.toEquiv, Nat.card_eq_fintype_card]; decide
  -- Define the index-`2` subgroup `A₄ = (zpowers vfourCycle).comap q8AutToV4Aut ≤ MulAut Q₈`.
  let A₄ : Subgroup (MulAut (QuaternionGroup 2)) := (Subgroup.zpowers vfourCycle).comap q8AutToV4Aut
  have hA₄_idx : A₄.index = 2 := by
    have hidx3 : (Subgroup.zpowers vfourCycle).index = 2 := by
      have hlag := Subgroup.card_mul_index (Subgroup.zpowers vfourCycle)
      rw [zpowers_vfourCycle_card, card_mulAut_kleinFour] at hlag
      omega
    have hnorm3 : (Subgroup.zpowers vfourCycle).Normal := normal_of_index_eq_two hidx3
    let π : MulAut (QuaternionGroup 2) →* MulAut KleinFour ⧸ Subgroup.zpowers vfourCycle :=
      (QuotientGroup.mk' (Subgroup.zpowers vfourCycle)).comp q8AutToV4Aut
    have hkerπ : π.ker = A₄ := by
      ext φ
      simp [π, A₄, MonoidHom.mem_ker, Subgroup.mem_comap, QuotientGroup.eq_one_iff]
    have hcard_q : Nat.card (MulAut KleinFour ⧸ Subgroup.zpowers vfourCycle) = 2 := by
      rw [← Subgroup.index_eq_card, hidx3]
    have hdvd2 : A₄.index ∣ 2 := by
      have hdvd := Subgroup.card_subgroup_dvd_card π.range
      rw [hcard_q] at hdvd
      rw [Subgroup.index_eq_card, ← hkerπ,
        Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv]
      exact hdvd
    have hne1 : A₄.index ≠ 1 := by
      intro h1
      have htop : A₄ = ⊤ := Subgroup.index_eq_one.mp h1
      have hmem : q8Swap ∈ A₄ := htop.symm ▸ Subgroup.mem_top q8Swap
      have hsw : vfourSwap ∈ Subgroup.zpowers vfourCycle := by
        change q8AutToV4Aut q8Swap ∈ Subgroup.zpowers vfourCycle at hmem
        rwa [q8AutToV4Aut_q8Swap] at hmem
      have hpow3 : vfourSwap ^ 3 = 1 := by
        rcases hsw with ⟨r, hr⟩
        change vfourCycle ^ r = vfourSwap at hr
        rw [← hr, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
          vfourCycle_pow_three, one_zpow]
      have h1' := congrArg (fun f : MulAut KleinFour => f (Multiplicative.ofAdd 1, 1)) hpow3
      exact absurd h1' (by decide)
    have hle2 : A₄.index ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    have hpos : 0 < A₄.index := by
      have hlag := Subgroup.card_mul_index A₄
      have h24 : 0 < Nat.card (MulAut (QuaternionGroup 2)) := Nat.card_pos
      nlinarith
    omega
  have hA₄_card : Nat.card A₄ = 12 := by
    have hlag := Subgroup.card_mul_index A₄
    rw [hA₄_idx, card_mulAut_quaternion_eight] at hlag
    omega
  let A₄Q : Subgroup (MulAut Q) := A₄.comap (MulAut.congr eQ8).toMonoidHom
  have hA₄Q_idx : A₄Q.index = 2 := by
    have hcard : Nat.card A₄Q = 12 := by
      let e : A₄Q ≃ A₄ :=
        { toFun := fun x => ⟨MulAut.congr eQ8 x.1, x.2⟩
          invFun := fun y => ⟨(MulAut.congr eQ8).symm y.1, by
            change MulAut.congr eQ8 ((MulAut.congr eQ8).symm y.1) ∈ A₄
            rw [(MulAut.congr eQ8).apply_symm_apply]; exact y.2⟩
          left_inv := fun x => Subtype.ext ((MulAut.congr eQ8).symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext ((MulAut.congr eQ8).apply_symm_apply y.1) }
      rw [Nat.card_congr e, hA₄_card]
    have hlag := Subgroup.card_mul_index A₄Q
    rw [hcard, card_mulAut_congr eQ8, card_mulAut_quaternion_eight] at hlag
    omega
  have hA₄Q_card : Nat.card A₄Q = 12 := by
    have hlag := Subgroup.card_mul_index A₄Q
    rw [hA₄Q_idx, card_mulAut_congr eQ8, card_mulAut_quaternion_eight] at hlag
    omega
  have hA₄Q_norm : A₄Q.Normal := normal_of_index_eq_two hA₄Q_idx
  let N₀ : Subgroup N := A₄Q.comap Q.normalizerMonoidHom
  have hN₀_idx_dvd2 : N₀.index ∣ 2 := by
    let π : N →* MulAut Q ⧸ A₄Q := (QuotientGroup.mk' A₄Q).comp Q.normalizerMonoidHom
    have hkerπ : π.ker = N₀ := by
      ext n
      simp [π, N₀, MonoidHom.mem_ker, Subgroup.mem_comap, QuotientGroup.eq_one_iff]
    have hcard_q : Nat.card (MulAut Q ⧸ A₄Q) = 2 := by
      rw [← Subgroup.index_eq_card, hA₄Q_idx]
    rw [Subgroup.index_eq_card, ← hkerπ,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv, ← hcard_q]
    exact Subgroup.card_subgroup_dvd_card π.range
  have hN_le_2N₀ : Nat.card N ≤ 2 * Nat.card N₀ := by
    have hlag := Subgroup.card_mul_index N₀
    have hle2 : N₀.index ≤ 2 := Nat.le_of_dvd (by decide) hN₀_idx_dvd2
    nlinarith
  have hQ_le_N₀ : Q ≤ N₀.map N.subtype := fun q hq => by
    have hqN : q ∈ N := Subgroup.le_normalizer hq
    refine ⟨⟨q, hqN⟩, ?_, rfl⟩
    change q8AutToV4Aut (MulAut.congr eQ8 (Q.normalizerMonoidHom ⟨q, hqN⟩)) ∈ Subgroup.zpowers vfourCycle
    have hconj : MulAut.congr eQ8 (Q.normalizerMonoidHom ⟨q, hqN⟩) = MulAut.conj (eQ8 ⟨q, hq⟩) := by
      apply MulEquiv.ext
      intro x
      obtain ⟨y, rfl⟩ := eQ8.surjective x
      simp only [MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
        MulAut.conj_apply, ← map_inv, ← map_mul]
      congr 1
    rw [hconj, q8AutToV4Aut_conj]
    exact (Subgroup.zpowers vfourCycle).one_mem
  let N₀_G : Subgroup G := N₀.map N.subtype
  have hN₀G_le_N : N₀_G ≤ N := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hN₀G_card : Nat.card N₀_G = Nat.card N₀ :=
    (Nat.card_congr (Subgroup.equivMapOfInjective N₀ N.subtype N.subtype_injective).toEquiv).symm
  -- Show `Nat.card N₀ ∣ 12 * Nat.card C_G(Q)` and hence `¬ 16 ∣ Nat.card N₀`, so `Odd (Q.subgroupOf N₀_G).index`!
  have hker_card : Nat.card Q.normalizerMonoidHom.ker = Nat.card (Subgroup.centralizer (Q : Set G)) := by
    have hle : Subgroup.centralizer (Q : Set G) ≤ N := fun x hx => by
      rw [Subgroup.mem_normalizer_iff]
      intro q
      constructor
      · intro hq
        have h1 : x * q * x⁻¹ = q := by rw [← Subgroup.mem_centralizer_iff.mp hx q hq]; group
        rwa [h1]
      · intro hxq
        have h2 : (x * q * x⁻¹) * x = x * (x * q * x⁻¹) := Subgroup.mem_centralizer_iff.mp hx _ hxq
        have h3 : q = x * q * x⁻¹ := by
          calc q = x⁻¹ * ((x * q * x⁻¹) * x) := by group
            _ = x⁻¹ * (x * (x * q * x⁻¹)) := by rw [h2]
            _ = x * q * x⁻¹ := by group
        exact h3.symm ▸ hxq
    rw [Subgroup.normalizerMonoidHom_ker]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  let ψ₀ : N₀ →* A₄Q :=
    { toFun := fun x => ⟨Q.normalizerMonoidHom x.1, x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _) }
  have hkerψ₀ : Nat.card ψ₀.ker = Nat.card (Subgroup.centralizer (Q : Set G)) := by
    let eK : ψ₀.ker ≃ Q.normalizerMonoidHom.ker :=
      { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
        invFun := fun y => ⟨⟨y.1, by change Q.normalizerMonoidHom y.1 ∈ A₄Q; rw [y.2]; exact A₄Q.one_mem⟩,
          Subtype.ext y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eK, hker_card]
  have hN₀_dvd : Nat.card N₀ ∣ Nat.card (Subgroup.centralizer (Q : Set G)) * 12 := by
    have hlag := Subgroup.card_mul_index ψ₀.ker
    rw [hkerψ₀, Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ₀).toEquiv] at hlag
    rw [← hlag]
    exact Nat.mul_dvd_mul_left _ (hA₄Q_card ▸ Subgroup.card_subgroup_dvd_card ψ₀.range)
  let Q_N₀ : Subgroup N₀_G := Q.subgroupOf N₀_G
  have hQN₀_norm : Q_N₀.Normal :=
    ⟨fun ⟨q, _⟩ hq ⟨m, hm⟩ => (Subgroup.mem_normalizer_iff.mp (hN₀G_le_N hm) q).mp hq⟩
  have hQN₀_card : Nat.card Q_N₀ = 8 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ_le_N₀).toEquiv, hQcard]
  have hQN₀_idx_odd : ¬ 2 ∣ Q_N₀.index := by
    intro h2
    have h16 : 16 ∣ Nat.card N₀ := by
      have hlag := Subgroup.card_mul_index Q_N₀
      rw [hQN₀_card, hN₀G_card] at hlag
      rcases h2 with ⟨t, ht⟩
      exact ⟨t, by linarith⟩
    have h16' : 16 ∣ Nat.card (Subgroup.centralizer (Q : Set G)) * 12 := h16.trans hN₀_dvd
    have h4' : 4 ∣ Nat.card (Subgroup.centralizer (Q : Set G)) * 3 := by
      rcases h16' with ⟨t, ht⟩
      exact ⟨t, by omega⟩
    exact hcent_n4 ((by decide : Nat.Coprime 4 3).dvd_of_dvd_mul_right h4')
  have hcop : Nat.Coprime (Nat.card Q_N₀) Q_N₀.index := by
    rw [hQN₀_card]
    have : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [this]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hQN₀_idx_odd).pow_left 3
  obtain ⟨H₀_N, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  let H₀ : Subgroup G := H₀_N.map N₀_G.subtype
  have hH₀_le_N : H₀ ≤ N := by rintro _ ⟨x, _, rfl⟩; exact hN₀G_le_N x.2
  have hH₀_card : Nat.card H₀ = Q_N₀.index := by
    have hc : Nat.card H₀ = Nat.card H₀_N :=
      (Nat.card_congr (Subgroup.equivMapOfInjective H₀_N N₀_G.subtype N₀_G.subtype_injective).toEquiv).symm
    rw [hc]; exact hcomp.card_right
  have h8H₀ : 8 * Nat.card H₀ = Nat.card N₀ := by
    have hlag := Subgroup.card_mul_index Q_N₀
    rw [hQN₀_card, hN₀G_card, ← hH₀_card] at hlag
    exact hlag
  have hH₀_odd : Odd (Nat.card H₀) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd, hH₀_card]; exact hQN₀_idx_odd
  have hinf : Q ⊓ H₀ = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxQ, ⟨h, hh, rfl⟩⟩
    have hmem : h ∈ Q_N₀ ⊓ H₀_N := ⟨hxQ, hh⟩
    rw [disjoint_iff.mp hcomp.disjoint, Subgroup.mem_bot] at hmem
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hmem)
  -- Show `H₀` acts nontrivially on `Q` (because `3 ∣ |N_G(Q)/C_G(Q)|`, `[N : N₀] ∣ 2`, and `Q` acts as a `2`-group!).
  have h3_dvd_range : 3 ∣ Nat.card Q.normalizerMonoidHom.range := by
    have hdvd24 : Nat.card Q.normalizerMonoidHom.range ∣ 24 := by
      have h := Subgroup.card_subgroup_dvd_card Q.normalizerMonoidHom.range
      rwa [card_mulAut_congr eQ8, card_mulAut_quaternion_eight] at h
    by_contra hn3
    have hcop3 : Nat.Coprime (Nat.card Q.normalizerMonoidHom.range) 3 :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr hn3).symm
    have hdvd8 : Nat.card Q.normalizerMonoidHom.range ∣ 8 :=
      hcop3.dvd_of_dvd_mul_right (by simpa using hdvd24)
    have hdvd23 : Nat.card Q.normalizerMonoidHom.range ∣ 2 ^ 3 := hdvd8
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd23
    exact hnot2 (IsPGroup.of_card hr)
  have hH₀_nontriv : ¬ H₀ ≤ Subgroup.centralizer (Q : Set G) := by
    intro hleC
    -- If `H₀ ≤ C_G(Q)`, then `N₀_G = Q * H₀` acts on `Q` only by inner automorphisms (`|ψ₀.range| ∣ 8`)!
    have hN₀_dvd_8C : Nat.card N₀ ∣ 8 * Nat.card (Subgroup.centralizer (Q : Set G)) := by
      have hH₀_dvd_C : Nat.card H₀ ∣ Nat.card (Subgroup.centralizer (Q : Set G)) :=
        Subgroup.card_dvd_of_le hleC
      rw [← h8H₀]
      exact Nat.mul_dvd_mul_left 8 hH₀_dvd_C
    -- Yet `3 * |C_G(Q)| ∣ |N| = |N₀| * [N : N₀]` and `[N : N₀] ∣ 2`, so `3 * |C_G(Q)| ∣ |N₀|`!
    have h3C_dvd_N : Nat.card (Subgroup.centralizer (Q : Set G)) * 3 ∣ Nat.card N := by
      have hlag := Subgroup.card_mul_index Q.normalizerMonoidHom.ker
      rw [hker_card, Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivRange Q.normalizerMonoidHom).toEquiv] at hlag
      rw [← hlag]
      exact Nat.mul_dvd_mul_left _ h3_dvd_range
    have h3C_dvd_N₀ : Nat.card (Subgroup.centralizer (Q : Set G)) * 3 ∣ Nat.card N₀ := by
      have hlag := Subgroup.card_mul_index N₀
      rw [← hlag] at h3C_dvd_N
      have h3_dvd_mul : 3 ∣ (Nat.card N₀ / Nat.card (Subgroup.centralizer (Q : Set G))) * N₀.index := by
        have hC_dvd_N₀ : Nat.card (Subgroup.centralizer (Q : Set G)) ∣ Nat.card N₀ := by
          have h := Subgroup.card_mul_index ψ₀.ker
          rw [hkerψ₀] at h
          exact ⟨ψ₀.ker.index, h.symm⟩
        have h1 : Nat.card (Subgroup.centralizer (Q : Set G)) * 3 ∣
            Nat.card (Subgroup.centralizer (Q : Set G)) *
              ((Nat.card N₀ / Nat.card (Subgroup.centralizer (Q : Set G))) * N₀.index) := by
          rwa [← mul_assoc, Nat.mul_div_cancel' hC_dvd_N₀]
        exact (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp h1
      have hcop3 : Nat.Coprime 3 N₀.index :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr fun h3 => by
          have := Nat.le_of_dvd (by decide) (h3.trans hN₀_idx_dvd2); omega)
      have h3_div : 3 ∣ Nat.card N₀ / Nat.card (Subgroup.centralizer (Q : Set G)) :=
        hcop3.dvd_of_dvd_mul_right h3_dvd_mul
      have hC_dvd_N₀ : Nat.card (Subgroup.centralizer (Q : Set G)) ∣ Nat.card N₀ := by
        have h := Subgroup.card_mul_index ψ₀.ker
        rw [hkerψ₀] at h
        exact ⟨ψ₀.ker.index, h.symm⟩
      rcases h3_div with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      calc Nat.card N₀ = Nat.card (Subgroup.centralizer (Q : Set G)) *
            (Nat.card N₀ / Nat.card (Subgroup.centralizer (Q : Set G))) := (Nat.mul_div_cancel' hC_dvd_N₀).symm
        _ = Nat.card (Subgroup.centralizer (Q : Set G)) * (3 * t) := by rw [ht]
        _ = Nat.card (Subgroup.centralizer (Q : Set G)) * 3 * t := by ring
    have h3_dvd_8 : 3 ∣ 8 :=
      (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp (by
        have h := h3C_dvd_N₀.trans hN₀_dvd_8C
        rwa [mul_comm 8] at h)
    exact absurd h3_dvd_8 (by decide)
  -- Apply `local_tower_sum_ge_qeight` to `(Q, H₀)`!
  let instFQ : Fintype Q := Fintype.ofFinite Q
  let instFH : Fintype H₀ := Fintype.ofFinite H₀
  have h16 := @local_tower_sum_ge_qeight G _ _ Q H₀ instFQ instFH eQ8
    (fun h hh q hq => (Subgroup.mem_normalizer_iff.mp (hH₀_le_N hh) q).mp hq)
    hinf (by rwa [← @Nat.card_eq_fintype_card _ instFH]) hH₀_nontriv
  rw [← @Nat.card_eq_fintype_card _ instFH] at h16
  have hsub : Finset.univ.filter (fun K : Subgroup G =>
        ∃ L : Subgroup H₀, IsCyclic L ∧ K = Q ⊔ L.map H₀.subtype) ⊆
      Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q) := by
    intro K hK
    rw [Finset.mem_filter] at hK ⊢
    rcases hK.2 with ⟨L, _, rfl⟩
    exact ⟨Finset.mem_univ _, sup_map_mem_localTower Q H₀ hH₀_le_N hinf hH₀_odd L⟩
  have hsum_ge : 16 * Nat.card H₀ ≤
      ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q), Nat.card (MulAut M) :=
    h16.trans (Finset.sum_le_sum_of_subset hsub)
  change Nat.card N ≤ _
  omega

/-! #### Finite subgroup classifications (`V₄`, `D₈`, `SD₁₆`) and cyclic-maximal Sylow-2 bounds -/

private theorem card_kleinFour : Nat.card KleinFour = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

private theorem card_quaternion_eight : Nat.card (QuaternionGroup 2) = 8 := by
  rw [Nat.card_eq_fintype_card]; decide

private theorem zmodTwo_mul_cases (z : Multiplicative (ZMod 2)) :
    z = 1 ∨ z = Multiplicative.ofAdd 1 := by
  revert z; decide

private theorem kleinFour_sq (v : KleinFour) : v ^ 2 = 1 := by
  revert v; decide

private theorem kleinFour_ne_one_cases (v : KleinFour) (hv : v ≠ 1) :
    v = (Multiplicative.ofAdd 1, 1) ∨ v = (1, Multiplicative.ofAdd 1) ∨
      v = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) := by
  revert v hv; decide

private theorem noncyclic_card_four_equiv_kleinFour {Q : Type*} [Group Q] [Finite Q]
    (hcard : Nat.card Q = 4) (hnc : ¬ IsCyclic Q) :
    Nonempty (Q ≃* KleinFour) := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  have hsq : ∀ x : Q, x ^ 2 = 1 := by
    intro x
    have hdvd : orderOf x ∣ 4 := by rw [← hcard]; exact orderOf_dvd_natCard x
    have hne4 : orderOf x ≠ 4 := fun h4 => hnc (isCyclic_of_orderOf_eq_card x (by rw [h4, hcard]))
    have hle4 : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < orderOf x := orderOf_pos x
    interval_cases ho : orderOf x
    · rw [orderOf_eq_one_iff.mp ho, one_pow]
    · rw [← ho]; exact pow_orderOf_eq_one x
    · exact absurd hdvd (by decide)
    · exact (hne4 rfl).elim
  have hcomm : ∀ x y : Q, x * y = y * x := by
    intro x y
    have hinv : ∀ z : Q, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hsq z)
    calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hinv y, hinv x]
  have hex_a : ∃ a : Q, a ≠ 1 := by
    by_contra h; push Not at h
    have : Fintype.card Q ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => (h x).trans (h y).symm
    rw [Nat.card_eq_fintype_card] at hcard; omega
  obtain ⟨a, ha1⟩ := hex_a
  have hex_b : ∃ b : Q, b ≠ 1 ∧ b ≠ a := by
    by_contra h; push Not at h
    have hsub : (Finset.univ : Finset Q) ⊆ ({1, a} : Finset Q) := by
      intro x _
      by_cases hx1 : x = 1
      · simp [hx1]
      · simp [h x hx1]
    have hle := Finset.card_le_card hsub
    have hpair : ({1, a} : Finset Q).card ≤ 2 :=
      (Finset.card_insert_le 1 {a}).trans (by simp)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard] at hle
    omega
  obtain ⟨b, hb1, hba⟩ := hex_b
  let φ : KleinFour →* Q :=
    { toFun := fun v => a ^ (Multiplicative.toAdd v.1).val * b ^ (Multiplicative.toAdd v.2).val
      map_one' := by simp
      map_mul' := fun v₁ v₂ => by
        have h1 : a ^ (Multiplicative.toAdd (v₁.1 * v₂.1)).val =
            a ^ (Multiplicative.toAdd v₁.1).val * a ^ (Multiplicative.toAdd v₂.1).val := by
          change a ^ (Multiplicative.toAdd v₁.1 + Multiplicative.toAdd v₂.1).val = _
          rw [ZMod.val_add, pow_mod_of_pow_eq_one_aux (hsq a), pow_add]
        have h2 : b ^ (Multiplicative.toAdd (v₁.2 * v₂.2)).val =
            b ^ (Multiplicative.toAdd v₁.2).val * b ^ (Multiplicative.toAdd v₂.2).val := by
          change b ^ (Multiplicative.toAdd v₁.2 + Multiplicative.toAdd v₂.2).val = _
          rw [ZMod.val_add, pow_mod_of_pow_eq_one_aux (hsq b), pow_add]
        change a ^ (Multiplicative.toAdd (v₁.1 * v₂.1)).val *
            b ^ (Multiplicative.toAdd (v₁.2 * v₂.2)).val = _
        rw [h1, h2]
        have hcb : a ^ (Multiplicative.toAdd v₂.1).val * b ^ (Multiplicative.toAdd v₁.2).val =
            b ^ (Multiplicative.toAdd v₁.2).val * a ^ (Multiplicative.toAdd v₂.1).val :=
          hcomm _ _
        calc _ = a ^ (Multiplicative.toAdd v₁.1).val *
                (a ^ (Multiplicative.toAdd v₂.1).val * b ^ (Multiplicative.toAdd v₁.2).val) *
                b ^ (Multiplicative.toAdd v₂.2).val := by group
          _ = a ^ (Multiplicative.toAdd v₁.1).val *
                (b ^ (Multiplicative.toAdd v₁.2).val * a ^ (Multiplicative.toAdd v₂.1).val) *
                b ^ (Multiplicative.toAdd v₂.2).val := by rw [hcb]
          _ = _ := by group }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one']
    intro ⟨u, v⟩
    constructor
    · intro h1
      rcases zmodTwo_mul_cases u with rfl | rfl <;> rcases zmodTwo_mul_cases v with rfl | rfl
      · rfl
      · exfalso; apply hb1; simpa [φ, ZMod.val_one] using h1
      · exfalso; apply ha1; simpa [φ, ZMod.val_one] using h1
      · exfalso
        have hab : a * b = 1 := by simpa [φ, ZMod.val_one] using h1
        have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hsq a)
        have hba' : b = a := by rw [← ha_inv]; exact eq_inv_of_mul_eq_one_right hab
        exact hba hba'
    · intro h; rw [h, map_one]
  refine ⟨(MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hcard, card_kleinFour]⟩)).symm⟩

private theorem dihedral_four_center_card :
    Nat.card (Subgroup.center (DihedralGroup 4)) = 2 := by
  have hmem : ∀ x : DihedralGroup 4,
      x ∈ Subgroup.center (DihedralGroup 4) ↔ x = .r 0 ∨ x = .r 2 := by
    intro x
    rw [Subgroup.mem_center_iff]
    revert x; decide
  let e : Subgroup.center (DihedralGroup 4) ≃ Bool :=
    { toFun := fun x => decide (x.1 = .r 0)
      invFun := fun b => if b then ⟨.r 0, (hmem _).mpr (Or.inl rfl)⟩
        else ⟨.r 2, (hmem _).mpr (Or.inr rfl)⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases (hmem x).mp hx with rfl | rfl
        · dsimp only; simp
        · dsimp only
          have hdec : decide ((DihedralGroup.r (2 : ZMod 4)) = .r 0) = false := by decide
          rw [hdec]; rfl
      right_inv := fun b => by
        cases b with
        | false => change decide ((DihedralGroup.r (2 : ZMod 4)) = .r 0) = false; decide
        | true => change decide ((DihedralGroup.r (0 : ZMod 4)) = .r 0) = true; decide }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

private def sd4ToV4 : SemidihedralGroup 4 →* KleinFour where
  toFun g := (Multiplicative.ofAdd (g.fst.val : ZMod 2), Multiplicative.ofAdd g.snd)
  map_one' := rfl
  map_mul' := by decide

private def sd4C8 : Subgroup (SemidihedralGroup 4) :=
  (Subgroup.zpowers ((Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative (ZMod 2))) : KleinFour)).comap sd4ToV4

private def sd4D8 : Subgroup (SemidihedralGroup 4) :=
  (Subgroup.zpowers (((1 : Multiplicative (ZMod 2)), Multiplicative.ofAdd (1 : ZMod 2)) : KleinFour)).comap sd4ToV4

private def sd4Q8 : Subgroup (SemidihedralGroup 4) :=
  (Subgroup.zpowers ((Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)) : KleinFour)).comap sd4ToV4

private theorem sd4C8_isCyclic : IsCyclic sd4C8 := by
  have hmem : (⟨1, 0⟩ : SemidihedralGroup 4) ∈ sd4C8 := by
    refine ⟨1, ?_⟩; decide
  have hord : orderOf (⟨⟨1, 0⟩, hmem⟩ : sd4C8) = 8 := by
    rw [← Subgroup.orderOf_coe]
    change orderOf (⟨1, 0⟩ : SemidihedralGroup 4) = 8
    rw [orderOf_eq_iff (by decide : 0 < 8)]
    refine ⟨by decide, fun m hm hmpos => ?_⟩
    interval_cases m <;> decide
  have hcard : Nat.card sd4C8 = 8 := by
    have hiff : ∀ g : SemidihedralGroup 4, g ∈ sd4C8 ↔ g.snd = 0 := by
      intro g
      dsimp only [sd4C8, Subgroup.mem_comap]
      constructor
      · rintro ⟨r, hr⟩
        have h2 : (sd4ToV4 g).2 = 1 := by
          have := congrArg Prod.snd hr
          simpa using this.symm
        change Multiplicative.ofAdd g.snd = 1 at h2
        exact Multiplicative.ofAdd.injective h2
      · intro h0
        have hcases : (g.fst.val : ZMod 2) = 0 ∨ (g.fst.val : ZMod 2) = 1 := by
          generalize (g.fst.val : ZMod 2) = z; revert z; decide
        rcases hcases with h | h
        · refine ⟨0, ?_⟩
          apply Prod.ext
          · change (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (g.fst.val : ZMod 2)
            rw [h]; rfl
          · change (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd g.snd
            rw [h0]; rfl
        · refine ⟨1, ?_⟩
          apply Prod.ext
          · change Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd (g.fst.val : ZMod 2)
            rw [h]
          · change (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd g.snd
            rw [h0]; rfl
    let e : sd4C8 ≃ ZMod 8 :=
      { toFun := fun x => x.1.fst
        invFun := fun a => ⟨⟨a, 0⟩, (hiff _).mpr rfl⟩
        left_inv := fun ⟨⟨a, b⟩, h⟩ => Subtype.ext (SemidihedralGroup.ext rfl ((hiff _).mp h).symm)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide
  exact isCyclic_of_orderOf_eq_card (⟨⟨1, 0⟩, hmem⟩ : sd4C8) (by rw [hord, hcard])

private def sd4D8Hom : DihedralGroup 4 →* SemidihedralGroup 4 where
  toFun
    | .r i => ⟨((2 * i.val : ℕ) : ZMod 8), 0⟩
    | .sr i => ⟨((2 * (-i).val : ℕ) : ZMod 8), 1⟩
  map_one' := rfl
  map_mul' := by decide

private theorem sd4D8Hom_inj : Function.Injective sd4D8Hom := by
  intro x y h; revert x y h; decide

private theorem sd4D8Hom_surj : ∀ g : SemidihedralGroup 4, g.fst.val % 2 = 0 →
    ∃ x : DihedralGroup 4, sd4D8Hom x = g := by
  decide

private theorem sd4D8_equiv_dihedral_four : Nonempty (sd4D8 ≃* DihedralGroup 4) := by
  have hf_mem : ∀ x : DihedralGroup 4, sd4D8Hom x ∈ sd4D8 := by
    intro x
    have hcases : sd4D8Hom x = ⟨0, 0⟩ ∨ sd4D8Hom x = ⟨2, 0⟩ ∨ sd4D8Hom x = ⟨4, 0⟩ ∨
        sd4D8Hom x = ⟨6, 0⟩ ∨ sd4D8Hom x = ⟨0, 1⟩ ∨ sd4D8Hom x = ⟨2, 1⟩ ∨
        sd4D8Hom x = ⟨4, 1⟩ ∨ sd4D8Hom x = ⟨6, 1⟩ := by revert x; decide
    have hmem_even : ∀ a : ZMod 8, a.val % 2 = 0 → ∀ b : ZMod 2, (⟨a, b⟩ : SemidihedralGroup 4) ∈ sd4D8 := by
      intro a ha b
      dsimp only [sd4D8, Subgroup.mem_comap]
      have ha0 : (a.val : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero ha)
      have hb : b = 0 ∨ b = 1 := by revert b; decide
      rcases hb with rfl | rfl
      · refine ⟨0, ?_⟩
        apply Prod.ext
        · change (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (a.val : ZMod 2)
          rw [ha0]; rfl
        · rfl
      · refine ⟨1, ?_⟩
        apply Prod.ext
        · change (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (a.val : ZMod 2)
          rw [ha0]; rfl
        · rfl
    rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] <;> exact hmem_even _ (by decide) _
  let φ : DihedralGroup 4 →* sd4D8 :=
    { toFun := fun x => ⟨sd4D8Hom x, hf_mem x⟩
      map_one' := Subtype.ext (map_one sd4D8Hom)
      map_mul' := fun x y => Subtype.ext (map_mul sd4D8Hom x y) }
  have hφ_inj : Function.Injective φ := fun _ _ h => sd4D8Hom_inj (congrArg Subtype.val h)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨g, hg⟩
    have hg_even : g.fst.val % 2 = 0 := by
      rcases hg with ⟨r, hr⟩
      have h1 := congrArg Prod.fst hr
      have hfst1 : (sd4ToV4 g).1 = 1 := by simpa using h1.symm
      change Multiplicative.ofAdd (g.fst.val : ZMod 2) = 1 at hfst1
      have h0 : (g.fst.val : ZMod 2) = 0 := Multiplicative.ofAdd.injective hfst1
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    obtain ⟨x, hx⟩ := sd4D8Hom_surj g hg_even
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨(MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm⟩

private def sd4Q8Hom : QuaternionGroup 2 →* SemidihedralGroup 4 where
  toFun
    | .a i => ⟨((2 * i.val : ℕ) : ZMod 8), 0⟩
    | .xa i => ⟨((2 * (-i).val + 1 : ℕ) : ZMod 8), 1⟩
  map_one' := rfl
  map_mul' := by decide

private theorem sd4Q8Hom_inj : Function.Injective sd4Q8Hom := by
  intro x y h; revert x y h; decide

private theorem sd4Q8Hom_surj : ∀ g : SemidihedralGroup 4, g.fst.val % 2 = g.snd.val →
    ∃ x : QuaternionGroup 2, sd4Q8Hom x = g := by
  decide

private theorem zmod8_natCast_zmod2_of_mod_eq (a : ZMod 8) (b : ZMod 2) (h : a.val % 2 = b.val) :
    (a.val : ZMod 2) = b := by
  revert a b h; decide

private theorem sd4Q8_equiv_quaternion_eight : Nonempty (sd4Q8 ≃* QuaternionGroup 2) := by
  have hf_mem : ∀ x : QuaternionGroup 2, sd4Q8Hom x ∈ sd4Q8 := by
    intro x
    have hcases : sd4Q8Hom x = ⟨0, 0⟩ ∨ sd4Q8Hom x = ⟨2, 0⟩ ∨ sd4Q8Hom x = ⟨4, 0⟩ ∨
        sd4Q8Hom x = ⟨6, 0⟩ ∨ sd4Q8Hom x = ⟨1, 1⟩ ∨ sd4Q8Hom x = ⟨3, 1⟩ ∨
        sd4Q8Hom x = ⟨5, 1⟩ ∨ sd4Q8Hom x = ⟨7, 1⟩ := by revert x; decide
    have hmem_diag : ∀ g : SemidihedralGroup 4, g.fst.val % 2 = g.snd.val → g ∈ sd4Q8 := by
      intro g hg
      dsimp only [sd4Q8, Subgroup.mem_comap]
      have ha_eq : (g.fst.val : ZMod 2) = g.snd := zmod8_natCast_zmod2_of_mod_eq g.fst g.snd hg
      have hb : g.snd = 0 ∨ g.snd = 1 := by generalize g.snd = b; revert b; decide
      rcases hb with h0 | h1
      · refine ⟨0, ?_⟩
        apply Prod.ext
        · change (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (g.fst.val : ZMod 2)
          rw [ha_eq, h0]; rfl
        · change (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd g.snd
          rw [h0]; rfl
      · refine ⟨1, ?_⟩
        apply Prod.ext
        · change Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd (g.fst.val : ZMod 2)
          rw [ha_eq, h1]
        · change Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd g.snd
          rw [h1]
    rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] <;> exact hmem_diag _ (by decide)
  let φ : QuaternionGroup 2 →* sd4Q8 :=
    { toFun := fun x => ⟨sd4Q8Hom x, hf_mem x⟩
      map_one' := Subtype.ext (map_one sd4Q8Hom)
      map_mul' := fun x y => Subtype.ext (map_mul sd4Q8Hom x y) }
  have hφ_inj : Function.Injective φ := fun _ _ h => sd4Q8Hom_inj (congrArg Subtype.val h)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨g, hg⟩
    have hg_diag : g.fst.val % 2 = g.snd.val := by
      rcases hg with ⟨r, hr⟩
      have h1 := congrArg Prod.fst hr
      have h2 := congrArg Prod.snd hr
      have hEq : (sd4ToV4 g).1 = (sd4ToV4 g).2 := by
        calc (sd4ToV4 g).1 = (Multiplicative.ofAdd (1 : ZMod 2)) ^ r := by simpa using h1.symm
          _ = (sd4ToV4 g).2 := by simpa using h2
      have hmod : (g.fst.val : ZMod 2) = g.snd := Multiplicative.ofAdd.injective hEq
      have hval := congrArg ZMod.val hmod
      rw [ZMod.val_natCast] at hval
      exact hval
    obtain ⟨x, hx⟩ := sd4Q8Hom_surj g hg_diag
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨(MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm⟩

private theorem sd4Q8_centralizer_card :
    Nat.card (Subgroup.centralizer (sd4Q8 : Set (SemidihedralGroup 4))) = 2 := by
  have hmem_q8 : ∀ q : SemidihedralGroup 4, q ∈ sd4Q8 ↔ q.fst.val % 2 = q.snd.val := by
    intro q
    constructor
    · rintro ⟨r, hr⟩
      have h1 := congrArg Prod.fst hr
      have h2 := congrArg Prod.snd hr
      have hEq : (sd4ToV4 q).1 = (sd4ToV4 q).2 := by
        calc (sd4ToV4 q).1 = (Multiplicative.ofAdd (1 : ZMod 2)) ^ r := by simpa using h1.symm
          _ = (sd4ToV4 q).2 := by simpa using h2
      have hmod : (q.fst.val : ZMod 2) = q.snd := Multiplicative.ofAdd.injective hEq
      have hval := congrArg ZMod.val hmod
      rw [ZMod.val_natCast] at hval
      exact hval
    · intro hq
      dsimp only [sd4Q8, Subgroup.mem_comap]
      have ha_eq : (q.fst.val : ZMod 2) = q.snd := zmod8_natCast_zmod2_of_mod_eq q.fst q.snd hq
      have hb : q.snd = 0 ∨ q.snd = 1 := by generalize q.snd = b; revert b; decide
      rcases hb with h0 | h1
      · refine ⟨0, ?_⟩
        apply Prod.ext
        · change (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (q.fst.val : ZMod 2)
          rw [ha_eq, h0]; rfl
        · change (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd q.snd
          rw [h0]; rfl
      · refine ⟨1, ?_⟩
        apply Prod.ext
        · change Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd (q.fst.val : ZMod 2)
          rw [ha_eq, h1]
        · change Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd q.snd
          rw [h1]
  have hcent_iff : ∀ g : SemidihedralGroup 4,
      g ∈ Subgroup.centralizer (sd4Q8 : Set (SemidihedralGroup 4)) ↔
        g = ⟨0, 0⟩ ∨ g = ⟨4, 0⟩ := by
    intro g
    rw [Subgroup.mem_centralizer_iff]
    simp_rw [SetLike.mem_coe, hmem_q8]
    revert g; decide
  let e : Subgroup.centralizer (sd4Q8 : Set (SemidihedralGroup 4)) ≃ Bool :=
    { toFun := fun x => decide (x.1 = ⟨0, 0⟩)
      invFun := fun b => if b then ⟨⟨0, 0⟩, (hcent_iff _).mpr (Or.inl rfl)⟩
        else ⟨⟨4, 0⟩, (hcent_iff _).mpr (Or.inr rfl)⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases (hcent_iff x).mp hx with rfl | rfl
        · dsimp only; simp
        · dsimp only
          have hdec : decide ((⟨4, 0⟩ : SemidihedralGroup 4) = ⟨0, 0⟩) = false := by decide
          rw [hdec]; rfl
      right_inv := fun b => by
        cases b with
        | false => change decide ((⟨4, 0⟩ : SemidihedralGroup 4) = ⟨0, 0⟩) = false; decide
        | true => change decide ((⟨0, 0⟩ : SemidihedralGroup 4) = ⟨0, 0⟩) = true; decide }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

private theorem sd4_sq_eq_one_cases (x : SemidihedralGroup 4) (hx : x ^ 2 = 1) :
    x = ⟨0, 0⟩ ∨ x = ⟨4, 0⟩ ∨ x = ⟨0, 1⟩ ∨ x = ⟨2, 1⟩ ∨ x = ⟨4, 1⟩ ∨ x = ⟨6, 1⟩ := by
  revert x hx; decide

private theorem sd4_v4_compat (x y : SemidihedralGroup 4)
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hxy : (x * y) ^ 2 = 1) :
    ((x = ⟨0, 0⟩ ∨ x = ⟨4, 0⟩ ∨ x = ⟨0, 1⟩ ∨ x = ⟨4, 1⟩) ∧
     (y = ⟨0, 0⟩ ∨ y = ⟨4, 0⟩ ∨ y = ⟨0, 1⟩ ∨ y = ⟨4, 1⟩)) ∨
    ((x = ⟨0, 0⟩ ∨ x = ⟨4, 0⟩ ∨ x = ⟨2, 1⟩ ∨ x = ⟨6, 1⟩) ∧
     (y = ⟨0, 0⟩ ∨ y = ⟨4, 0⟩ ∨ y = ⟨2, 1⟩ ∨ y = ⟨6, 1⟩)) := by
  revert x y hx hy hxy; decide

private theorem sd4_v4_card_A :
    ({⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 1⟩, ⟨4, 1⟩} : Finset (SemidihedralGroup 4)).card = 4 := by
  decide

private theorem sd4_v4_card_B :
    ({⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 1⟩, ⟨6, 1⟩} : Finset (SemidihedralGroup 4)).card = 4 := by
  decide

private theorem sd4_v4_cent_A (g : SemidihedralGroup 4) :
    (∀ a : SemidihedralGroup 4, (a = ⟨0, 0⟩ ∨ a = ⟨4, 0⟩ ∨ a = ⟨0, 1⟩ ∨ a = ⟨4, 1⟩) → a * g = g * a) ↔
      (g = ⟨0, 0⟩ ∨ g = ⟨4, 0⟩ ∨ g = ⟨0, 1⟩ ∨ g = ⟨4, 1⟩) := by
  revert g; decide

private theorem sd4_v4_cent_B (g : SemidihedralGroup 4) :
    (∀ a : SemidihedralGroup 4, (a = ⟨0, 0⟩ ∨ a = ⟨4, 0⟩ ∨ a = ⟨2, 1⟩ ∨ a = ⟨6, 1⟩) → a * g = g * a) ↔
      (g = ⟨0, 0⟩ ∨ g = ⟨4, 0⟩ ∨ g = ⟨2, 1⟩ ∨ g = ⟨6, 1⟩) := by
  revert g; decide

private theorem sd4_ker_sq_cases (x : SemidihedralGroup 4) (hx : sd4ToV4 x = 1) :
    x = (1 : SemidihedralGroup 4) ^ 2 ∨ x = (⟨1, 0⟩ : SemidihedralGroup 4) ^ 2 ∨
      x = (⟨2, 0⟩ : SemidihedralGroup 4) ^ 2 ∨ x = (⟨3, 0⟩ : SemidihedralGroup 4) ^ 2 := by
  revert x hx; decide

private theorem sd4_ker_iff (x : SemidihedralGroup 4) :
    sd4ToV4 x = 1 ↔ x = ⟨0, 0⟩ ∨ x = ⟨2, 0⟩ ∨ x = ⟨4, 0⟩ ∨ x = ⟨6, 0⟩ := by
  revert x; decide

private theorem sd4_ker_finset_card :
    ({⟨0, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩} : Finset (SemidihedralGroup 4)).card = 4 := by
  decide

open Classical in
private theorem semidihedral_four_subgroup_classification (Q : Subgroup (SemidihedralGroup 4))
    (hnot2 : ¬ IsPGroup 2 (MulAut Q)) :
    (Q = sd4Q8 ∧ Nonempty (Q ≃* QuaternionGroup 2) ∧
      Nat.card (Subgroup.centralizer (Q : Set (SemidihedralGroup 4))) = 2) ∨
    (Nat.card Q = 4 ∧ Nonempty (Q ≃* KleinFour) ∧
      Nat.card (Subgroup.centralizer (Q : Set (SemidihedralGroup 4))) = 4) := by
  have hSDcard : Nat.card (SemidihedralGroup 4) = 16 := by
    rw [Nat.card_eq_fintype_card, card_semidihedral (by decide)]; norm_num
  have hQ_p : IsPGroup 2 Q :=
    IsPGroup.of_injective (isPGroup_semidihedral (n := 4) (by decide)) Q.subtype Q.subtype_injective
  have hdvd : Nat.card Q ∣ 16 := by rw [← hSDcard]; exact Subgroup.card_subgroup_dvd_card Q
  have hle16 : Nat.card Q ≤ 16 := Nat.le_of_dvd (by decide) hdvd
  have hpos : 0 < Nat.card Q := Nat.card_pos
  have hQnc : ¬ IsCyclic Q := fun hcyc => hnot2 (isPGroup_mulAut_of_isCyclic_isPGroup hQ_p hcyc)
  have hne16 : Nat.card Q ≠ 16 := fun h16 => by
    have htop : Q = ⊤ := Subgroup.eq_top_of_le_card Q (by rw [h16, hSDcard])
    have e : Q ≃* SemidihedralGroup 4 := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
    have hcard_aut : Nat.card (MulAut Q) = 2 ^ 4 := by
      rw [card_mulAut_congr e, card_mulAut_semidihedral (by decide)]
    exact hnot2 (IsPGroup.of_card hcard_aut)
  have hcard_cases : Nat.card Q = 4 ∨ Nat.card Q = 8 := by
    interval_cases h : Nat.card Q
    · have : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact absurd isCyclic_of_subsingleton hQnc
    · exact absurd (isCyclic_of_prime_card (p := 2) (by simpa using h)) hQnc
    · exact absurd hdvd (by decide)
    · left; rfl
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
    · right; rfl
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
    · exact (hne16 rfl).elim
  rcases hcard_cases with h4 | h8
  · right
    obtain ⟨eV4⟩ := noncyclic_card_four_equiv_kleinFour h4 hQnc
    have hsq : ∀ x ∈ Q, x ^ 2 = 1 := fun x hx => by
      have h1 : (⟨x, hx⟩ : Q) ^ 2 = 1 := by
        apply eV4.injective
        rw [map_pow, map_one]
        exact kleinFour_sq (eV4 ⟨x, hx⟩)
      exact congrArg Subtype.val h1
    have hQ_eq : (∀ x : SemidihedralGroup 4, x ∈ Q ↔ x = ⟨0, 0⟩ ∨ x = ⟨4, 0⟩ ∨ x = ⟨0, 1⟩ ∨ x = ⟨4, 1⟩) ∨
        (∀ x : SemidihedralGroup 4, x ∈ Q ↔ x = ⟨0, 0⟩ ∨ x = ⟨4, 0⟩ ∨ x = ⟨2, 1⟩ ∨ x = ⟨6, 1⟩) := by
      let instF : Fintype Q := Fintype.ofFinite Q
      by_cases hA : ∃ x ∈ Q, x = ⟨0, 1⟩ ∨ x = ⟨4, 1⟩
      · left
        obtain ⟨x₀, hx₀Q, hx₀⟩ := hA
        have hsub : ∀ y ∈ Q, y = ⟨0, 0⟩ ∨ y = ⟨4, 0⟩ ∨ y = ⟨0, 1⟩ ∨ y = ⟨4, 1⟩ := by
          intro y hyQ
          rcases sd4_v4_compat x₀ y (hsq x₀ hx₀Q) (hsq y hyQ) (hsq _ (Q.mul_mem hx₀Q hyQ)) with
            ⟨_, hyA⟩ | ⟨hxB, _⟩
          · exact hyA
          · exfalso; rcases hx₀ with rfl | rfl <;> revert hxB <;> decide
        have hfin_eq : Finset.univ.filter (fun y : SemidihedralGroup 4 => y ∈ Q) =
            ({⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 1⟩, ⟨4, 1⟩} : Finset (SemidihedralGroup 4)) := by
          refine Finset.eq_of_subset_of_card_le (fun y hy => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            simpa using hsub y hy) ?_
          have hcardL : (Finset.univ.filter (fun y : SemidihedralGroup 4 => y ∈ Q)).card = 4 := by
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, h4]
          rw [hcardL, sd4_v4_card_A]
        intro y
        have hmem := congrArg (fun S : Finset (SemidihedralGroup 4) => y ∈ S) hfin_eq
        simpa using hmem
      · right
        push Not at hA
        have hsub : ∀ y ∈ Q, y = ⟨0, 0⟩ ∨ y = ⟨4, 0⟩ ∨ y = ⟨2, 1⟩ ∨ y = ⟨6, 1⟩ := by
          intro y hyQ
          rcases sd4_sq_eq_one_cases y (hsq y hyQ) with h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact absurd h (hA y hyQ).1
          · exact Or.inr (Or.inr (Or.inl h))
          · exact absurd h (hA y hyQ).2
          · exact Or.inr (Or.inr (Or.inr h))
        have hfin_eq : Finset.univ.filter (fun y : SemidihedralGroup 4 => y ∈ Q) =
            ({⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 1⟩, ⟨6, 1⟩} : Finset (SemidihedralGroup 4)) := by
          refine Finset.eq_of_subset_of_card_le (fun y hy => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            simpa using hsub y hy) ?_
          have hcardL : (Finset.univ.filter (fun y : SemidihedralGroup 4 => y ∈ Q)).card = 4 := by
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, h4]
          rw [hcardL, sd4_v4_card_B]
        intro y
        have hmem := congrArg (fun S : Finset (SemidihedralGroup 4) => y ∈ S) hfin_eq
        simpa using hmem
    have hcent_eq : Subgroup.centralizer (Q : Set (SemidihedralGroup 4)) = Q := by
      ext g
      rw [Subgroup.mem_centralizer_iff]
      rcases hQ_eq with hQ1 | hQ2
      · simp_rw [SetLike.mem_coe, hQ1]; exact sd4_v4_cent_A g
      · simp_rw [SetLike.mem_coe, hQ2]; exact sd4_v4_cent_B g
    exact ⟨h4, ⟨eV4⟩, by rw [hcent_eq, h4]⟩
  · -- `Nat.card Q = 8`: index `2` in `SD₁₆`, hence `Q` contains all squares (`ker sd4ToV4`),
    -- so `Q ∈ {sd4C8, sd4D8, sd4Q8}`; only `sd4Q8` fails `IsPGroup 2 (MulAut Q)`!
    left
    have hidx : Q.index = 2 := by
      have hlag := Subgroup.card_mul_index Q
      rw [h8, hSDcard] at hlag; omega
    have hQnorm : Q.Normal := normal_of_index_eq_two hidx
    have hsq_mem : ∀ g : SemidihedralGroup 4, g ^ 2 ∈ Q := fun g => by
      rw [← QuotientGroup.eq_one_iff]
      have hcard_q : Nat.card (SemidihedralGroup 4 ⧸ Q) = 2 := by
        rw [← Subgroup.index_eq_card, hidx]
      have h : (QuotientGroup.mk' Q g) ^ 2 = 1 := by
        have hdvd := orderOf_dvd_natCard (QuotientGroup.mk' Q g)
        rw [hcard_q] at hdvd
        rcases hdvd with ⟨t, ht⟩
        rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
      simpa [map_pow] using h
    have hker_le : sd4ToV4.ker ≤ Q := by
      intro g hg
      rcases sd4_ker_sq_cases g hg with rfl | rfl | rfl | rfl <;> exact hsq_mem _
    have hQ_eq_comap : Q = (Q.map sd4ToV4).comap sd4ToV4 := by
      ext g
      simp only [Subgroup.mem_comap, Subgroup.mem_map]
      constructor
      · intro hg; exact ⟨g, hg, rfl⟩
      · rintro ⟨q, hq, hqEq⟩
        have hker : g * q⁻¹ ∈ sd4ToV4.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hqEq, mul_inv_cancel]
        have hmem := Q.mul_mem (hker_le hker) hq
        simpa [mul_assoc] using hmem
    -- `Q.map sd4ToV4` has cardinality `2` in `KleinFour`, hence equals one of the `3` order-`2` subgroups!
    have hker_card : Nat.card sd4ToV4.ker = 4 := by
      let : Fintype sd4ToV4.ker := Fintype.ofFinite _
      have hfin : Finset.univ.filter (fun x : SemidihedralGroup 4 => x ∈ sd4ToV4.ker) =
          ({⟨0, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩} : Finset (SemidihedralGroup 4)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, MonoidHom.mem_ker,
          Finset.mem_insert, Finset.mem_singleton]
        exact sd4_ker_iff x
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfin, sd4_ker_finset_card]
    have hmap_card : Nat.card (Q.map sd4ToV4) = 2 := by
      let πQ : Q →* Q.map sd4ToV4 :=
        { toFun := fun q => ⟨sd4ToV4 q.1, ⟨q.1, q.2, rfl⟩⟩
          map_one' := Subtype.ext (map_one sd4ToV4)
          map_mul' := fun x y => Subtype.ext (map_mul sd4ToV4 x.1 y.1) }
      have hsurj : Function.Surjective πQ := by
        rintro ⟨_, ⟨q, hq, rfl⟩⟩; exact ⟨⟨q, hq⟩, rfl⟩
      have hkerQ : Nat.card πQ.ker = 4 := by
        let e : πQ.ker ≃ sd4ToV4.ker :=
          { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
            invFun := fun y => ⟨⟨y.1, hker_le y.2⟩, Subtype.ext y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Nat.card_congr e, hker_card]
      have hlag := Subgroup.card_mul_index πQ.ker
      rw [hkerQ, Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πQ hsurj).toEquiv, h8] at hlag
      omega
    have hex_v : ∃ v ∈ Q.map sd4ToV4, v ≠ 1 := by
      by_contra h; push Not at h
      have hbot : Q.map sd4ToV4 = ⊥ := eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (h x hx)
      rw [hbot, Subgroup.card_bot] at hmap_card; omega
    obtain ⟨v, hv_mem, hv1⟩ := hex_v
    have hmap_eq : Q.map sd4ToV4 = Subgroup.zpowers v := by
      have hle : Subgroup.zpowers v ≤ Q.map sd4ToV4 := Subgroup.zpowers_le.mpr hv_mem
      have hord : orderOf v = 2 := by
        have hdvd := orderOf_dvd_of_pow_eq_one (kleinFour_sq v)
        have hle2 := Nat.le_of_dvd (by decide) hdvd
        have hne1 : orderOf v ≠ 1 := fun h1 => hv1 (orderOf_eq_one_iff.mp h1)
        have hposv := orderOf_pos v
        omega
      exact (Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, hord, hmap_card])).symm
    rcases kleinFour_ne_one_cases v hv1 with rfl | rfl | rfl
    · exfalso
      have hQ_eq : Q = sd4C8 := by rw [hQ_eq_comap, hmap_eq]; rfl
      exact hQnc ((isCyclic_iff_of_mulEquiv (MulEquiv.subgroupCongr hQ_eq)).mpr sd4C8_isCyclic)
    · exfalso
      have hQ_eq : Q = sd4D8 := by rw [hQ_eq_comap, hmap_eq]; rfl
      obtain ⟨eD8⟩ := sd4D8_equiv_dihedral_four
      have hcard_aut : Nat.card (MulAut Q) = 2 ^ 3 := by
        rw [card_mulAut_congr ((MulEquiv.subgroupCongr hQ_eq).trans eD8),
          show (4 : ℕ) = 2 ^ (3 - 1) from rfl, card_mulAut_dihedral_two_pow (by decide)]
      exact hnot2 (IsPGroup.of_card hcard_aut)
    · have hQ_eq : Q = sd4Q8 := by rw [hQ_eq_comap, hmap_eq]; rfl
      obtain ⟨eQ8⟩ := sd4Q8_equiv_quaternion_eight
      exact ⟨hQ_eq, ⟨(MulEquiv.subgroupCongr hQ_eq).trans eQ8⟩, by rw [hQ_eq, sd4Q8_centralizer_card]⟩

private theorem exists_subgroup_sylow_normalizer_not_isPGroup {G : Type*} [Group G] [Fintype G]
    (P : Sylow 2 G)
    (hno : ¬ ∃ K : Subgroup G, K.Normal ∧ K.IsComplement' (P : Subgroup G) ∧ Odd (Nat.card K)) :
    ∃ Q' : Subgroup G, Q' ≤ (P : Subgroup G) ∧ Q' ≠ ⊥ ∧
      ¬ IsPGroup 2 Q'.normalizerMonoidHom.range := by
  by_contra hall
  push Not at hall
  have hFrob : ∀ Q : Subgroup G, IsPGroup 2 Q → Q ≠ ⊥ → IsPGroup 2 Q.normalizerMonoidHom.range := by
    intro Q hQp hQne
    obtain ⟨P', hQleP'⟩ := hQp.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P' P
    let Q' : Subgroup G := Q.map (MulAut.conj g).toMonoidHom
    have hQ'leP : Q' ≤ (P : Subgroup G) := by
      rintro _ ⟨q, hq, rfl⟩; rw [← hg]; exact ⟨q, hQleP' hq, rfl⟩
    have hQ'ne : Q' ≠ ⊥ := fun hbot => hQne (Subgroup.eq_bot_of_card_eq _ (by
      have hc : Nat.card Q' = Nat.card Q :=
        (Nat.card_congr (Subgroup.equivMapOfInjective Q (MulAut.conj g).toMonoidHom
          (MulAut.conj g).injective).toEquiv).symm
      rw [← hc, hbot, Subgroup.card_bot]))
    have h2' : IsPGroup 2 Q'.normalizerMonoidHom.range := hall Q' hQ'leP hQ'ne
    let eQQ' : Q ≃* Q' := Subgroup.equivMapOfInjective Q (MulAut.conj g).toMonoidHom
      (MulAut.conj g).injective
    have hle : Q.normalizerMonoidHom.range.map (MulAut.congr eQQ').toMonoidHom ≤
        Q'.normalizerMonoidHom.range := by
      rintro _ ⟨_, ⟨⟨n, hn⟩, rfl⟩, rfl⟩
      have hgn : g * n * g⁻¹ ∈ Subgroup.normalizer (Q' : Set G) := by
        rw [Subgroup.mem_normalizer_iff]
        intro z
        constructor
        · rintro ⟨q, hq, rfl⟩
          refine ⟨n * q * n⁻¹, (Subgroup.mem_normalizer_iff.mp hn q).mp hq, ?_⟩
          change g * (n * q * n⁻¹) * g⁻¹ = (g * n * g⁻¹) * (g * q * g⁻¹) * (g * n * g⁻¹)⁻¹
          group
        · rintro ⟨q, hq, hEq⟩
          have hEq' : g * q * g⁻¹ = (g * n * g⁻¹) * z * (g * n * g⁻¹)⁻¹ := hEq
          have h1 : g⁻¹ * z * g ∈ Q := by
            have h2 : n * (g⁻¹ * z * g) * n⁻¹ = q := by
              calc n * (g⁻¹ * z * g) * n⁻¹ = g⁻¹ * ((g * n * g⁻¹) * z * (g * n * g⁻¹)⁻¹) * g := by group
                _ = g⁻¹ * (g * q * g⁻¹) * g := by rw [← hEq']
                _ = q := by group
            exact (Subgroup.mem_normalizer_iff.mp hn (g⁻¹ * z * g)).mpr (h2.symm ▸ hq)
          exact ⟨g⁻¹ * z * g, h1, by change g * (g⁻¹ * z * g) * g⁻¹ = z; group⟩
      refine ⟨⟨g * n * g⁻¹, hgn⟩, ?_⟩
      apply MulEquiv.ext
      intro q'
      obtain ⟨q, rfl⟩ := eQQ'.surjective q'
      apply Subtype.ext
      simp only [MulEquiv.coe_toMonoidHom, MulAut.congr_apply, MulEquiv.trans_apply,
        MulEquiv.symm_apply_apply]
      change (g * n * g⁻¹) * (g * q.1 * g⁻¹) * (g * n * g⁻¹)⁻¹ = g * (n * q.1 * n⁻¹) * g⁻¹
      group
    let f : Q.normalizerMonoidHom.range →* Q'.normalizerMonoidHom.range :=
      { toFun := fun φ => ⟨MulAut.congr eQQ' φ.1, hle ⟨φ.1, φ.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one (MulAut.congr eQQ'))
        map_mul' := fun x y => Subtype.ext (map_mul (MulAut.congr eQQ') x.1 y.1) }
    exact IsPGroup.of_injective h2' f
      (fun _ _ h => Subtype.ext ((MulAut.congr eQQ').injective (congrArg Subtype.val h)))
  obtain ⟨K, hKnorm, hKQ_p, hKodd⟩ := exists_normal_complement_of_forall_normalizer_isPGroup hFrob
  exact hno ⟨K, hKnorm, isComplement'_of_normal_pComplement hKQ_p hKodd P, by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]; exact hKodd⟩

private theorem isPGroup_sup_of_le_centralizer {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} (hAp : IsPGroup 2 A) (hBp : IsPGroup 2 B)
    (hcent : B ≤ Subgroup.centralizer (A : Set G)) :
    IsPGroup 2 (A ⊔ B : Subgroup G) := by
  have hnorm : ∀ b ∈ B, ∀ a ∈ A, b * a * b⁻¹ ∈ A := fun b hb a ha => by
    have hcomm := Subgroup.mem_centralizer_iff.mp (hcent hb) a ha
    have : b * a * b⁻¹ = a := by rw [← hcomm]; group
    rwa [this]
  have hAnorm : (A.subgroupOf (A ⊔ B)).Normal := by
    constructor
    rintro ⟨a, haM⟩ haA ⟨m, hmM⟩
    obtain ⟨a₁, ha₁, b, hb, rfl⟩ := (mem_sup_iff_mul_of_norm hnorm).mp hmM
    change (a₁ * b) * a * (a₁ * b)⁻¹ ∈ A
    have hcomm := Subgroup.mem_centralizer_iff.mp (hcent hb) a haA
    have : (a₁ * b) * a * (a₁ * b)⁻¹ = a₁ * a * a₁⁻¹ := by
      calc (a₁ * b) * a * (a₁ * b)⁻¹ = a₁ * (b * a) * b⁻¹ * a₁⁻¹ := by group
        _ = a₁ * (a * b) * b⁻¹ * a₁⁻¹ := by rw [← hcomm]
        _ = a₁ * a * a₁⁻¹ := by group
    rw [this]
    exact A.mul_mem (A.mul_mem ha₁ haA) (A.inv_mem ha₁)
  let π : B →* (A ⊔ B : Subgroup G) ⧸ A.subgroupOf (A ⊔ B) :=
    (QuotientGroup.mk' (A.subgroupOf (A ⊔ B))).comp (Subgroup.inclusion le_sup_right)
  have hsurj : Function.Surjective π := by
    intro q
    obtain ⟨⟨m, hm⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
    obtain ⟨a, ha, b, hb, hEq⟩ := (mem_sup_iff_mul_of_norm hnorm).mp hm
    refine ⟨⟨b, hb⟩, ?_⟩
    change QuotientGroup.mk (⟨b, Subgroup.mem_sup_right hb⟩ : (A ⊔ B : Subgroup G)) =
      QuotientGroup.mk ⟨m, hm⟩
    rw [QuotientGroup.eq]
    change b⁻¹ * m ∈ A
    have hcomm := Subgroup.mem_centralizer_iff.mp (hcent hb) a ha
    have : b⁻¹ * m = a := by rw [hEq, hcomm]; group
    rwa [this]
  have hQp : IsPGroup 2 ((A ⊔ B : Subgroup G) ⧸ A.subgroupOf (A ⊔ B)) :=
    IsPGroup.of_surjective hBp π hsurj
  obtain ⟨r, hr⟩ := hAp.exists_card_eq
  obtain ⟨s, hs⟩ := hQp.exists_card_eq
  have hlag := Subgroup.card_mul_index (A.subgroupOf (A ⊔ B))
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv, hr,
    Subgroup.index_eq_card, hs, ← pow_add] at hlag
  exact IsPGroup.of_card hlag.symm

/-- No-normal-`2`-complement Gauss function lower bound for cyclic-maximal Sylow `2`-subgroups:
if `G` has no normal `2`-complement and its Sylow `2`-subgroup `P` is isomorphic to
`V₄`, `Z_{2^k} × Z_2` (`k ≥ 2`), `ModularPGroup 2 n` (`n ≥ 4`), `DihedralGroup (2^(n-1))` (`n ≥ 3`),
`QuaternionGroup (2^(n-2))` (`n ≥ 3`), or `SemidihedralGroup n` (`n ≥ 4`), then `3 ≤ gaussFun G`. -/
theorem no_normal_two_complement_cyclicMaximal_sylowTwo_gaussFun_ge_three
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
  classical
  rcases hP with hV4 | ⟨k, hk, ⟨eA⟩⟩ | ⟨n, hn, ⟨eM⟩⟩ | ⟨n, hn, ⟨eD⟩⟩ | ⟨n, hn, ⟨eQ⟩⟩ | ⟨n, hn, ⟨eSD⟩⟩
  · -- Klein four-group case: `P ≃* V₄`.
    obtain ⟨eV4⟩ := hV4
    have hPnc : ¬ IsCyclic (P : Subgroup G) := fun hc => by
      have hkf : IsCyclic KleinFour := (isCyclic_iff_of_mulEquiv eV4).mp hc
      obtain ⟨g, hg⟩ := hkf.exists_generator
      have hord : orderOf g = 4 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, card_kleinFour]
      have hdvd := orderOf_dvd_of_pow_eq_one (kleinFour_sq g)
      rw [hord] at hdvd; exact absurd hdvd (by decide)
    have hPcard : Nat.card (P : Subgroup G) = 4 := by
      rw [Nat.card_congr eV4.toEquiv, card_kleinFour]
    have hP_le_cent : (P : Subgroup G) ≤ Subgroup.centralizer ((P : Subgroup G) : Set G) :=
      fun x hx => Subgroup.mem_centralizer_iff.mpr fun y hy => by
        have hc : eV4 ⟨y, hy⟩ * eV4 ⟨x, hx⟩ = eV4 ⟨x, hx⟩ * eV4 ⟨y, hy⟩ := mul_comm _ _
        rw [← map_mul, ← map_mul] at hc
        exact congrArg Subtype.val (eV4.injective hc)
    have hcent_n8 : ¬ 8 ∣ Nat.card (Subgroup.centralizer ((P : Subgroup G) : Set G)) := by
      intro h8
      have hdvdG : 8 ∣ Nat.card G := h8.trans (Subgroup.card_subgroup_dvd_card _)
      have hlag := Subgroup.card_mul_index (P : Subgroup G)
      rw [hPcard] at hlag
      rw [← hlag] at hdvdG
      rcases hdvdG with ⟨t, ht⟩
      exact P.not_dvd_index ⟨t, by omega⟩
    have hn2_range : ¬ 2 ∣ Nat.card (P : Subgroup G).normalizerMonoidHom.range := by
      have hker_card : Nat.card (P : Subgroup G).normalizerMonoidHom.ker =
          Nat.card (Subgroup.centralizer ((P : Subgroup G) : Set G)) := by
        have hle : Subgroup.centralizer ((P : Subgroup G) : Set G) ≤
            Subgroup.normalizer ((P : Subgroup G) : Set G) := fun x hx => by
          rw [Subgroup.mem_normalizer_iff]
          intro q
          constructor
          · intro hq
            have h1 : x * q * x⁻¹ = q := by rw [← Subgroup.mem_centralizer_iff.mp hx q hq]; group
            rwa [h1]
          · intro hxq
            have h2 := Subgroup.mem_centralizer_iff.mp hx _ hxq
            have h3 : q = x * q * x⁻¹ := by
              calc q = x⁻¹ * ((x * q * x⁻¹) * x) := by group
                _ = x⁻¹ * (x * (x * q * x⁻¹)) := by rw [h2]
                _ = x * q * x⁻¹ := by group
            exact h3.symm ▸ hxq
        rw [Subgroup.normalizerMonoidHom_ker]
        exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
      intro h2
      have h8 : 8 ∣ Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) := by
        have hlag := Subgroup.card_mul_index (P : Subgroup G).normalizerMonoidHom.ker
        rw [hker_card, Subgroup.index_eq_card,
          Nat.card_congr (QuotientGroup.quotientKerEquivRange (P : Subgroup G).normalizerMonoidHom).toEquiv] at hlag
        have h4 : 4 ∣ Nat.card (Subgroup.centralizer ((P : Subgroup G) : Set G)) := by
          rw [← hPcard]; exact Subgroup.card_dvd_of_le hP_le_cent
        rcases h4 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
        exact ⟨a * b, by rw [← hlag, ha, hb]; ring⟩
      have hdvdG : 8 ∣ Nat.card G := h8.trans (Subgroup.card_subgroup_dvd_card _)
      have hlag := Subgroup.card_mul_index (P : Subgroup G)
      rw [hPcard] at hlag; rw [← hlag] at hdvdG
      rcases hdvdG with ⟨t, ht⟩
      exact P.not_dvd_index ⟨t, by omega⟩
    have hnot2_range : ¬ IsPGroup 2 (P : Subgroup G).normalizerMonoidHom.range := by
      intro h2p
      obtain ⟨r, hr⟩ := h2p.exists_card_eq
      have hr0 : r = 0 := by
        by_contra hne0
        exact hn2_range (by rw [hr]; exact dvd_pow_self 2 hne0)
      have hcard1 : Nat.card (P : Subgroup G).normalizerMonoidHom.range = 1 := by
        rw [hr, hr0, pow_zero]
      have hle_cent : Subgroup.normalizer ((P : Subgroup G) : Set G) ≤
          Subgroup.centralizer ((P : Subgroup G) : Set G) := by
        intro n hnN
        rw [Subgroup.mem_centralizer_iff]
        intro p hpP
        have hbot : (P : Subgroup G).normalizerMonoidHom.range = ⊥ :=
          Subgroup.eq_bot_of_card_eq _ hcard1
        have hact1 : (P : Subgroup G).normalizerMonoidHom ⟨n, hnN⟩ = 1 :=
          Subgroup.mem_bot.mp (hbot ▸ ⟨⟨n, hnN⟩, rfl⟩)
        have hcomm := congrArg (fun f : MulAut (P : Subgroup G) => (f ⟨p, hpP⟩ : G)) hact1
        change n * p * n⁻¹ = p at hcomm
        calc p * n = (n * p * n⁻¹) * n := by rw [hcomm]
          _ = n * p := by group
      obtain ⟨K, hKnorm, hKcomp, hKodd⟩ :=
        exists_normal_complement_of_sylow_le_center_normalizer P hle_cent
      exact hno ⟨K, hKnorm, hKcomp, by rw [← Nat.not_even_iff_odd, even_iff_two_dvd]; exact hKodd⟩
    have h52 := (localTower_sum_ge_of_vfour_odd_index_centralizer P.1 eV4 hnot2_range hcent_n8).2 hn2_range
    have hgf := gaussFun_ge_one_add_localTower P.1 P.2 hPnc
    have hNpos : (0 : ℚ) < (Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) : ℚ) :=
      Nat.cast_pos.mpr Nat.card_pos
    have h52q : (5 : ℚ) * (Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) : ℚ) ≤
        2 * ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
          Nat.card (MulAut M) : ℕ) : ℚ) := by exact_mod_cast h52
    have hdiv : (5 : ℚ) / 2 ≤
        ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
          Nat.card (MulAut M) : ℕ) : ℚ) /
        (Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) : ℚ) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hNpos]; linarith
    linarith
  · -- Abelian rank-two case: `P ≃* Z_{2^k} × Z_2` (`k ≥ 2`) always admits a normal `2`-complement.
    exact absurd (exists_normal_two_complement_of_sylowTwo_twoPowMulTwo_or_modular P
      (Or.inl ⟨k, hk, ⟨eA⟩⟩)) hno
  · -- Modular case: `P ≃* ModularPGroup 2 n` (`n ≥ 4`) always admits a normal `2`-complement.
    exact absurd (exists_normal_two_complement_of_sylowTwo_twoPowMulTwo_or_modular P
      (Or.inr ⟨n, hn, ⟨eM⟩⟩)) hno
  · -- Dihedral case: `P ≃* DihedralGroup (2^(n-1))` (`n ≥ 3`).
    have hPcard : Nat.card (P : Subgroup G) = 2 ^ n := by
      have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (by decide)⟩
      rw [Nat.card_congr eD.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card,
        ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hAutP_card : Nat.card (MulAut (P : Subgroup G)) = 2 ^ (2 * n - 3) := by
      rw [card_mulAut_congr eD, card_mulAut_dihedral_two_pow hn]
    have hAutP_p : IsPGroup 2 (MulAut (P : Subgroup G)) := IsPGroup.of_card hAutP_card
    have hPnc : ¬ IsCyclic (P : Subgroup G) := fun hc => by
      have h4 : 4 ≤ 2 ^ (n - 1) := le_trans (by norm_num : 4 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by decide) (by omega))
      exact DihedralGroup.not_isCyclic (by omega) ((isCyclic_iff_of_mulEquiv eD).mp hc)
    have hPhiP := localTower_sum_ge_of_sylow_mulAut_isPGroup P hAutP_p
    rw [hAutP_card, hPcard] at hPhiP
    by_cases hn4 : 4 ≤ n
    · -- `n ≥ 4`: `|Aut P| / |P| = 2^(n-3) ≥ 2`, so `gaussFun G ≥ 1 + 2 = 3`!
      have hge2 : 2 * 2 ^ n ≤ 2 ^ (2 * n - 3) := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have h2N : 2 * Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) ≤
          ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
            Nat.card (MulAut M) := by
        have h1 : 2 ^ n * (2 * Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G))) ≤
            2 ^ n * (∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
              Nat.card (MulAut M)) :=
          le_trans (by
            calc 2 ^ n * (2 * Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)))
                = (2 * 2 ^ n) * Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) := by ring
              _ ≤ 2 ^ (2 * n - 3) * Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) :=
                  Nat.mul_le_mul_right _ hge2) hPhiP
        exact Nat.le_of_mul_le_mul_left h1 (pow_pos (by decide) n)
      have hgf := gaussFun_ge_one_add_localTower P.1 P.2 hPnc
      have hNpos : (0 : ℚ) < (Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) : ℚ) :=
        Nat.cast_pos.mpr Nat.card_pos
      have h2Nq : (2 : ℚ) * (Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) : ℚ) ≤
          ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
            Nat.card (MulAut M) : ℕ) : ℚ) := by exact_mod_cast h2N
      have hdiv : (2 : ℚ) ≤
          ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
            Nat.card (MulAut M) : ℕ) : ℚ) /
          (Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) : ℚ) := by
        rw [le_div_iff₀ hNpos]; exact h2Nq
      linarith
    · -- `n = 3` (`P ≃* D₈`): `Φ₂(P) ≥ 1`, and Frobenius gives `Q' ≤ P` with `Q' ≃* V₄`, `Φ₂(Q') ≥ 5/4`!
      have hn3 : n = 3 := by omega
      subst hn3
      have h1N : Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) ≤
          ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
            Nat.card (MulAut M) :=
        Nat.le_of_mul_le_mul_left (by simpa using hPhiP) (by decide : 0 < 8)
      obtain ⟨Q', hQ'leP, _, hnot2'⟩ := exists_subgroup_sylow_normalizer_not_isPGroup P hno
      have hQ'p : IsPGroup 2 Q' := P.2.to_le hQ'leP
      have hnotAut : ¬ IsPGroup 2 (MulAut Q') := fun h =>
        hnot2' (IsPGroup.of_injective h Q'.normalizerMonoidHom.range.subtype
          Q'.normalizerMonoidHom.range.subtype_injective)
      have hQ'nc : ¬ IsCyclic Q' := fun hc => hnotAut (isPGroup_mulAut_of_isCyclic_isPGroup hQ'p hc)
      have hQ'card : Nat.card Q' = 4 := by
        have hdvd8 : Nat.card Q' ∣ 8 := by
          rw [show (8 : ℕ) = Nat.card (P : Subgroup G) from hPcard.symm]
          exact Subgroup.card_dvd_of_le hQ'leP
        have hle8 : Nat.card Q' ≤ 8 := Nat.le_of_dvd (by decide) hdvd8
        have hpos : 0 < Nat.card Q' := Nat.card_pos
        interval_cases h : Nat.card Q'
        · have : Subsingleton Q' := Finite.card_le_one_iff_subsingleton.mp (by omega)
          exact absurd isCyclic_of_subsingleton hQ'nc
        · exact absurd (isCyclic_of_prime_card (p := 2) (by simpa using h)) hQ'nc
        · exact absurd hdvd8 (by decide)
        · rfl
        · exact absurd hdvd8 (by decide)
        · exact absurd hdvd8 (by decide)
        · exact absurd hdvd8 (by decide)
        · exfalso
          have hEq : Q' = (P : Subgroup G) :=
            Subgroup.eq_of_le_of_card_ge hQ'leP (by rw [h, hPcard]; norm_num)
          have hcard_aut : Nat.card (MulAut Q') = 2 ^ 3 := by
            rw [card_mulAut_congr (MulEquiv.subgroupCongr hEq), hAutP_card]
          exact hnotAut (IsPGroup.of_card hcard_aut)
      obtain ⟨eV4⟩ := noncyclic_card_four_equiv_kleinFour hQ'card hQ'nc
      have hcent_n8 : ¬ 8 ∣ Nat.card (Subgroup.centralizer (Q' : Set G)) := by
        intro h8
        have hQ'_le_C : Q' ≤ Subgroup.centralizer (Q' : Set G) := fun q hq =>
          Subgroup.mem_centralizer_iff.mpr fun q' hq' => by
            have hc : eV4 ⟨q', hq'⟩ * eV4 ⟨q, hq⟩ = eV4 ⟨q, hq⟩ * eV4 ⟨q', hq'⟩ := mul_comm _ _
            rw [← map_mul, ← map_mul] at hc
            exact congrArg Subtype.val (eV4.injective hc)
        let C := Subgroup.centralizer (Q' : Set G)
        have hQC_p : IsPGroup 2 (Q'.subgroupOf C) :=
          IsPGroup.of_injective hQ'p (Subgroup.subgroupOfEquivOfLe hQ'_le_C).toMonoidHom
            (Subgroup.subgroupOfEquivOfLe hQ'_le_C).injective
        obtain ⟨S_C, hQ_le_SC⟩ := hQC_p.exists_le_sylow
        have hSC_card : 8 ≤ Nat.card (S_C : Subgroup C) := by
          have hlag := Subgroup.card_mul_index (S_C : Subgroup C)
          rw [← hlag] at h8
          have hcop : Nat.Coprime 8 (S_C : Subgroup C).index := by
            have : (8 : ℕ) = 2 ^ 3 := by norm_num
            rw [this]
            exact (Nat.prime_two.coprime_iff_not_dvd.mpr S_C.not_dvd_index).pow_left 3
          exact Nat.le_of_dvd Nat.card_pos (hcop.dvd_of_dvd_mul_right h8)
        let S_G : Subgroup G := S_C.1.map C.subtype
        have hSG_p : IsPGroup 2 S_G := S_C.2.map C.subtype
        obtain ⟨P', hSG_le_P'⟩ := hSG_p.exists_le_sylow
        obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G P' P
        have ha_sub : P'.1.map (MulAut.conj a).toMonoidHom = P.1 := by
          ext x; rw [← ha]; rfl
        have hP'_card : Nat.card (P' : Subgroup G) = 8 := by
          have e : (P' : Subgroup G) ≃* (P : Subgroup G) :=
            (Subgroup.equivMapOfInjective P'.1 (MulAut.conj a).toMonoidHom
              (MulAut.conj a).injective).trans (MulEquiv.subgroupCongr ha_sub)
          rw [Nat.card_congr e.toEquiv, hPcard]; norm_num
        have hSG_card : Nat.card S_G = Nat.card (S_C : Subgroup C) :=
          (Nat.card_congr (Subgroup.equivMapOfInjective S_C.1 C.subtype C.subtype_injective).toEquiv).symm
        have hSG_eq_P' : S_G = (P' : Subgroup G) :=
          Subgroup.eq_of_le_of_card_ge hSG_le_P' (by rw [hP'_card, hSG_card]; exact hSC_card)
        have hQ'_le_P' : Q' ≤ (P' : Subgroup G) := fun q hq =>
          hSG_eq_P' ▸ ⟨⟨q, hQ'_le_C hq⟩, hQ_le_SC hq, rfl⟩
        have hQ'_cent_P' : Q'.subgroupOf (P' : Subgroup G) ≤ Subgroup.center (P' : Subgroup G) := by
          rintro ⟨q, hqP'⟩ hqQ'
          rw [Subgroup.mem_center_iff]
          rintro ⟨x, hxP'⟩
          have hxSG : x ∈ S_G := hSG_eq_P'.symm ▸ hxP'
          rcases hxSG with ⟨⟨x', hx'C⟩, _, rfl⟩
          exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hx'C q hqQ').symm
        have h4_le_Z : 4 ≤ Nat.card (Subgroup.center (P' : Subgroup G)) := by
          have hc : Nat.card (Q'.subgroupOf (P' : Subgroup G)) = 4 := by
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ'_le_P').toEquiv, hQ'card]
          rw [← hc]
          exact Subgroup.card_le_of_le hQ'_cent_P'
        have eP'D : (P' : Subgroup G) ≃* DihedralGroup 4 :=
          ((Subgroup.equivMapOfInjective P'.1 (MulAut.conj a).toMonoidHom
            (MulAut.conj a).injective).trans (MulEquiv.subgroupCongr ha_sub)).trans eD
        have hZ_eq : Nat.card (Subgroup.center (P' : Subgroup G)) =
            Nat.card (Subgroup.center (DihedralGroup 4)) := by
          let eZ : Subgroup.center (P' : Subgroup G) ≃ Subgroup.center (DihedralGroup 4) :=
            { toFun := fun z => ⟨eP'D z.1, Subgroup.mem_center_iff.mpr fun y => by
                obtain ⟨x, rfl⟩ := eP'D.surjective y
                rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.2 x]⟩
              invFun := fun z => ⟨eP'D.symm z.1, Subgroup.mem_center_iff.mpr fun x => by
                apply eP'D.injective
                rw [map_mul, map_mul, eP'D.apply_symm_apply, Subgroup.mem_center_iff.mp z.2]⟩
              left_inv := fun z => Subtype.ext (eP'D.symm_apply_apply z.1)
              right_inv := fun z => Subtype.ext (eP'D.apply_symm_apply z.1) }
          exact Nat.card_congr eZ
        rw [hZ_eq, dihedral_four_center_card] at h4_le_Z
        omega
      have h54 := (localTower_sum_ge_of_vfour_odd_index_centralizer Q' eV4 hnot2' hcent_n8).1
      have hgf := gaussFun_ge_one_add_two_localTowers P.1 Q' P.2 hPnc hQ'p hQ'nc
        (by rw [hPcard, hQ'card]; decide)
      have hNP_pos : (0 : ℚ) < (Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) : ℚ) :=
        Nat.cast_pos.mpr Nat.card_pos
      have hNQ_pos : (0 : ℚ) < (Nat.card (Subgroup.normalizer (Q' : Set G)) : ℚ) :=
        Nat.cast_pos.mpr Nat.card_pos
      have h1Nq : (Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) : ℚ) ≤
          ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
            Nat.card (MulAut M) : ℕ) : ℚ) := by exact_mod_cast h1N
      have h54q : (5 : ℚ) * (Nat.card (Subgroup.normalizer (Q' : Set G)) : ℚ) ≤
          4 * ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q'),
            Nat.card (MulAut M) : ℕ) : ℚ) := by exact_mod_cast h54
      have hdivP : (1 : ℚ) ≤
          ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
            Nat.card (MulAut M) : ℕ) : ℚ) /
          (Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) : ℚ) := by
        rw [le_div_iff₀ hNP_pos]; linarith
      have hdivQ : (5 : ℚ) / 4 ≤
          ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q'),
            Nat.card (MulAut M) : ℕ) : ℚ) /
          (Nat.card (Subgroup.normalizer (Q' : Set G)) : ℚ) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 4) hNQ_pos]; linarith
      linarith
  · -- Generalized quaternion case: `P ≃* QuaternionGroup (2^(n-2))` (`n ≥ 3`).
    have hPcard : Nat.card (P : Subgroup G) = 2 ^ n := by
      have : NeZero (2 ^ (n - 2)) := ⟨pow_ne_zero (n - 2) (by decide)⟩
      rw [Nat.card_congr eQ.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
      calc 4 * 2 ^ (n - 2) = 2 ^ 2 * 2 ^ (n - 2) := by ring
        _ = 2 ^ (2 + (n - 2)) := (pow_add 2 2 (n - 2)).symm
        _ = 2 ^ n := by congr 1; omega
    have hPnc : ¬ IsCyclic (P : Subgroup G) := fun hc => by
      have hcomm : IsMulCommutative (QuaternionGroup (2 ^ (n - 2))) := by
        have := (isCyclic_iff_of_mulEquiv eQ).mp hc
        infer_instance
      have h1 : (QuaternionGroup.a (1 : ZMod (2 * 2 ^ (n - 2)))) * QuaternionGroup.xa 0 =
          QuaternionGroup.xa 0 * QuaternionGroup.a 1 := hcomm.is_comm.comm _ _
      simp only [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a, sub_eq_add_neg, zero_add] at h1
      have hneg : (-1 : ZMod (2 * 2 ^ (n - 2))) = 1 := by simpa using QuaternionGroup.xa.inj h1
      have h20 : ((2 : ℕ) : ZMod (2 * 2 ^ (n - 2))) = 0 := by
        rw [Nat.cast_ofNat, ← one_add_one_eq_two]
        linear_combination -hneg
      have hdvd : 2 * 2 ^ (n - 2) ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp h20
      have h4 : 4 ≤ 2 * 2 ^ (n - 2) := by
        have : 2 ≤ 2 ^ (n - 2) := le_trans (by decide : 2 ≤ 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    by_cases hn4 : 4 ≤ n
    · -- `n ≥ 4`: `|Aut P| = 2^(2n-3) ≥ 2 |P|`, so `gaussFun G ≥ 1 + 2 = 3`!
      have hAutP_card : Nat.card (MulAut (P : Subgroup G)) = 2 ^ (2 * n - 3) := by
        rw [card_mulAut_congr eQ, card_mulAut_quaternion_two_pow_ge_four hn4]
      have hPhiP := localTower_sum_ge_of_sylow_mulAut_isPGroup P (IsPGroup.of_card hAutP_card)
      rw [hAutP_card, hPcard] at hPhiP
      have hge2 : 2 * 2 ^ n ≤ 2 ^ (2 * n - 3) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
      have h2N : 2 * Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) ≤
          ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
            Nat.card (MulAut M) :=
        Nat.le_of_mul_le_mul_left (le_trans (by
          calc 2 ^ n * (2 * Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)))
              = (2 * 2 ^ n) * Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) := by ring
            _ ≤ 2 ^ (2 * n - 3) * Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) :=
                Nat.mul_le_mul_right _ hge2) hPhiP) (pow_pos (by decide) n)
      have hgf := gaussFun_ge_one_add_localTower P.1 P.2 hPnc
      have hNpos : (0 : ℚ) < (Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) : ℚ) :=
        Nat.cast_pos.mpr Nat.card_pos
      have h2Nq : (2 : ℚ) * (Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) : ℚ) ≤
          ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
            Nat.card (MulAut M) : ℕ) : ℚ) := by exact_mod_cast h2N
      have hdiv : (2 : ℚ) ≤
          ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
            Nat.card (MulAut M) : ℕ) : ℚ) /
          (Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) : ℚ) := by
        rw [le_div_iff₀ hNpos]; exact h2Nq
      linarith
    · -- `n = 3` (`P ≃* Q₈`): `N_G(P) = P ⋊ H`, giving `Φ₂(P) ≥ 3` (trivial) or `≥ 2` (nontrivial)!
      have hn3 : n = 3 := by omega
      subst hn3
      let N : Subgroup G := Subgroup.normalizer ((P : Subgroup G) : Set G)
      let P_N : Subgroup N := (P : Subgroup G).subgroupOf N
      have hPN_norm : P_N.Normal :=
        ⟨fun ⟨q, _⟩ hq ⟨m, hm⟩ => (Subgroup.mem_normalizer_iff.mp hm q).mp hq⟩
      have hcard_PN : Nat.card P_N = 8 := by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv, hPcard]
        norm_num
      have hPN_idx_odd : ¬ 2 ∣ P_N.index := by
        have hdvd : P_N.index ∣ (P : Subgroup G).index := by
          have h1 := Subgroup.card_mul_index P_N
          have h2 := Subgroup.card_mul_index (P : Subgroup G)
          rw [hcard_PN] at h1; rw [hPcard] at h2
          have hN_dvd : Nat.card N ∣ Nat.card G := Subgroup.card_subgroup_dvd_card N
          rw [← h1, ← h2] at hN_dvd
          exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 8)).mp hN_dvd
        intro h2; exact P.not_dvd_index (h2.trans hdvd)
      have hcop : Nat.Coprime (Nat.card P_N) P_N.index := by
        rw [hcard_PN, show (8 : ℕ) = 2 ^ 3 from rfl]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr hPN_idx_odd).pow_left 3
      obtain ⟨H_N, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop
      let H : Subgroup G := H_N.map N.subtype
      have hH_le_N : H ≤ N := by rintro _ ⟨x, _, rfl⟩; exact x.2
      have hH_card : Nat.card H = P_N.index := by
        have hc : Nat.card H = Nat.card H_N :=
          (Nat.card_congr (Subgroup.equivMapOfInjective H_N N.subtype N.subtype_injective).toEquiv).symm
        rw [hc]; exact hcomp.card_right
      have hH_odd : Odd (Nat.card H) := by
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd, hH_card]; exact hPN_idx_odd
      have hinf : (P : Subgroup G) ⊓ H = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨hxP, ⟨hN, hhN, rfl⟩⟩
        have hmem : hN ∈ P_N ⊓ H_N := ⟨hxP, hhN⟩
        rw [disjoint_iff.mp hcomp.disjoint, Subgroup.mem_bot] at hmem
        exact Subgroup.mem_bot.mpr (congrArg Subtype.val hmem)
      have h8H : 8 * Nat.card H = Nat.card N := by
        have hlag := Subgroup.card_mul_index P_N
        rwa [hcard_PN, ← hH_card] at hlag
      have h2N : 2 * Nat.card N ≤
          ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
            Nat.card (MulAut M) := by
        by_cases hcent : H ≤ Subgroup.centralizer ((P : Subgroup G) : Set G)
        · have hle := localTower_sum_ge_of_central_complement P.1 H P.2 hH_le_N hinf hH_odd hcent
          rw [card_mulAut_congr eQ] at hle
          change Nat.card (MulAut (QuaternionGroup 2)) * Nat.card H ≤ _ at hle
          rw [card_mulAut_quaternion_eight] at hle
          omega
        · let instFP : Fintype (P : Subgroup G) := Fintype.ofFinite _
          let instFH : Fintype H := Fintype.ofFinite _
          have h16 := @local_tower_sum_ge_qeight G _ _ P.1 H instFP instFH eQ
            (fun h hh q hq => (Subgroup.mem_normalizer_iff.mp (hH_le_N hh) q).mp hq)
            hinf (by rwa [← @Nat.card_eq_fintype_card _ instFH]) hcent
          rw [← @Nat.card_eq_fintype_card _ instFH] at h16
          have hsub : Finset.univ.filter (fun K : Subgroup G =>
                ∃ L : Subgroup H, IsCyclic L ∧ K = P.1 ⊔ L.map H.subtype) ⊆
              Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)) := by
            intro K hK
            rw [Finset.mem_filter] at hK ⊢
            rcases hK.2 with ⟨L, _, rfl⟩
            exact ⟨Finset.mem_univ _, sup_map_mem_localTower P.1 H hH_le_N hinf hH_odd L⟩
          have hsum_ge := h16.trans (Finset.sum_le_sum_of_subset hsub)
          omega
      have hgf := gaussFun_ge_one_add_localTower P.1 P.2 hPnc
      have hNpos : (0 : ℚ) < (Nat.card N : ℚ) := Nat.cast_pos.mpr Nat.card_pos
      have h2Nq : (2 : ℚ) * (Nat.card N : ℚ) ≤
          ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
            Nat.card (MulAut M) : ℕ) : ℚ) := by exact_mod_cast h2N
      have hdiv : (2 : ℚ) ≤
          ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
            Nat.card (MulAut M) : ℕ) : ℚ) / (Nat.card N : ℚ) := by
        rw [le_div_iff₀ hNpos]; exact h2Nq
      linarith
  · -- Semidihedral case: `P ≃* SemidihedralGroup n` (`n ≥ 4`).
    have hPcard : Nat.card (P : Subgroup G) = 2 ^ n := by
      rw [Nat.card_congr eSD.toEquiv, Nat.card_eq_fintype_card, card_semidihedral (by omega)]
    have hAutP_card : Nat.card (MulAut (P : Subgroup G)) = 2 ^ (2 * n - 4) := by
      rw [card_mulAut_congr eSD, card_mulAut_semidihedral hn]
    have hAutP_p : IsPGroup 2 (MulAut (P : Subgroup G)) := IsPGroup.of_card hAutP_card
    have hPnc : ¬ IsCyclic (P : Subgroup G) := fun hc => by
      have : IsCyclic (SemidihedralGroup n) := (isCyclic_iff_of_mulEquiv eSD).mp hc
      exact not_commutative_semidihedral hn inferInstance
    have hPhiP := localTower_sum_ge_of_sylow_mulAut_isPGroup P hAutP_p
    rw [hAutP_card, hPcard] at hPhiP
    by_cases hn5 : 5 ≤ n
    · -- `n ≥ 5`: `|Aut P| / |P| = 2^(n-4) ≥ 2`, so `gaussFun G ≥ 1 + 2 = 3`!
      have hge2 : 2 * 2 ^ n ≤ 2 ^ (2 * n - 4) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
      have h2N : 2 * Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) ≤
          ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
            Nat.card (MulAut M) :=
        Nat.le_of_mul_le_mul_left (le_trans (by
          calc 2 ^ n * (2 * Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)))
              = (2 * 2 ^ n) * Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) := by ring
            _ ≤ 2 ^ (2 * n - 4) * Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) :=
                Nat.mul_le_mul_right _ hge2) hPhiP) (pow_pos (by decide) n)
      have hgf := gaussFun_ge_one_add_localTower P.1 P.2 hPnc
      have hNpos : (0 : ℚ) < (Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) : ℚ) :=
        Nat.cast_pos.mpr Nat.card_pos
      have h2Nq : (2 : ℚ) * (Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) : ℚ) ≤
          ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
            Nat.card (MulAut M) : ℕ) : ℚ) := by exact_mod_cast h2N
      have hdiv : (2 : ℚ) ≤
          ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
            Nat.card (MulAut M) : ℕ) : ℚ) /
          (Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) : ℚ) := by
        rw [le_div_iff₀ hNpos]; exact h2Nq
      linarith
    · -- `n = 4` (`P ≃* SD₁₆`): `Φ₂(P) ≥ 1`, and Frobenius gives `Q' ≤ P` with `Q' ≃* Q₈` (`Φ₂ ≥ 1`) or `V₄` (`Φ₂ ≥ 5/4`)!
      have hn4 : n = 4 := by omega
      subst hn4
      have h1N : Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) ≤
          ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
            Nat.card (MulAut M) :=
        Nat.le_of_mul_le_mul_left (by simpa using hPhiP) (by decide : 0 < 16)
      obtain ⟨Q', hQ'leP, _, hnot2'⟩ := exists_subgroup_sylow_normalizer_not_isPGroup P hno
      have hQ'p : IsPGroup 2 Q' := P.2.to_le hQ'leP
      have hnotAut : ¬ IsPGroup 2 (MulAut Q') := fun h =>
        hnot2' (IsPGroup.of_injective h Q'.normalizerMonoidHom.range.subtype
          Q'.normalizerMonoidHom.range.subtype_injective)
      let Q_SD : Subgroup (SemidihedralGroup 4) := (Q'.subgroupOf P.1).map eSD.toMonoidHom
      have eQ'SD : Q' ≃* Q_SD :=
        (Subgroup.subgroupOfEquivOfLe hQ'leP).symm.trans
          (Subgroup.equivMapOfInjective _ eSD.toMonoidHom eSD.injective)
      have hnotAut_SD : ¬ IsPGroup 2 (MulAut Q_SD) := fun h => by
        obtain ⟨r, hr⟩ := h.exists_card_eq
        exact hnotAut (IsPGroup.of_card ((card_mulAut_congr eQ'SD).trans hr))
      have hNP_pos : (0 : ℚ) < (Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) : ℚ) :=
        Nat.cast_pos.mpr Nat.card_pos
      have hNQ_pos : (0 : ℚ) < (Nat.card (Subgroup.normalizer (Q' : Set G)) : ℚ) :=
        Nat.cast_pos.mpr Nat.card_pos
      have h1Nq : (Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) : ℚ) ≤
          ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
            Nat.card (MulAut M) : ℕ) : ℚ) := by exact_mod_cast h1N
      have hdivP : (1 : ℚ) ≤
          ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower (P : Subgroup G)),
            Nat.card (MulAut M) : ℕ) : ℚ) /
          (Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) : ℚ) := by
        rw [le_div_iff₀ hNP_pos]; linarith
      -- Helper: any `2`-subgroup `S ≤ C_G(Q')` embeds (after conjugation into `SD₁₆`) into `C_{SD₁₆}(Q'')`!
      have hcent_bound : ∀ (k e : ℕ), k < 2 ^ e → (∀ R : Subgroup (SemidihedralGroup 4),
            Nonempty (R ≃* Q') → Nat.card (Subgroup.centralizer (R : Set (SemidihedralGroup 4))) ≤ k) →
          ¬ (2 ^ e) ∣ Nat.card (Subgroup.centralizer (Q' : Set G)) := by
        intro k e hlt hk hpow
        let C := Subgroup.centralizer (Q' : Set G)
        obtain ⟨S_C, _⟩ := (IsPGroup.of_bot (p := 2) (G := C)).exists_le_sylow
        have hSC_ge : 2 ^ e ≤ Nat.card (S_C : Subgroup C) := by
          have hlag := Subgroup.card_mul_index (S_C : Subgroup C)
          rw [← hlag] at hpow
          have hcop : Nat.Coprime (2 ^ e) (S_C : Subgroup C).index :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr S_C.not_dvd_index).pow_left e
          exact Nat.le_of_dvd Nat.card_pos (hcop.dvd_of_dvd_mul_right hpow)
        let S_G : Subgroup G := S_C.1.map C.subtype
        have hSG_le_C : S_G ≤ C := by rintro _ ⟨x, _, rfl⟩; exact x.2
        have hQS_p : IsPGroup 2 (Q' ⊔ S_G : Subgroup G) :=
          isPGroup_sup_of_le_centralizer hQ'p (S_C.2.map C.subtype) hSG_le_C
        obtain ⟨P', hQS_le_P'⟩ := hQS_p.exists_le_sylow
        obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G P' P
        have ha_sub : P'.1.map (MulAut.conj a).toMonoidHom = P.1 := by
          ext x; rw [← ha]; rfl
        let eP'SD : (P' : Subgroup G) ≃* SemidihedralGroup 4 :=
          ((Subgroup.equivMapOfInjective P'.1 (MulAut.conj a).toMonoidHom
            (MulAut.conj a).injective).trans (MulEquiv.subgroupCongr ha_sub)).trans eSD
        let R : Subgroup (SemidihedralGroup 4) :=
          (Q'.subgroupOf P'.1).map eP'SD.toMonoidHom
        have eRQ' : R ≃* Q' :=
          ((Subgroup.subgroupOfEquivOfLe ((le_sup_left : Q' ≤ Q' ⊔ S_G).trans hQS_le_P')).symm.trans
            (Subgroup.equivMapOfInjective _ eP'SD.toMonoidHom eP'SD.injective)).symm
        let S_SD : Subgroup (SemidihedralGroup 4) :=
          (S_G.subgroupOf P'.1).map eP'SD.toMonoidHom
        have hS_le_cent : S_SD ≤ Subgroup.centralizer (R : Set (SemidihedralGroup 4)) := by
          rintro _ ⟨⟨s, hsP'⟩, hsSG, rfl⟩
          rw [Subgroup.mem_centralizer_iff]
          rintro _ ⟨⟨q, hqP'⟩, hqQ', rfl⟩
          change eP'SD ⟨q, hqP'⟩ * eP'SD ⟨s, hsP'⟩ = eP'SD ⟨s, hsP'⟩ * eP'SD ⟨q, hqP'⟩
          rw [← map_mul, ← map_mul]
          exact congrArg eP'SD (Subtype.ext (Subgroup.mem_centralizer_iff.mp (hSG_le_C hsSG) q hqQ'))
        have hS_card : Nat.card S_SD = Nat.card (S_C : Subgroup C) := by
          have hc1 : Nat.card S_SD = Nat.card (S_G.subgroupOf P'.1) :=
            (Nat.card_congr (Subgroup.equivMapOfInjective _ eP'SD.toMonoidHom eP'SD.injective).toEquiv).symm
          have hc2 : Nat.card (S_G.subgroupOf P'.1) = Nat.card S_G :=
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe ((le_sup_right : S_G ≤ Q' ⊔ S_G).trans hQS_le_P')).toEquiv
          have hc3 : Nat.card S_G = Nat.card (S_C : Subgroup C) :=
            (Nat.card_congr (Subgroup.equivMapOfInjective S_C.1 C.subtype C.subtype_injective).toEquiv).symm
          rw [hc1, hc2, hc3]
        have hle_k : 2 ^ e ≤ k :=
          le_trans hSC_ge (hS_card ▸ (Subgroup.card_le_of_le hS_le_cent).trans (hk R ⟨eRQ'⟩))
        omega
      rcases semidihedral_four_subgroup_classification Q_SD hnotAut_SD with
        ⟨_, ⟨eQ_SD⟩, _⟩ | ⟨h4_SD, ⟨eV4_SD⟩, _⟩
      · -- Quaternion subgroup case: `Q' ≃* Q₈` (order 8), `Φ₂(Q') ≥ 1` gives `gaussFun G ≥ 3`.
        let eQ8 : Q' ≃* QuaternionGroup 2 := eQ'SD.trans eQ_SD
        have hQ'card : Nat.card Q' = 8 := by
          rw [Nat.card_congr eQ8.toEquiv, card_quaternion_eight]
        have hQ'nc : ¬ IsCyclic Q' := fun hc => hnotAut (isPGroup_mulAut_of_isCyclic_isPGroup hQ'p hc)
        have hcent_n4 : ¬ 4 ∣ Nat.card (Subgroup.centralizer (Q' : Set G)) := by
          have h := hcent_bound 2 2 (by decide) fun R ⟨eRQ'⟩ => by
            have hR_not2 : ¬ IsPGroup 2 (MulAut R) := fun hp => by
              obtain ⟨r, hr⟩ := hp.exists_card_eq
              exact hnotAut (IsPGroup.of_card ((card_mulAut_congr eRQ'.symm).trans hr))
            rcases semidihedral_four_subgroup_classification R hR_not2 with
              ⟨_, _, hC2⟩ | ⟨hR4, _, _⟩
            · omega
            · exfalso
              have := Nat.card_congr eRQ'.toEquiv
              omega
          simpa using h
        have h1Q := localTower_sum_ge_of_qeight_index_two Q' eQ8 hnot2' hcent_n4
        have hgf := gaussFun_ge_one_add_two_localTowers P.1 Q' P.2 hPnc hQ'p hQ'nc
          (by rw [hPcard, hQ'card]; decide)
        have h1Qq : (Nat.card (Subgroup.normalizer (Q' : Set G)) : ℚ) ≤
            ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q'),
              Nat.card (MulAut M) : ℕ) : ℚ) := by exact_mod_cast h1Q
        have hdivQ : (1 : ℚ) ≤
            ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q'),
              Nat.card (MulAut M) : ℕ) : ℚ) /
            (Nat.card (Subgroup.normalizer (Q' : Set G)) : ℚ) := by
          rw [le_div_iff₀ hNQ_pos]; linarith
        linarith
      · -- Klein four-group subgroup case: `Q' ≃* V₄` (order 4), `Φ₂(Q') ≥ 5/4` gives `gaussFun G ≥ 13/4`.
        let eV4 : Q' ≃* KleinFour := eQ'SD.trans eV4_SD
        have hQ'card : Nat.card Q' = 4 := by
          rw [Nat.card_congr eQ'SD.toEquiv, h4_SD]
        have hQ'nc : ¬ IsCyclic Q' := fun hc => hnotAut (isPGroup_mulAut_of_isCyclic_isPGroup hQ'p hc)
        have hcent_n8 : ¬ 8 ∣ Nat.card (Subgroup.centralizer (Q' : Set G)) := by
          have h := hcent_bound 4 3 (by decide) fun R ⟨eRQ'⟩ => by
            have hR_not2 : ¬ IsPGroup 2 (MulAut R) := fun hp => by
              obtain ⟨r, hr⟩ := hp.exists_card_eq
              exact hnotAut (IsPGroup.of_card ((card_mulAut_congr eRQ'.symm).trans hr))
            rcases semidihedral_four_subgroup_classification R hR_not2 with
              ⟨_, ⟨eRQ8⟩, _⟩ | ⟨_, _, hC4⟩
            · exfalso
              have h8 : Nat.card R = 8 := by
                rw [Nat.card_congr eRQ8.toEquiv, card_quaternion_eight]
              have := Nat.card_congr eRQ'.toEquiv
              omega
            · omega
          simpa using h
        have h54 := (localTower_sum_ge_of_vfour_odd_index_centralizer Q' eV4 hnot2' hcent_n8).1
        have hgf := gaussFun_ge_one_add_two_localTowers P.1 Q' P.2 hPnc hQ'p hQ'nc
          (by rw [hPcard, hQ'card]; decide)
        have h54q : (5 : ℚ) * (Nat.card (Subgroup.normalizer (Q' : Set G)) : ℚ) ≤
            4 * ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q'),
              Nat.card (MulAut M) : ℕ) : ℚ) := by exact_mod_cast h54
        have hdivQ : (5 : ℚ) / 4 ≤
            ((∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ localTower Q'),
              Nat.card (MulAut M) : ℕ) : ℚ) /
            (Nat.card (Subgroup.normalizer (Q' : Set G)) : ℚ) := by
          rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 4) hNQ_pos]; linarith
        linarith

/-- Unconditional Gauss function lower bound for dihedral, quaternion, and semidihedral Sylow
`2`-subgroups: every finite group `G` whose Sylow `2`-subgroup `P` is isomorphic to
`DihedralGroup (2^(n-1))` (`n ≥ 3`), `QuaternionGroup (2^(n-2))` (`n ≥ 3`), or
`SemidihedralGroup n` (`n ≥ 4`) satisfies `3 ≤ gaussFun G`, whether or not `G` has a normal
`2`-complement. -/
theorem dihedral_quaternion_semidihedral_sylowTwo_gaussFun_ge_three
    {G : Type*} [Group G] [Fintype G] (P : Sylow 2 G)
    (hP : (∃ n : ℕ, 3 ≤ n ∧ Nonempty (P ≃* DihedralGroup (2 ^ (n - 1)))) ∨
          (∃ n : ℕ, 3 ≤ n ∧ Nonempty (P ≃* QuaternionGroup (2 ^ (n - 2)))) ∨
          (∃ n : ℕ, 4 ≤ n ∧ Nonempty (P ≃* SemidihedralGroup n))) :
    (3 : ℚ) ≤ gaussFun G := by
  by_cases hcomp : ∃ K : Subgroup G, K.Normal ∧ K.IsComplement' (P : Subgroup G) ∧ Odd (Nat.card K)
  · obtain ⟨K, hKnorm, hKP, hKodd⟩ := hcomp
    let instFK : Fintype K := Fintype.ofFinite K
    let instFP : Fintype (P : Subgroup G) := Fintype.ofFinite _
    have hinf : K ⊓ (P : Subgroup G) = ⊥ := disjoint_iff.mp hKP.disjoint
    have hsup : K ⊔ (P : Subgroup G) = ⊤ := hKP.sup_eq_top
    have hcop : Nat.Coprime (Fintype.card K) (Fintype.card (P : Subgroup G)) := by
      obtain ⟨a, ha⟩ := P.2.exists_card_eq
      rw [← @Nat.card_eq_fintype_card _ instFK, ← @Nat.card_eq_fintype_card _ instFP, ha]
      exact ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
        Nat.not_even_iff_odd.mpr hKodd (even_iff_two_dvd.mpr h2)).symm).pow_right a
    have hle : gaussFun (P : Subgroup G) ≤ gaussFun G :=
      @gaussFun_le_of_coprime_complement G _ _ K (P : Subgroup G) hKnorm instFK instFP hinf hsup hcop
    have hP3 : (3 : ℚ) ≤ gaussFun (P : Subgroup G) := by
      rcases hP with ⟨n, hn, ⟨eD⟩⟩ | ⟨n, hn, ⟨eQ⟩⟩ | ⟨n, hn, ⟨eSD⟩⟩
      · rw [@gaussFun_congr _ _ _ instFP _ _ eD]
        linarith [gaussFun_dihedral_two_pow_ge hn]
      · rw [@gaussFun_congr _ _ _ instFP _ _ eQ]
        linarith [gaussFun_quaternion_two_pow_ge hn]
      · rw [@gaussFun_congr _ _ _ instFP _ _ eSD]
        linarith [gaussFun_semidihedral_ge hn]
    exact hP3.trans hle
  · refine no_normal_two_complement_cyclicMaximal_sylowTwo_gaussFun_ge_three P hcomp ?_
    rcases hP with hD | hQ | hSD
    · exact Or.inr (Or.inr (Or.inr (Or.inl hD)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hQ))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hSD))))

end GaussGroupFunction
