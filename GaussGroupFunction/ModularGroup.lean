module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import GaussGroupFunction.Embedding

/-!
# Modular `p`-Groups, Semidihedral Groups, and Cyclic-Index-2 `2`-Group Bounds

Defines the nonabelian modular `p`-groups `ModularPGroup p n` (`M_{p^n}`) and the
semidihedral `2`-groups `SemidihedralGroup n` (`SD_{2^n}`), computes `|Aut(M_{p^n})|`
and the exact Gauss function value `f(M_{p^n}) = 2p - 1 - (p - 1) / p^{n-1}`, and
establishes automorphism orders and lower bounds on `f` for the three nonabelian
cyclic-index-2 families `DihedralGroup (2^(n-1))`, `QuaternionGroup (2^(n-2))`, and
`SemidihedralGroup n`.
-/

set_option autoImplicit false

@[expose] public section

namespace GaussGroupFunction

open scoped BigOperators

/-! ### Small arithmetic and group helpers -/

private theorem pow_pred_pred_mul {p n : ℕ} (hn : 2 ≤ n) : p ^ (n - 2) * p = p ^ (n - 1) := by
  rw [mul_comm]
  exact pow_mul_pred_pred hn

private theorem mulEquiv_orderOf {G H : Type*} [Group G] [Group H] (e : G ≃* H) (g : G) :
    orderOf (e g) = orderOf g :=
  orderOf_injective e.toMonoidHom e.injective g

private theorem inv_eq_of_mul_eq_one_right' {G : Type*} [Group G] {a b : G} (h : b * a = 1) :
    a⁻¹ = b :=
  (eq_inv_of_mul_eq_one_left h).symm

private theorem dvd_of_eq_mul_dvd' {a b c d : ℕ} (h : a = b * c) (hd : a ∣ b * d) (hb : 0 < b) :
    c ∣ d :=
  (Nat.mul_dvd_mul_iff_left hb).mp (h ▸ hd)

private theorem dvd_of_eq_mul_dvd_right' {a b c d : ℕ} (h : a = b * c) (hd : c ∣ d) :
    a ∣ b * d :=
  h ▸ Nat.mul_dvd_mul_left b hd

/-! ### Reusable `V₄` and `Q₈` embedding constructors -/

private theorem not_isCyclic_kleinFour :
    ¬ IsCyclic (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  intro hcyc
  have hle : Fintype.card {x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) // x ^ 2 = 1} ≤ 2 := by
    have := IsCyclic.card_pow_eq_one_le
      (α := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) (by decide : 0 < 2)
    simpa [Fintype.card_subtype] using this
  have h4 : Fintype.card {x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) // x ^ 2 = 1} = 4 := by
    decide
  omega

private theorem not_isCyclic_q8 : ¬ IsCyclic (QuaternionGroup 2) := by
  intro hcyc
  have hcomm : IsMulCommutative (QuaternionGroup 2) := inferInstance
  have h := hcomm.is_comm.comm (QuaternionGroup.a 1 : QuaternionGroup 2) (QuaternionGroup.xa 0)
  exact absurd h (by decide)

private def mkKleinFourHom {G : Type*} [Group G] (x y : G)
    (hx2 : x ^ 2 = 1) (hy2 : y ^ 2 = 1) (hcomm : x * y = y * x)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : x ≠ y) :
    {f : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →* G // Function.Injective f} := by
  let f : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →* G :=
    { toFun := fun g =>
        (if Multiplicative.toAdd g.1 = 0 then 1 else x) *
          (if Multiplicative.toAdd g.2 = 0 then 1 else y)
      map_one' := by simp
      map_mul' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
        have hxmul : x * x = 1 := by simpa [sq] using hx2
        have hymul : y * y = 1 := by simpa [sq] using hy2
        change (if Multiplicative.toAdd a₁ + Multiplicative.toAdd a₂ = 0 then 1 else x) *
            (if Multiplicative.toAdd b₁ + Multiplicative.toAdd b₂ = 0 then 1 else y) =
          ((if Multiplicative.toAdd a₁ = 0 then 1 else x) *
            (if Multiplicative.toAdd b₁ = 0 then 1 else y)) *
          ((if Multiplicative.toAdd a₂ = 0 then 1 else x) *
            (if Multiplicative.toAdd b₂ = 0 then 1 else y))
        have hval2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        generalize Multiplicative.toAdd a₁ = a₁'
        generalize Multiplicative.toAdd b₁ = b₁'
        generalize Multiplicative.toAdd a₂ = a₂'
        generalize Multiplicative.toAdd b₂ = b₂'
        rcases hval2 a₁' with rfl | rfl <;> rcases hval2 b₁' with rfl | rfl <;>
          rcases hval2 a₂' with rfl | rfl <;> rcases hval2 b₂' with rfl | rfl <;>
          simp [hxmul, hymul, h11]
        all_goals first
          | exact hcomm
          | rw [← mul_assoc, hxmul, one_mul]
          | rw [mul_assoc, hymul, mul_one]
          | rw [← mul_assoc y x, ← hcomm, mul_assoc x y, hymul, mul_one]
          | rw [hcomm, mul_assoc, hxmul, mul_one]
          | rw [mul_assoc, ← mul_assoc y x, ← hcomm, mul_assoc x y, hymul, mul_one, hxmul] }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_one']
    rintro ⟨a, b⟩
    constructor
    · intro h
      change (if Multiplicative.toAdd a = 0 then 1 else x) *
          (if Multiplicative.toAdd b = 0 then 1 else y) = 1 at h
      have hval2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      have ha : a = Multiplicative.ofAdd (Multiplicative.toAdd a) := rfl
      have hb : b = Multiplicative.ofAdd (Multiplicative.toAdd b) := rfl
      rw [ha, hb]
      generalize Multiplicative.toAdd a = a' at h ⊢
      generalize Multiplicative.toAdd b = b' at h ⊢
      rcases hval2 a' with rfl | rfl <;> rcases hval2 b' with rfl | rfl <;> simp at h
      · rfl
      · exact absurd h hy1
      · exact absurd h hx1
      · exfalso
        have hxe : x = y := by
          calc x = x * (y * y) := by rw [← sq, hy2, mul_one]
            _ = (x * y) * y := by rw [mul_assoc]
            _ = y := by rw [h, one_mul]
        exact hxy hxe
    · intro h; rw [h, map_one]
  exact ⟨f, hfinj⟩

private theorem mkKleinFourHom_apply_left {G : Type*} [Group G] (x y : G)
    (hx2 : x ^ 2 = 1) (hy2 : y ^ 2 = 1) (hcomm : x * y = y * x)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : x ≠ y) :
    (mkKleinFourHom x y hx2 hy2 hcomm hx1 hy1 hxy).1 (Multiplicative.ofAdd 1, 1) = x := by
  simp [mkKleinFourHom]

private theorem mkKleinFourHom_apply_right {G : Type*} [Group G] (x y : G)
    (hx2 : x ^ 2 = 1) (hy2 : y ^ 2 = 1) (hcomm : x * y = y * x)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : x ≠ y) :
    (mkKleinFourHom x y hx2 hy2 hcomm hx1 hy1 hxy).1 (1, Multiplicative.ofAdd 1) = y := by
  simp [mkKleinFourHom]

private def mkQ8Hom {G : Type*} [Group G] (x y : G)
    (hsq : x ^ 2 = y ^ 2) (hx2_ne : x ^ 2 ≠ 1) (hx4 : x ^ 4 = 1)
    (hconj : y * x = x⁻¹ * y) :
    {f : QuaternionGroup 2 →* G // Function.Injective f} := by
  have hxy : x * y = y * x⁻¹ := by
    calc x * y = x * (y * x) * x⁻¹ := by group
      _ = x * (x⁻¹ * y) * x⁻¹ := by rw [hconj]
      _ = y * x⁻¹ := by group
  have hxinv_eq : x⁻¹ = x ^ 3 :=
    inv_eq_of_mul_eq_one_right' (by calc x ^ 3 * x = x ^ 4 := by group
                                       _ = 1 := hx4)
  have hx_pow_y : ∀ k : ℕ, x ^ k * y = y * x ^ (4 - k % 4) := by
    have hstep : ∀ m : ℕ, x ^ m * y = y * (x⁻¹) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        calc x ^ (m + 1) * y = x ^ m * (x * y) := by rw [pow_succ, mul_assoc]
          _ = x ^ m * (y * x⁻¹) := by rw [hxy]
          _ = (x ^ m * y) * x⁻¹ := by rw [mul_assoc]
          _ = y * (x⁻¹) ^ m * x⁻¹ := by rw [ih]
          _ = y * (x⁻¹) ^ (m + 1) := by rw [mul_assoc, pow_succ]
    intro k
    have hpow_mod : ∀ n : ℕ, x ^ (n % 4) = x ^ n := by
      intro n
      have hdiv : n % 4 + 4 * (n / 4) = n := Nat.mod_add_div n 4
      calc x ^ (n % 4) = x ^ (n % 4) * (x ^ 4) ^ (n / 4) := by rw [hx4, one_pow, mul_one]
        _ = x ^ (n % 4 + 4 * (n / 4)) := by rw [pow_add, pow_mul]
        _ = x ^ n := by rw [hdiv]
    rw [hstep k]
    congr 1
    have hinv_pow : (x⁻¹) ^ k = x ^ (3 * k) := by
      rw [hxinv_eq, ← pow_mul]
    rw [hinv_pow, ← hpow_mod (3 * k), ← hpow_mod (4 - k % 4)]
    have hmod_eq : (3 * k) % 4 = (4 - k % 4) % 4 := by omega
    rw [hmod_eq]
  have hx_pow_zmod : ∀ i j : ZMod 4, x ^ (i + j).val = x ^ i.val * x ^ j.val := by
    intro i j
    rw [ZMod.val_add]
    have hdiv : (i.val + j.val) % 4 + 4 * ((i.val + j.val) / 4) = i.val + j.val :=
      Nat.mod_add_div _ 4
    calc x ^ ((i.val + j.val) % 4)
        = x ^ ((i.val + j.val) % 4) * (x ^ 4) ^ ((i.val + j.val) / 4) := by
          rw [hx4, one_pow, mul_one]
      _ = x ^ ((i.val + j.val) % 4 + 4 * ((i.val + j.val) / 4)) := by rw [pow_add, pow_mul]
      _ = x ^ (i.val + j.val) := by rw [hdiv]
      _ = x ^ i.val * x ^ j.val := pow_add x _ _
  have hx_pow_sub : ∀ i j : ZMod 4, x ^ (j - i).val = x ^ (4 - i.val % 4) * x ^ j.val := by
    intro i j
    rw [← pow_add]
    have hpow_mod : ∀ n : ℕ, x ^ (n % 4) = x ^ n := by
      intro n
      have hdiv : n % 4 + 4 * (n / 4) = n := Nat.mod_add_div n 4
      calc x ^ (n % 4) = x ^ (n % 4) * (x ^ 4) ^ (n / 4) := by rw [hx4, one_pow, mul_one]
        _ = x ^ (n % 4 + 4 * (n / 4)) := by rw [pow_add, pow_mul]
        _ = x ^ n := by rw [hdiv]
    rw [← hpow_mod (4 - i.val % 4 + j.val)]
    have hmod : (j - i).val = (4 - i.val % 4 + j.val) % 4 := by
      fin_cases i <;> fin_cases j <;> decide
    rw [hmod]
  let f : QuaternionGroup 2 →* G :=
    { toFun := fun g =>
        match g with
        | QuaternionGroup.a i => x ^ i.val
        | QuaternionGroup.xa j => y * x ^ j.val
      map_one' := by
        change x ^ (0 : ZMod 4).val = 1
        simp
      map_mul' := fun g₁ g₂ => by
        cases g₁ with
        | a i =>
          cases g₂ with
          | a j =>
            change x ^ (i + j).val = x ^ i.val * x ^ j.val
            exact hx_pow_zmod i j
          | xa j =>
            change y * x ^ (j - i).val = x ^ i.val * (y * x ^ j.val)
            rw [← mul_assoc, hx_pow_y i.val, mul_assoc, hx_pow_sub i j]
        | xa i =>
          cases g₂ with
          | a j =>
            change y * x ^ (i + j).val = (y * x ^ i.val) * x ^ j.val
            rw [mul_assoc, hx_pow_zmod i j]
          | xa j =>
            change x ^ (((2 : ℕ) : ZMod 4) + j - i).val = (y * x ^ i.val) * (y * x ^ j.val)
            calc x ^ (((2 : ℕ) : ZMod 4) + j - i).val
                = x ^ ((2 : ZMod 4) + (j - i)).val := by congr 2; rw [Nat.cast_ofNat, add_sub_assoc]
              _ = x ^ (2 : ZMod 4).val * x ^ (j - i).val := hx_pow_zmod 2 (j - i)
              _ = x ^ 2 * (x ^ (4 - i.val % 4) * x ^ j.val) := by
                rw [hx_pow_sub i j]; rfl
              _ = (y * y) * (x ^ (4 - i.val % 4) * x ^ j.val) := by rw [hsq, sq]
              _ = y * ((y * x ^ (4 - i.val % 4)) * x ^ j.val) := by group
              _ = y * ((x ^ i.val * y) * x ^ j.val) := by rw [← hx_pow_y i.val]
              _ = (y * x ^ i.val) * (y * x ^ j.val) := by group }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_one']
    intro g
    constructor
    · intro hfg
      cases g with
      | a i =>
        change x ^ i.val = 1 at hfg
        have hx_ne : x ≠ 1 := fun h => hx2_ne (by rw [h, one_pow])
        have hx3_ne : x ^ 3 ≠ 1 := fun h => by
          have hx1' : x = 1 := by
            calc x = x ^ 3 * x := by rw [h, one_mul]
              _ = x ^ 4 := by group
              _ = 1 := hx4
          exact hx_ne hx1'
        have hval4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
        rcases hval4 i with rfl | rfl | rfl | rfl
        · rfl
        · have h1 : (1 : ZMod 4).val = 1 := rfl
          rw [h1, pow_one] at hfg
          exact absurd hfg hx_ne
        · have h2 : (2 : ZMod 4).val = 2 := rfl
          rw [h2] at hfg
          exact absurd hfg hx2_ne
        · have h3 : (3 : ZMod 4).val = 3 := rfl
          rw [h3] at hfg
          exact absurd hfg hx3_ne
      | xa j =>
        exfalso
        change y * x ^ j.val = 1 at hfg
        have hy_eq : y = (x ^ j.val)⁻¹ := eq_inv_of_mul_eq_one_left hfg
        have hcomm : y * x = x * y := by
          rw [hy_eq]
          calc (x ^ j.val)⁻¹ * x
              = (x ^ j.val)⁻¹ * (x * x ^ j.val) * (x ^ j.val)⁻¹ := by group
            _ = (x ^ j.val)⁻¹ * (x ^ j.val * x) * (x ^ j.val)⁻¹ := by
              rw [← pow_succ', pow_succ]
            _ = x * (x ^ j.val)⁻¹ := by group
        have hxinv : x⁻¹ = x := mul_right_cancel (hconj.symm.trans hcomm)
        have hx2 : x ^ 2 = 1 := by
          calc x ^ 2 = x⁻¹ * x := by rw [hxinv, sq]
            _ = 1 := inv_mul_cancel x
        exact hx2_ne hx2
    · intro h; rw [h, map_one]
  exact ⟨f, hfinj⟩

private theorem mkQ8Hom_apply_a_one {G : Type*} [Group G] (x y : G)
    (hsq : x ^ 2 = y ^ 2) (hx2_ne : x ^ 2 ≠ 1) (hx4 : x ^ 4 = 1) (hconj : y * x = x⁻¹ * y) :
    (mkQ8Hom x y hsq hx2_ne hx4 hconj).1 (QuaternionGroup.a 1) = x := by
  change x ^ (1 : ZMod 4).val = x
  rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]

private theorem mkQ8Hom_apply_xa_zero {G : Type*} [Group G] (x y : G)
    (hsq : x ^ 2 = y ^ 2) (hx2_ne : x ^ 2 ≠ 1) (hx4 : x ^ 4 = 1) (hconj : y * x = x⁻¹ * y) :
    (mkQ8Hom x y hsq hx2_ne hx4 hconj).1 (QuaternionGroup.xa 0) = y := by
  change y * x ^ (0 : ZMod 4).val = y
  simp

/-! ### Modular `p`-Groups `M_{p^n}` -/

@[simp] private theorem modularPGroup_one_fst (p n : ℕ) :
    (1 : ModularPGroup p n).fst = 0 := rfl

@[simp] private theorem modularPGroup_one_snd (p n : ℕ) :
    (1 : ModularPGroup p n).snd = 0 := rfl

@[simp] private theorem modularPGroup_mul_fst {p n : ℕ} (g₁ g₂ : ModularPGroup p n) :
    (g₁ * g₂).fst = g₁.fst + g₂.fst * modTwist p n g₁.snd := rfl

@[simp] private theorem modularPGroup_mul_snd {p n : ℕ} (g₁ g₂ : ModularPGroup p n) :
    (g₁ * g₂).snd = g₁.snd + g₂.snd := rfl

theorem card_modularPGroup {p n : ℕ} [NeZero p] (hn : 1 ≤ n) :
    Fintype.card (ModularPGroup p n) = p ^ n := by
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (NeZero.ne p)⟩
  rw [Fintype.card_congr (modularPGroupEquivProd p n), Fintype.card_prod, ZMod.card, ZMod.card,
    ← pow_succ, Nat.sub_add_cancel hn]

theorem isPGroup_modularPGroup {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    IsPGroup p (ModularPGroup p n) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine IsPGroup.of_card (n := n) ?_
  rw [Nat.card_eq_fintype_card, card_modularPGroup hn]

theorem not_commutative_modularPGroup {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) :
    ¬ IsMulCommutative (ModularPGroup p n) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  intro hcomm
  have h := congrArg ModularPGroup.fst
    (hcomm.is_comm.comm (⟨0, 1⟩ : ModularPGroup p n) ⟨1, 0⟩)
  simp only [modularPGroup_mul_fst, modTwist, hn, hp.pos, and_self, ↓reduceIte, ZMod.val_one,
    Nat.cast_one, one_mul, zero_add, zero_mul, add_zero] at h
  have h0 : ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) = 0 := by
    have := congrArg (fun z : ZMod (p ^ (n - 1)) => z - 1) h
    simpa using this
  have hdvd : p ^ (n - 1) ∣ p ^ (n - 2) := (ZMod.natCast_eq_zero_iff _ _).mp h0
  have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  omega

private theorem modularPGroup_pow {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (g : ModularPGroup p n) (m : ℕ) :
    g ^ m = ⟨(m : ZMod (p ^ (n - 1))) * g.fst +
        ((m.choose 2 : ℕ) : ZMod (p ^ (n - 1))) * g.fst * (g.snd.val : ZMod (p ^ (n - 1))) *
          ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))),
      (m : ZMod p) * g.snd⟩ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hval_mul : ∀ (k : ℕ) (b : ZMod p),
      ((((k : ZMod p) * b).val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) =
        (k : ZMod (p ^ (n - 1))) * (b.val : ZMod (p ^ (n - 1))) *
          ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) := by
    intro k b
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, zmod_val_mul_pow_pred_pred hn hp.pos, add_mul, ih]
      push_cast
      ring
  induction m with
  | zero =>
    apply ModularPGroup.ext <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    apply ModularPGroup.ext
    · simp only [modularPGroup_mul_fst, modTwist, hn, hp.pos, and_self, ↓reduceIte]
      have hchoose : (m + 1).choose 2 = m.choose 2 + m := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [hchoose]
      have hm := hval_mul m g.snd
      calc
        ((m : ZMod (p ^ (n - 1))) * g.fst +
            ((m.choose 2 : ℕ) : ZMod (p ^ (n - 1))) * g.fst * (g.snd.val : ZMod (p ^ (n - 1))) *
              ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) +
            g.fst * (1 + (((m : ZMod p) * g.snd).val : ZMod (p ^ (n - 1))) *
              ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))))
          = (m : ZMod (p ^ (n - 1))) * g.fst + g.fst +
            ((m.choose 2 : ℕ) : ZMod (p ^ (n - 1))) * g.fst * (g.snd.val : ZMod (p ^ (n - 1))) *
              ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) +
            g.fst * ((((m : ZMod p) * g.snd).val : ZMod (p ^ (n - 1))) *
              ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) := by ring
        _ = (m : ZMod (p ^ (n - 1))) * g.fst + g.fst +
            ((m.choose 2 : ℕ) : ZMod (p ^ (n - 1))) * g.fst * (g.snd.val : ZMod (p ^ (n - 1))) *
              ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) +
            g.fst * ((m : ZMod (p ^ (n - 1))) * (g.snd.val : ZMod (p ^ (n - 1))) *
              ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) := by rw [hm]
        _ = _ := by push_cast; ring
    · simp only [modularPGroup_mul_snd]
      push_cast
      ring

private theorem modularPGroup_pow_p_eq_one_iff {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (h2 : p = 2 → 4 ≤ n) (g : ModularPGroup p n) :
    g ^ p = 1 ↔ p ^ (n - 2) ∣ g.fst.val := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero (n - 1) hp.ne_zero⟩
  have hmul_p : p ^ (n - 1) = p * p ^ (n - 2) := (pow_mul_pred_pred (by omega)).symm
  have hdvd_iff : ((p : ℕ) : ZMod (p ^ (n - 1))) * g.fst = 0 ↔ p ^ (n - 2) ∣ g.fst.val := by
    have hval : ((p : ℕ) : ZMod (p ^ (n - 1))) * g.fst =
        ((p * g.fst.val : ℕ) : ZMod (p ^ (n - 1))) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hval, ZMod.natCast_eq_zero_iff]
    exact ⟨fun hd => dvd_of_eq_mul_dvd' hmul_p hd hp.pos,
      fun hd => dvd_of_eq_mul_dvd_right' hmul_p hd⟩
  rw [modularPGroup_pow hp hn g p, ModularPGroup.ext_iff]
  simp only [modularPGroup_one_fst, modularPGroup_one_snd, ZMod.natCast_self, zero_mul, and_true]
  by_cases hp2 : p = 2
  · subst hp2
    have hn4 : 4 ≤ n := h2 rfl
    have hch : (2 : ℕ).choose 2 = 1 := rfl
    rw [hch, Nat.cast_one, one_mul]
    have hfac : (((2 : ℕ) : ZMod (2 ^ (n - 1))) * g.fst +
        g.fst * (g.snd.val : ZMod (2 ^ (n - 1))) *
          ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1)))) =
        (((2 : ℕ) : ZMod (2 ^ (n - 1))) * g.fst) *
          (1 + (g.snd.val : ZMod (2 ^ (n - 1))) * ((2 ^ (n - 3) : ℕ) : ZMod (2 ^ (n - 1)))) := by
      have hpow : ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) =
          ((2 : ℕ) : ZMod (2 ^ (n - 1))) * ((2 ^ (n - 3) : ℕ) : ZMod (2 ^ (n - 1))) := by
        have h : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by rw [← pow_succ']; congr 1; omega
        rw [h, Nat.cast_mul]
      rw [hpow]
      ring
    rw [hfac]
    have hunit : IsUnit (1 + (g.snd.val : ZMod (2 ^ (n - 1))) *
        ((2 ^ (n - 3) : ℕ) : ZMod (2 ^ (n - 1)))) := by
      have hcast : 1 + (g.snd.val : ZMod (2 ^ (n - 1))) *
          ((2 ^ (n - 3) : ℕ) : ZMod (2 ^ (n - 1))) =
          (((1 + g.snd.val * 2 ^ (n - 3) : ℕ)) : ZMod (2 ^ (n - 1))) := by
        push_cast; rfl
      rw [hcast, ZMod.isUnit_iff_coprime]
      refine Nat.Coprime.pow_right (n - 1) ?_
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro hdvd
      have h2div : 2 ∣ g.snd.val * 2 ^ (n - 3) :=
        dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
      have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2div).mp hdvd
      exact absurd h1 (by decide)
    rw [hunit.mul_left_eq_zero]
    exact hdvd_iff
  · have hodd : Odd p := hp.odd_of_ne_two hp2
    have hch_dvd : p ∣ p.choose 2 := by
      rw [Nat.choose_two_right]
      obtain ⟨k, hk⟩ := hodd
      have h1 : p - 1 = 2 * k := by omega
      rw [h1, show p * (2 * k) = 2 * (p * k) by ring, Nat.mul_div_right _ (by decide)]
      exact dvd_mul_right p k
    have hzero : ((p.choose 2 : ℕ) : ZMod (p ^ (n - 1))) *
        ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hmul_p]
      exact Nat.mul_dvd_mul_right hch_dvd (p ^ (n - 2))
    have hterm0 : ((p.choose 2 : ℕ) : ZMod (p ^ (n - 1))) * g.fst *
        (g.snd.val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) = 0 := by
      calc _ = g.fst * (g.snd.val : ZMod (p ^ (n - 1))) *
          (((p.choose 2 : ℕ) : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) := by
            ring
        _ = 0 := by rw [hzero, mul_zero]
    rw [hterm0, add_zero]
    exact hdvd_iff

private theorem modularPGroup_pow_pred_pred {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (h2 : p = 2 → 4 ≤ n) (g : ModularPGroup p n) :
    g ^ (p ^ (n - 2)) = ⟨((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) * g.fst, 0⟩ := by
  rw [modularPGroup_pow hp hn g (p ^ (n - 2))]
  apply ModularPGroup.ext
  · have hch_dvd : p ∣ (p ^ (n - 2)).choose 2 := by
      rw [Nat.choose_two_right]
      by_cases hp2 : p = 2
      · subst hp2
        have hn4 : 4 ≤ n := h2 rfl
        have hsplit : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by rw [← pow_succ']; congr 1; omega
        rw [hsplit, mul_assoc, Nat.mul_div_right _ (by decide)]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      · have hodd : Odd (p ^ (n - 2)) := (hp.odd_of_ne_two hp2).pow
        obtain ⟨k, hk⟩ := hodd
        have h1 : p ^ (n - 2) - 1 = 2 * k := by omega
        rw [h1, show p ^ (n - 2) * (2 * k) = 2 * (p ^ (n - 2) * k) by ring,
          Nat.mul_div_right _ (by decide)]
        exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) k
    have hzero : (((p ^ (n - 2)).choose 2 : ℕ) : ZMod (p ^ (n - 1))) *
        ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← pow_mul_pred_pred (by omega)]
      exact Nat.mul_dvd_mul_right hch_dvd (p ^ (n - 2))
    have hterm0 : (((p ^ (n - 2)).choose 2 : ℕ) : ZMod (p ^ (n - 1))) * g.fst *
        (g.snd.val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) = 0 := by
      calc _ = g.fst * (g.snd.val : ZMod (p ^ (n - 1))) *
          ((((p ^ (n - 2)).choose 2 : ℕ) : ZMod (p ^ (n - 1))) *
            ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) := by ring
        _ = 0 := by rw [hzero, mul_zero]
    rw [hterm0, add_zero]
  · have hdvd : p ∣ p ^ (n - 2) := dvd_pow_self p (by omega)
    have h0 : ((p ^ (n - 2) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    change ((p ^ (n - 2) : ℕ) : ZMod p) * g.snd = 0
    rw [h0, zero_mul]

private theorem modularPGroup_pow_pred {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (h2 : p = 2 → 4 ≤ n) (g : ModularPGroup p n) :
    g ^ (p ^ (n - 1)) = 1 := by
  have hmul : p ^ (n - 2) * p = p ^ (n - 1) := pow_pred_pred_mul (by omega)
  rw [← hmul, pow_mul, modularPGroup_pow_pred_pred hp hn h2 g,
    modularPGroup_pow_p_eq_one_iff hp hn h2]
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero (n - 1) hp.ne_zero⟩
  have hval : (((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) * g.fst).val =
      (p ^ (n - 2) * g.fst.val) % p ^ (n - 1) := by
    have hcast : ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) * g.fst =
        ((p ^ (n - 2) * g.fst.val : ℕ) : ZMod (p ^ (n - 1))) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.val_natCast]
  rw [hval]
  exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow p (by omega))).mpr (dvd_mul_right _ _)

private theorem modularPGroup_orderOf_eq_pow_pred_iff {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (h2 : p = 2 → 4 ≤ n) (g : ModularPGroup p n) :
    orderOf g = p ^ (n - 1) ↔ ¬ p ∣ g.fst.val := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero (n - 1) hp.ne_zero⟩
  have hpow1 : g ^ (p ^ (n - 1)) = 1 := modularPGroup_pow_pred hp hn h2 g
  have hpg : IsPGroup p (ModularPGroup p n) := isPGroup_modularPGroup hp (by omega)
  have hne_iff : g ^ (p ^ (n - 2)) ≠ 1 ↔ ¬ p ∣ g.fst.val := by
    rw [modularPGroup_pow_pred_pred hp hn h2 g, ne_eq, ModularPGroup.ext_iff]
    simp only [modularPGroup_one_fst, modularPGroup_one_snd, and_true]
    have hval : ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) * g.fst =
        ((p ^ (n - 2) * g.fst.val : ℕ) : ZMod (p ^ (n - 1))) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hval, ZMod.natCast_eq_zero_iff]
    have hmul : p ^ (n - 1) = p ^ (n - 2) * p := (pow_pred_pred_mul (by omega)).symm
    exact not_congr ⟨fun hd => dvd_of_eq_mul_dvd' hmul hd (pow_pos hp.pos _),
      fun hd => dvd_of_eq_mul_dvd_right' hmul hd⟩
  rw [← hne_iff]
  constructor
  · intro hord h1
    have hdvd := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hdvd
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    omega
  · intro hne
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hpg g
    have hkle : k ≤ n - 1 := by
      have hdvd := orderOf_dvd_of_pow_eq_one hpow1
      rw [hk] at hdvd
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    have hkgt : n - 2 < k := by
      by_contra hle
      have hle' : k ≤ n - 2 := by omega
      obtain ⟨q, hq⟩ := Nat.pow_dvd_pow p hle'
      apply hne
      rw [hq, pow_mul]
      have h := pow_orderOf_eq_one g
      rw [hk] at h
      rw [h, one_pow]
    have hkeq : k = n - 1 := by omega
    rw [hk, hkeq]

theorem card_mulAut_modularPGroup {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (h2 : p = 2 → 4 ≤ n) :
    Nat.card (MulAut (ModularPGroup p n)) = p ^ n * (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero (n - 1) hp.ne_zero⟩
  have hmul_p : p * p ^ (n - 2) = p ^ (n - 1) := pow_mul_pred_pred (by omega)
  let x : ModularPGroup p n := ⟨1, 0⟩
  let y : ModularPGroup p n := ⟨0, 1⟩
  have hx_pow : ∀ k : ℕ, x ^ k = ⟨(k : ZMod (p ^ (n - 1))), 0⟩ := by
    intro k
    rw [modularPGroup_pow hp hn x k]
    apply ModularPGroup.ext <;> simp [x]
  have hy_pow : ∀ k : ℕ, y ^ k = ⟨0, (k : ZMod p)⟩ := by
    intro k
    rw [modularPGroup_pow hp hn y k]
    apply ModularPGroup.ext <;> simp [y]
  have hdecomp : ∀ g : ModularPGroup p n, g = x ^ g.fst.val * y ^ g.snd.val := by
    intro g
    rw [hx_pow, hy_pow]
    apply ModularPGroup.ext <;> simp [modTwist_zero]
  have hrel : y * x = x * x ^ (p ^ (n - 2)) * y := by
    rw [hx_pow]
    apply ModularPGroup.ext
    · have h1 : (ZMod.cast (1 : ZMod p) : ZMod (p ^ (n - 1))) = 1 := by
        rw [ZMod.cast_eq_val, ZMod.val_one, Nat.cast_one]
      simp [x, y, modTwist, hn, hp.pos, h1]
    · simp [x, y]
  have hx_ord : orderOf x = p ^ (n - 1) := by
    rw [modularPGroup_orderOf_eq_pow_pred_iff hp hn h2]
    have : Fact (1 < p ^ (n - 1)) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
    change ¬ p ∣ (1 : ZMod (p ^ (n - 1))).val
    rw [ZMod.val_one]
    exact hp.not_dvd_one
  have hy_pow_p : y ^ p = 1 := by
    rw [modularPGroup_pow_p_eq_one_iff hp hn h2]
    simp [y]
  let toTriple : MulAut (ModularPGroup p n) → (ZMod (p ^ (n - 1)))ˣ × ZMod p × ZMod p := fun φ =>
    let a₁ := (φ x).fst
    let b₁ := (φ x).snd
    have ha₁_not_dvd : ¬ p ∣ a₁.val := by
      rw [← modularPGroup_orderOf_eq_pow_pred_iff hp hn h2 (φ x), mulEquiv_orderOf φ x, hx_ord]
    have ha₁_unit : IsUnit a₁ := by
      rw [← ZMod.natCast_zmod_val a₁, ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow_right (n - 1) ((hp.coprime_iff_not_dvd.mpr ha₁_not_dvd).symm)
    let u : ZMod p := (((φ y).fst.val / p ^ (n - 2) : ℕ) : ZMod p)
    (ha₁_unit.unit, b₁, u)
  have hφy_eq : ∀ φ : MulAut (ModularPGroup p n),
      φ y = ⟨((((φ y).fst.val / p ^ (n - 2) : ℕ) : ZMod p).val : ZMod (p ^ (n - 1))) *
        ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))), 1⟩ := by
    intro φ
    have hφyp : (φ y) ^ p = 1 := by rw [← map_pow, hy_pow_p, map_one]
    have hdvd : p ^ (n - 2) ∣ (φ y).fst.val := (modularPGroup_pow_p_eq_one_iff hp hn h2 (φ y)).mp hφyp
    have hlt : (φ y).fst.val / p ^ (n - 2) < p := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos (n - 2)), hmul_p]
      exact (φ y).fst.val_lt
    have hfst : (φ y).fst =
        ((((φ y).fst.val / p ^ (n - 2) : ℕ) : ZMod p).val : ZMod (p ^ (n - 1))) *
          ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) := by
      rw [ZMod.val_natCast_of_lt hlt, ← Nat.cast_mul, Nat.div_mul_cancel hdvd,
        ZMod.natCast_zmod_val]
    have hφrel := congrArg (fun g => g.fst) (congrArg φ hrel)
    rw [map_mul, map_mul, map_mul, map_pow, modularPGroup_pow_pred_pred hp hn h2 (φ x)] at hφrel
    simp only [modularPGroup_mul_fst, modularPGroup_mul_snd, add_zero, modTwist, hn, hp.pos,
      and_self, ↓reduceIte] at hφrel
    have hsq := pow_pred_pred_sq_eq_zero (p := p) hn
    have h1 : (((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) * (φ x).fst) *
        (1 + ((φ x).snd.val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) =
        ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) * (φ x).fst := by
      calc _ = ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) * (φ x).fst +
          (φ x).fst * ((φ x).snd.val : ZMod (p ^ (n - 1))) *
            (((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) *
              ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) := by ring
        _ = _ := by rw [hsq, mul_zero, add_zero]
    have h2' : (φ y).fst * (1 + ((φ x).snd.val : ZMod (p ^ (n - 1))) *
        ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) = (φ y).fst := by
      rw [hfst]
      calc _ = ((((φ y).fst.val / p ^ (n - 2) : ℕ) : ZMod p).val : ZMod (p ^ (n - 1))) *
            ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) +
          ((((φ y).fst.val / p ^ (n - 2) : ℕ) : ZMod p).val : ZMod (p ^ (n - 1))) *
            ((φ x).snd.val : ZMod (p ^ (n - 1))) *
            (((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) *
              ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) := by ring
        _ = _ := by rw [hsq, mul_zero, add_zero]
    rw [h1, h2'] at hφrel
    have hcancel : (((φ y).snd.val : ZMod (p ^ (n - 1))) *
        ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) * (φ x).fst =
        ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) * (φ x).fst := by
      linear_combination hφrel
    have ha₁_not_dvd : ¬ p ∣ (φ x).fst.val := by
      rw [← modularPGroup_orderOf_eq_pow_pred_iff hp hn h2 (φ x), mulEquiv_orderOf φ x, hx_ord]
    have ha₁_unit : IsUnit (φ x).fst := by
      rw [← ZMod.natCast_zmod_val (φ x).fst, ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow_right (n - 1) ((hp.coprime_iff_not_dvd.mpr ha₁_not_dvd).symm)
    have hb2_eq : ((φ y).snd.val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) =
        ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) :=
      ha₁_unit.mul_right_cancel hcancel
    have hb2_val : (φ y).snd.val = 1 := by
      have hcast : (((φ y).snd.val * p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) =
          ((1 * p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) := by
        simpa [Nat.cast_mul] using hb2_eq
      rw [ZMod.natCast_eq_natCast_iff] at hcast
      have h1_lt : 1 * p ^ (n - 2) < p ^ (n - 1) := by
        rw [← hmul_p]; exact Nat.mul_lt_mul_of_pos_right hp.one_lt (pow_pos hp.pos _)
      have h2_lt : (φ y).snd.val * p ^ (n - 2) < p ^ (n - 1) := by
        rw [← hmul_p]; exact Nat.mul_lt_mul_of_pos_right (φ y).snd.val_lt (pow_pos hp.pos _)
      rw [Nat.ModEq, Nat.mod_eq_of_lt h2_lt, Nat.mod_eq_of_lt h1_lt] at hcast
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (n - 2)) hcast
    have hsnd : (φ y).snd = 1 := by
      rw [← ZMod.natCast_zmod_val (φ y).snd, hb2_val, Nat.cast_one]
    exact ModularPGroup.ext hfst hsnd
  let ofTriple : (ZMod (p ^ (n - 1)))ˣ × ZMod p × ZMod p → MulAut (ModularPGroup p n) := fun ⟨a₁, b₁, u⟩ =>
    let x' : ModularPGroup p n := ⟨a₁.val, b₁⟩
    let y' : ModularPGroup p n :=
      ⟨(u.val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))), 1⟩
    have hx'_pow : x' ^ (p ^ (n - 1)) = 1 := modularPGroup_pow_pred hp hn h2 x'
    have hy'_pow : y' ^ p = 1 := by
      rw [modularPGroup_pow_p_eq_one_iff hp hn h2]
      have hlt : u.val * p ^ (n - 2) < p ^ (n - 1) := by
        rw [← hmul_p]
        exact Nat.mul_lt_mul_of_pos_right u.val_lt (pow_pos hp.pos _)
      have hval : y'.fst.val = u.val * p ^ (n - 2) := by
        change ((u.val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))).val = _
        rw [← Nat.cast_mul, ZMod.val_natCast_of_lt hlt]
      rw [hval]
      exact dvd_mul_left _ _
    have hrel' : y' * x' = x' ^ (1 + p ^ (n - 2)) * y' := by
      rw [pow_add, pow_one, modularPGroup_pow_pred_pred hp hn h2 x']
      apply ModularPGroup.ext
      · simp only [modularPGroup_mul_fst, modularPGroup_mul_snd, add_zero, modTwist, hn, hp.pos,
          and_self, ↓reduceIte, ZMod.val_one, Nat.cast_one, one_mul, x', y']
        have hsq := pow_pred_pred_sq_eq_zero (p := p) hn
        have h1 : (((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) * a₁.val) *
            (1 + (b₁.val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) =
            ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) * a₁.val := by
          calc _ = ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) * a₁.val +
              a₁.val * (b₁.val : ZMod (p ^ (n - 1))) *
                (((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) *
                  ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) := by ring
            _ = _ := by rw [hsq, mul_zero, add_zero]
        have h2' : ((u.val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) *
            (1 + (b₁.val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) =
            (u.val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) := by
          calc _ = (u.val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) +
              (u.val : ZMod (p ^ (n - 1))) * (b₁.val : ZMod (p ^ (n - 1))) *
                (((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) *
                  ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) := by ring
            _ = _ := by rw [hsq, mul_zero, add_zero]
        rw [h1, h2']
        ring
      · simp only [modularPGroup_mul_snd, add_zero, x', y']
        ring
    have hcomm_y_xk : ∀ k : ℕ, y' * x' ^ k = x' ^ (k * (1 + p ^ (n - 2))) * y' := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc y' * x' ^ (k + 1) = (y' * x' ^ k) * x' := by rw [pow_succ, mul_assoc]
          _ = x' ^ (k * (1 + p ^ (n - 2))) * (y' * x') := by rw [ih, mul_assoc]
          _ = x' ^ (k * (1 + p ^ (n - 2))) * (x' ^ (1 + p ^ (n - 2)) * y') := by rw [hrel']
          _ = x' ^ ((k + 1) * (1 + p ^ (n - 2))) * y' := by
            rw [← mul_assoc, ← pow_add, add_mul, one_mul]
    have hcomm_ym_xk : ∀ m k : ℕ, y' ^ m * x' ^ k = x' ^ (k * (1 + m * p ^ (n - 2))) * y' ^ m := by
      intro m
      induction m with
      | zero => intro k; simp
      | succ m ih =>
        intro k
        have hpow_mod : ∀ r : ℕ, x' ^ (r % p ^ (n - 1)) = x' ^ r := by
          intro r
          have hdiv : r % p ^ (n - 1) + p ^ (n - 1) * (r / p ^ (n - 1)) = r := Nat.mod_add_div _ _
          calc x' ^ (r % p ^ (n - 1))
              = x' ^ (r % p ^ (n - 1)) * (x' ^ (p ^ (n - 1))) ^ (r / p ^ (n - 1)) := by
                rw [hx'_pow, one_pow, mul_one]
            _ = x' ^ (r % p ^ (n - 1) + p ^ (n - 1) * (r / p ^ (n - 1))) := by rw [pow_add, pow_mul]
            _ = x' ^ r := by rw [hdiv]
        calc y' ^ (m + 1) * x' ^ k
            = y' ^ m * (y' * x' ^ k) := by rw [pow_succ, mul_assoc]
          _ = y' ^ m * (x' ^ (k * (1 + p ^ (n - 2))) * y') := by rw [hcomm_y_xk]
          _ = (y' ^ m * x' ^ (k * (1 + p ^ (n - 2)))) * y' := by rw [mul_assoc]
          _ = x' ^ (k * (1 + p ^ (n - 2)) * (1 + m * p ^ (n - 2))) * y' ^ (m + 1) := by
            rw [ih, mul_assoc, ← pow_succ]
          _ = x' ^ (k * (1 + (m + 1) * p ^ (n - 2))) * y' ^ (m + 1) := by
            congr 1
            rw [← hpow_mod (k * (1 + p ^ (n - 2)) * (1 + m * p ^ (n - 2))),
              ← hpow_mod (k * (1 + (m + 1) * p ^ (n - 2)))]
            congr 1
            have hmod : k * (1 + p ^ (n - 2)) * (1 + m * p ^ (n - 2)) ≡
                k * (1 + (m + 1) * p ^ (n - 2)) [MOD p ^ (n - 1)] := by
              have hdiff : k * (1 + p ^ (n - 2)) * (1 + m * p ^ (n - 2)) =
                  k * (1 + (m + 1) * p ^ (n - 2)) + k * m * (p ^ (n - 2) * p ^ (n - 2)) := by ring
              rw [hdiff, Nat.ModEq]
              have hdvd : p ^ (n - 1) ∣ p ^ (n - 2) * p ^ (n - 2) := by
                rw [← pow_add]; exact Nat.pow_dvd_pow p (by omega)
              obtain ⟨q, hq⟩ := hdvd
              rw [hq, show k * m * (p ^ (n - 1) * q) = p ^ (n - 1) * (k * m * q) by ring,
                Nat.add_mul_mod_self_left]
            exact hmod
    let ψ : ModularPGroup p n →* ModularPGroup p n :=
      { toFun := fun g => x' ^ g.fst.val * y' ^ g.snd.val
        map_one' := by change x' ^ (0 : ZMod (p ^ (n - 1))).val * y' ^ (0 : ZMod p).val = 1; simp
        map_mul' := fun g₁ g₂ => by
          have hx_mod : ∀ r : ℕ, x' ^ (r % p ^ (n - 1)) = x' ^ r := by
            intro r
            have hdiv : r % p ^ (n - 1) + p ^ (n - 1) * (r / p ^ (n - 1)) = r := Nat.mod_add_div _ _
            calc x' ^ (r % p ^ (n - 1))
                = x' ^ (r % p ^ (n - 1)) * (x' ^ (p ^ (n - 1))) ^ (r / p ^ (n - 1)) := by
                  rw [hx'_pow, one_pow, mul_one]
              _ = x' ^ (r % p ^ (n - 1) + p ^ (n - 1) * (r / p ^ (n - 1))) := by rw [pow_add, pow_mul]
              _ = x' ^ r := by rw [hdiv]
          have hy_mod : ∀ r : ℕ, y' ^ (r % p) = y' ^ r := by
            intro r
            have hdiv : r % p + p * (r / p) = r := Nat.mod_add_div _ _
            calc y' ^ (r % p)
                = y' ^ (r % p) * (y' ^ p) ^ (r / p) := by rw [hy'_pow, one_pow, mul_one]
              _ = y' ^ (r % p + p * (r / p)) := by rw [pow_add, pow_mul]
              _ = y' ^ r := by rw [hdiv]
          have hval_eq : (g₁.fst + g₂.fst * modTwist p n g₁.snd).val =
              (g₁.fst.val + g₂.fst.val * (1 + g₁.snd.val * p ^ (n - 2))) % p ^ (n - 1) := by
            simp only [modTwist, hn, hp.pos, and_self, ↓reduceIte]
            have hcast : g₁.fst + g₂.fst * (1 + (g₁.snd.val : ZMod (p ^ (n - 1))) *
                ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) =
                (((g₁.fst.val + g₂.fst.val * (1 + g₁.snd.val * p ^ (n - 2)) : ℕ)) :
                  ZMod (p ^ (n - 1))) := by
              push_cast [ZMod.natCast_zmod_val]; ring
            rw [hcast, ZMod.val_natCast]
          change x' ^ (g₁.fst + g₂.fst * modTwist p n g₁.snd).val * y' ^ (g₁.snd + g₂.snd).val =
            (x' ^ g₁.fst.val * y' ^ g₁.snd.val) * (x' ^ g₂.fst.val * y' ^ g₂.snd.val)
          calc x' ^ (g₁.fst + g₂.fst * modTwist p n g₁.snd).val * y' ^ (g₁.snd + g₂.snd).val
              = x' ^ (g₁.fst.val + g₂.fst.val * (1 + g₁.snd.val * p ^ (n - 2))) *
                  y' ^ (g₁.snd.val + g₂.snd.val) := by
                rw [hval_eq, hx_mod, ZMod.val_add, hy_mod]
            _ = (x' ^ g₁.fst.val * x' ^ (g₂.fst.val * (1 + g₁.snd.val * p ^ (n - 2)))) *
                  (y' ^ g₁.snd.val * y' ^ g₂.snd.val) := by rw [pow_add, pow_add]
            _ = x' ^ g₁.fst.val * (x' ^ (g₂.fst.val * (1 + g₁.snd.val * p ^ (n - 2))) *
                  y' ^ g₁.snd.val) * y' ^ g₂.snd.val := by group
            _ = x' ^ g₁.fst.val * (y' ^ g₁.snd.val * x' ^ g₂.fst.val) * y' ^ g₂.snd.val := by
                rw [← hcomm_ym_xk]
            _ = (x' ^ g₁.fst.val * y' ^ g₁.snd.val) * (x' ^ g₂.fst.val * y' ^ g₂.snd.val) := by
                group }
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_one']
      intro g
      constructor
      · intro hψg
        have hfst0 : (ψ g).fst = 0 := congrArg ModularPGroup.fst hψg
        have hsnd0 : (ψ g).snd = 0 := congrArg ModularPGroup.snd hψg
        let proj : ZMod (p ^ (n - 1)) →+* ZMod p :=
          ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
        have hproj0 : proj (ψ g).fst = 0 := by rw [hfst0, map_zero]
        have hproj_val : proj (ψ g).fst = (g.fst.val : ZMod p) * proj a₁.val := by
          change proj ((x' ^ g.fst.val * y' ^ g.snd.val).fst) = _
          rw [modularPGroup_pow hp hn x' g.fst.val, modularPGroup_pow hp hn y' g.snd.val]
          simp [x', y', zero_pow (show n - 2 ≠ 0 by omega)]
          exact Or.inl (ZMod.castHom_apply (R := ZMod p) g.fst)
        rw [hproj_val] at hproj0
        have ha₁_proj_ne : proj a₁.val ≠ 0 := by
          intro h0
          have hu_proj : IsUnit (proj a₁.val) := a₁.isUnit.map proj
          rw [h0] at hu_proj
          exact not_isUnit_zero hu_proj
        have hgfst_modp : (g.fst.val : ZMod p) = 0 :=
          (mul_eq_zero.mp hproj0).resolve_right ha₁_proj_ne
        have hsnd_eq : (ψ g).snd = (g.fst.val : ZMod p) * b₁ + g.snd := by
          change (x' ^ g.fst.val * y' ^ g.snd.val).snd = _
          rw [modularPGroup_pow hp hn x' g.fst.val, modularPGroup_pow hp hn y' g.snd.val]
          simp [x', y']
        rw [hsnd_eq, hgfst_modp, zero_mul, zero_add] at hsnd0
        have hx'g : x' ^ g.fst.val = 1 := by
          have : ψ g = x' ^ g.fst.val := by
            change x' ^ g.fst.val * y' ^ g.snd.val = _
            rw [hsnd0, ZMod.val_zero, pow_zero, mul_one]
          rwa [this] at hψg
        have hx'_ord : orderOf x' = p ^ (n - 1) := by
          rw [modularPGroup_orderOf_eq_pow_pred_iff hp hn h2]
          intro hdvd
          have hcop : Nat.Coprime a₁.val.val (p ^ (n - 1)) := by
            rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
            exact a₁.isUnit
          have h1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd (dvd_pow_self p (by omega))
          exact hp.not_dvd_one h1
        have hgfst_dvd : p ^ (n - 1) ∣ g.fst.val := by
          have hd := orderOf_dvd_of_pow_eq_one hx'g
          rwa [hx'_ord] at hd
        have hgfst0 : g.fst = 0 := by
          rw [← ZMod.natCast_zmod_val g.fst, ZMod.natCast_eq_zero_iff]
          exact hgfst_dvd
        exact ModularPGroup.ext hgfst0 hsnd0
      · intro h; rw [h, map_one]
    MulEquiv.ofBijective ψ (Finite.injective_iff_bijective.mp hψ_inj)
  let eAut : MulAut (ModularPGroup p n) ≃ (ZMod (p ^ (n - 1)))ˣ × ZMod p × ZMod p :=
    { toFun := toTriple
      invFun := ofTriple
      left_inv := fun φ => by
        apply MulEquiv.ext
        intro g
        rw [hdecomp g, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow]
        have hval1_c : (1 : ZMod (p ^ (n - 1))).val = 1 := by
          have : Fact (1 < p ^ (n - 1)) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
          exact ZMod.val_one (p ^ (n - 1))
        have hval1_p : (1 : ZMod p).val = 1 := ZMod.val_one p
        have h1 : ofTriple (toTriple φ) x = φ x := by
          change (⟨(φ x).fst, (φ x).snd⟩ : ModularPGroup p n) ^
            (1 : ZMod (p ^ (n - 1))).val * _ ^ (0 : ZMod p).val = φ x
          rw [hval1_c, ZMod.val_zero, pow_one, pow_zero, mul_one]
        have h2' : ofTriple (toTriple φ) y = φ y := by
          change _ ^ (0 : ZMod (p ^ (n - 1))).val *
            (⟨((((φ y).fst.val / p ^ (n - 2) : ℕ) : ZMod p).val : ZMod (p ^ (n - 1))) *
              ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))), 1⟩ : ModularPGroup p n) ^
                (1 : ZMod p).val = φ y
          rw [ZMod.val_zero, hval1_p, pow_zero, pow_one, one_mul]
          exact (hφy_eq φ).symm
        rw [h1, h2']
      right_inv := fun ⟨a₁, b₁, u⟩ => by
        have hval1_c : (1 : ZMod (p ^ (n - 1))).val = 1 := by
          have : Fact (1 < p ^ (n - 1)) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
          exact ZMod.val_one (p ^ (n - 1))
        have hval1_p : (1 : ZMod p).val = 1 := ZMod.val_one p
        have hx_img : ofTriple (a₁, b₁, u) x = ⟨a₁.val, b₁⟩ := by
          change (⟨a₁.val, b₁⟩ : ModularPGroup p n) ^ (1 : ZMod (p ^ (n - 1))).val *
            _ ^ (0 : ZMod p).val = _
          rw [hval1_c, ZMod.val_zero, pow_one, pow_zero, mul_one]
        have hy_img : ofTriple (a₁, b₁, u) y =
            ⟨(u.val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))), 1⟩ := by
          change _ ^ (0 : ZMod (p ^ (n - 1))).val *
            (⟨(u.val : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))), 1⟩ :
              ModularPGroup p n) ^ (1 : ZMod p).val = _
          rw [ZMod.val_zero, hval1_p, pow_zero, pow_one, one_mul]
        apply Prod.ext
        · apply Units.ext
          change (ofTriple (a₁, b₁, u) x).fst = a₁.val
          rw [hx_img]
        · apply Prod.ext
          · change (ofTriple (a₁, b₁, u) x).snd = b₁
            rw [hx_img]
          · change ((((ofTriple (a₁, b₁, u) y).fst.val / p ^ (n - 2) : ℕ)) : ZMod p) = u
            rw [hy_img]
            have hlt : u.val * p ^ (n - 2) < p ^ (n - 1) := by
              rw [← hmul_p]
              exact Nat.mul_lt_mul_of_pos_right u.val_lt (pow_pos hp.pos _)
            change ((((u.val : ZMod (p ^ (n - 1))) *
              ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))).val / p ^ (n - 2) : ℕ) : ZMod p) = u
            rw [← Nat.cast_mul, ZMod.val_natCast_of_lt hlt,
              Nat.mul_div_cancel _ (pow_pos hp.pos (n - 2)), ZMod.natCast_zmod_val] }
  rw [Nat.card_congr eAut, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
    ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega : 0 < n - 1)]
  simp only [ZMod.card]
  have hpow : p ^ (n - 1 - 1) * (p - 1) * (p * p) = p ^ n * (p - 1) := by
    have h1 : p ^ (n - 1 - 1) * (p * p) = p ^ n := by
      have : n - 1 - 1 + 2 = n := by omega
      calc p ^ (n - 1 - 1) * (p * p) = p ^ (n - 1 - 1) * p ^ 2 := by ring
        _ = p ^ (n - 1 - 1 + 2) := by rw [← pow_add]
        _ = p ^ n := by rw [this]
    calc p ^ (n - 1 - 1) * (p - 1) * (p * p) = (p ^ (n - 1 - 1) * (p * p)) * (p - 1) := by ring
      _ = p ^ n * (p - 1) := by rw [h1]
  exact hpow

theorem gaussFun_modularPGroup {p n : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (h2 : p = 2 → 4 ≤ n) :
    gaussFun (ModularPGroup p n) =
      2 * (p : ℚ) - 1 - ((p : ℚ) - 1) / (p : ℚ) ^ (n - 1) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero (n - 1) hp.ne_zero⟩
  have : NeZero (p ^ (n - 2)) := ⟨pow_ne_zero (n - 2) hp.ne_zero⟩
  have hmul_p : p ^ (n - 2) * p = p ^ (n - 1) := pow_pred_pred_mul (by omega)
  let G := ModularPGroup p n
  let A : Subgroup G :=
    { carrier := {g : G | p ∣ g.fst.val}
      one_mem' := by change p ∣ (0 : ZMod (p ^ (n - 1))).val; simp
      mul_mem' := by
        intro g₁ g₂ h₁ h₂
        change p ∣ (g₁.fst + g₂.fst * modTwist p n g₁.snd).val
        let proj : ZMod (p ^ (n - 1)) →+* ZMod p :=
          ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
        have hiff : ∀ z : ZMod (p ^ (n - 1)), p ∣ z.val ↔ proj z = 0 := by
          intro z
          rw [← ZMod.natCast_eq_zero_iff, ← map_natCast proj, ZMod.natCast_zmod_val]
        rw [hiff, map_add, map_mul, (hiff g₁.fst).mp h₁, (hiff g₂.fst).mp h₂, zero_mul, add_zero]
      inv_mem' := by
        intro g hg
        change p ∣ (-(g.fst * modTwist p n (-g.snd))).val
        let proj : ZMod (p ^ (n - 1)) →+* ZMod p :=
          ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
        have hiff : ∀ z : ZMod (p ^ (n - 1)), p ∣ z.val ↔ proj z = 0 := by
          intro z
          rw [← ZMod.natCast_eq_zero_iff, ← map_natCast proj, ZMod.natCast_zmod_val]
        rw [hiff, map_neg, map_mul, (hiff g.fst).mp hg, zero_mul, neg_zero] }
  let eA : (Multiplicative (ZMod (p ^ (n - 2))) × Multiplicative (ZMod p)) ≃* A :=
    { toFun := fun q =>
        ⟨⟨(((Multiplicative.toAdd q.1).val * p : ℕ) : ZMod (p ^ (n - 1))),
          Multiplicative.toAdd q.2⟩, by
          change p ∣ (((Multiplicative.toAdd q.1).val * p : ℕ) : ZMod (p ^ (n - 1))).val
          have hlt : (Multiplicative.toAdd q.1).val * p < p ^ (n - 1) := by
            rw [← hmul_p]
            exact Nat.mul_lt_mul_of_pos_right (Multiplicative.toAdd q.1).val_lt hp.pos
          rw [ZMod.val_natCast_of_lt hlt]
          exact dvd_mul_left p _⟩
      invFun := fun g =>
        (Multiplicative.ofAdd (((g.1.fst.val / p : ℕ)) : ZMod (p ^ (n - 2))),
         Multiplicative.ofAdd g.1.snd)
      left_inv := fun ⟨x, y⟩ => by
        have hlt : (Multiplicative.toAdd x).val * p < p ^ (n - 1) := by
          rw [← hmul_p]
          exact Nat.mul_lt_mul_of_pos_right (Multiplicative.toAdd x).val_lt hp.pos
        apply Prod.ext
        · apply Multiplicative.toAdd.injective
          simp only [toAdd_ofAdd, ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hp.pos,
            ZMod.natCast_zmod_val]
        · rfl
      right_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext
        apply ModularPGroup.ext
        · have hlt : g.fst.val / p < p ^ (n - 2) := by
            rw [Nat.div_lt_iff_lt_mul hp.pos, hmul_p]
            exact g.fst.val_lt
          change (((((g.fst.val / p : ℕ) : ZMod (p ^ (n - 2))).val * p : ℕ)) :
            ZMod (p ^ (n - 1))) = g.fst
          rw [ZMod.val_natCast_of_lt hlt, Nat.div_mul_cancel hg, ZMod.natCast_zmod_val]
        · rfl
      map_mul' := fun q₁ q₂ => by
        apply Subtype.ext
        apply ModularPGroup.ext
        · change ((((Multiplicative.toAdd q₁.1 + Multiplicative.toAdd q₂.1).val * p : ℕ)) :
              ZMod (p ^ (n - 1))) =
            (((Multiplicative.toAdd q₁.1).val * p : ℕ) : ZMod (p ^ (n - 1))) +
            (((Multiplicative.toAdd q₂.1).val * p : ℕ) : ZMod (p ^ (n - 1))) *
              modTwist p n (Multiplicative.toAdd q₁.2)
          have htwist : (((Multiplicative.toAdd q₂.1).val * p : ℕ) : ZMod (p ^ (n - 1))) *
              modTwist p n (Multiplicative.toAdd q₁.2) =
              (((Multiplicative.toAdd q₂.1).val * p : ℕ) : ZMod (p ^ (n - 1))) := by
            simp only [modTwist, hn, hp.pos, and_self, ↓reduceIte]
            have hpp : ((p : ℕ) : ZMod (p ^ (n - 1))) *
                ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))) = 0 := by
              rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, mul_comm, hmul_p]
            calc (((Multiplicative.toAdd q₂.1).val * p : ℕ) : ZMod (p ^ (n - 1))) *
                (1 + ((Multiplicative.toAdd q₁.2).val : ZMod (p ^ (n - 1))) *
                  ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1))))
                = (((Multiplicative.toAdd q₂.1).val * p : ℕ) : ZMod (p ^ (n - 1))) +
                  ((Multiplicative.toAdd q₂.1).val : ZMod (p ^ (n - 1))) *
                    ((Multiplicative.toAdd q₁.2).val : ZMod (p ^ (n - 1))) *
                    (((p : ℕ) : ZMod (p ^ (n - 1))) * ((p ^ (n - 2) : ℕ) : ZMod (p ^ (n - 1)))) := by
                  push_cast; ring
              _ = _ := by rw [hpp, mul_zero, add_zero]
          rw [htwist, ← Nat.cast_add, ZMod.val_add, ZMod.natCast_eq_natCast_iff]
          have hdiv : ((Multiplicative.toAdd q₁.1).val + (Multiplicative.toAdd q₂.1).val) % p ^ (n - 2) +
              p ^ (n - 2) * (((Multiplicative.toAdd q₁.1).val + (Multiplicative.toAdd q₂.1).val) / p ^ (n - 2)) =
              (Multiplicative.toAdd q₁.1).val + (Multiplicative.toAdd q₂.1).val :=
            Nat.mod_add_div _ _
          rw [Nat.ModEq]
          calc
            (((Multiplicative.toAdd q₁.1).val + (Multiplicative.toAdd q₂.1).val) % p ^ (n - 2) * p) %
                p ^ (n - 1)
              = (((Multiplicative.toAdd q₁.1).val + (Multiplicative.toAdd q₂.1).val) % p ^ (n - 2) * p +
                  p ^ (n - 1) * (((Multiplicative.toAdd q₁.1).val + (Multiplicative.toAdd q₂.1).val) /
                    p ^ (n - 2))) % p ^ (n - 1) := by rw [Nat.add_mul_mod_self_left]
            _ = ((((Multiplicative.toAdd q₁.1).val + (Multiplicative.toAdd q₂.1).val) % p ^ (n - 2) +
                  p ^ (n - 2) * (((Multiplicative.toAdd q₁.1).val + (Multiplicative.toAdd q₂.1).val) /
                    p ^ (n - 2))) * p) % p ^ (n - 1) := by congr 1; rw [← hmul_p]; ring
            _ = (((Multiplicative.toAdd q₁.1).val + (Multiplicative.toAdd q₂.1).val) * p) %
                p ^ (n - 1) := by rw [hdiv]
            _ = ((Multiplicative.toAdd q₁.1).val * p + (Multiplicative.toAdd q₂.1).val * p) %
                p ^ (n - 1) := by rw [add_mul]
        · rfl }
  have hsubA : ∀ H : Subgroup G, H ≠ ⊤ → ¬ IsCyclic H → H ≤ A := by
    intro H hne hnc
    by_contra hnot
    rw [IsConcreteLE.not_le_iff_exists] at hnot
    obtain ⟨g, hgH, hgA⟩ := hnot
    have hord : orderOf g = p ^ (n - 1) :=
      (modularPGroup_orderOf_eq_pow_pred_iff hp hn h2 g).mpr hgA
    have hzle : Subgroup.zpowers g ≤ H := Subgroup.zpowers_le.mpr hgH
    have hH_dvd : Nat.card H ∣ p ^ n := by
      have := Subgroup.card_subgroup_dvd_card H
      rwa [Nat.card_eq_fintype_card (α := G), card_modularPGroup (by omega)] at this
    obtain ⟨m, hmn, hHm⟩ := (Nat.dvd_prime_pow hp).mp hH_dvd
    have hm_lt : m < n := by
      by_contra hge
      have hmeq : m = n := by omega
      apply hne
      refine Subgroup.eq_of_le_of_card_ge le_top ?_
      rw [Subgroup.card_top, Nat.card_eq_fintype_card (α := G), card_modularPGroup (by omega),
        hHm, hmeq]
    have hcard_ge : p ^ (n - 1) ≤ p ^ m := by
      rw [← hHm, ← hord, ← Nat.card_zpowers]
      exact Subgroup.card_le_of_le hzle
    have hmeq : m = n - 1 := by
      have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_ge
      omega
    have hHeq : Subgroup.zpowers g = H := by
      refine Subgroup.eq_of_le_of_card_ge hzle ?_
      rw [Nat.card_zpowers, hord, hHm, hmeq]
    exact hnc (hHeq ▸ (inferInstance : IsCyclic (Subgroup.zpowers g)))
  have htop_nc : ¬ IsCyclic (⊤ : Subgroup G) := by
    intro hcyc
    have hGcyc : IsCyclic G := (isCyclic_iff_of_mulEquiv (Subgroup.topEquiv (G := G))).mp hcyc
    exact not_commutative_modularPGroup hp hn inferInstance
  have hA_ne_top : A ≠ ⊤ := by
    intro htop
    have hcardA : Nat.card A = p ^ (n - 1) := by
      rw [← Nat.card_congr eA.toEquiv, Nat.card_eq_fintype_card, Fintype.card_prod,
        Fintype.card_multiplicative, Fintype.card_multiplicative, ZMod.card, ZMod.card, hmul_p]
    have hcardT : Nat.card A = p ^ n := by
      rw [htop, Subgroup.card_top, Nat.card_eq_fintype_card (α := G), card_modularPGroup (by omega)]
    rw [hcardA] at hcardT
    have := Nat.pow_right_injective hp.two_le hcardT
    omega
  let : Fintype A := Fintype.ofFinite A
  have hnc_split : noncyclicGaussSum G = noncyclicGaussSum A + Nat.card (MulAut G) := by
    unfold noncyclicGaussSum
    let S_G := open Classical in Finset.univ.filter (fun H : Subgroup G => ¬ IsCyclic H)
    let S_A := open Classical in Finset.univ.filter (fun K : Subgroup A => ¬ IsCyclic K)
    have htop_mem : (⊤ : Subgroup G) ∈ S_G := by
      simp only [S_G, Finset.mem_filter]; exact ⟨Finset.mem_univ _, htop_nc⟩
    have hsplit : ∑ H ∈ S_G, Nat.card (MulAut H) =
        ∑ H ∈ S_G.erase ⊤, Nat.card (MulAut H) + Nat.card (MulAut (⊤ : Subgroup G)) := by
      rw [← Finset.add_sum_erase S_G (fun H : Subgroup G => Nat.card (MulAut H)) htop_mem, add_comm]
    have htop_aut : Nat.card (MulAut (⊤ : Subgroup G)) = Nat.card (MulAut G) :=
      card_mulAut_congr Subgroup.topEquiv
    have hbij : ∑ H ∈ S_G.erase ⊤, Nat.card (MulAut H) = ∑ K ∈ S_A, Nat.card (MulAut K) := by
      refine Finset.sum_bij (fun H _ => H.subgroupOf A) ?_ ?_ ?_ ?_
      · intro H hH
        simp only [S_G, S_A, Finset.mem_erase, Finset.mem_filter] at hH ⊢
        refine ⟨Finset.mem_univ _, fun hcyc => hH.2.2 ?_⟩
        have hle := hsubA H hH.1 hH.2.2
        exact (isCyclic_iff_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hle)).mp hcyc
      · intro H₁ hH₁ H₂ hH₂ heq
        simp only [S_G, Finset.mem_erase, Finset.mem_filter] at hH₁ hH₂
        have hle₁ := hsubA H₁ hH₁.1 hH₁.2.2
        have hle₂ := hsubA H₂ hH₂.1 hH₂.2.2
        ext g
        constructor
        · intro hg
          have hmem : (⟨g, hle₁ hg⟩ : A) ∈ H₁.subgroupOf A := hg
          rw [heq] at hmem
          exact hmem
        · intro hg
          have hmem : (⟨g, hle₂ hg⟩ : A) ∈ H₂.subgroupOf A := hg
          rw [← heq] at hmem
          exact hmem
      · intro K hK
        simp only [S_A, Finset.mem_filter] at hK
        refine ⟨K.map A.subtype, ?_, ?_⟩
        · simp only [S_G, Finset.mem_erase, Finset.mem_filter]
          have hle : K.map A.subtype ≤ A := by
            rintro g ⟨a, _, rfl⟩; exact a.2
          refine ⟨fun htop => hA_ne_top (top_unique (htop ▸ hle)), Finset.mem_univ _,
            fun hcyc => hK.2 ?_⟩
          exact (isCyclic_iff_of_mulEquiv (Subgroup.equivMapOfInjective K A.subtype
            Subtype.val_injective)).mpr hcyc
        · ext a
          simp [Subgroup.mem_subgroupOf]
      · intro H hH
        simp only [S_G, Finset.mem_erase, Finset.mem_filter] at hH
        have hle := hsubA H hH.1 hH.2.2
        exact card_mulAut_congr (Subgroup.subgroupOfEquivOfLe hle).symm
    change ∑ H ∈ S_G, Nat.card (MulAut H) = ∑ K ∈ S_A, Nat.card (MulAut K) + Nat.card (MulAut G)
    rw [hsplit, htop_aut, hbij]
  have hncA : noncyclicGaussSum A = (p ^ (n - 1) - 1) * (p ^ 2 - p) := by
    rw [← noncyclicGaussSum_congr eA, noncyclicGaussSum_zmod_pow_mul_zmod (p := p) (by omega)]
    have : n - 2 + 1 = n - 1 := by omega
    rw [this]
  rw [gaussFun_eq_one_add, hnc_split, hncA, card_mulAut_modularPGroup hp hn h2,
    card_modularPGroup (by omega)]
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
  have h1_le : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ hp.pos
  have hp_le : p ≤ p ^ 2 := by nlinarith [hp.two_le]
  have hp1_le : 1 ≤ p := hp.one_le
  have hpn_eq : (p : ℚ) ^ n = (p : ℚ) ^ (n - 1) * (p : ℚ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1_le, Nat.cast_sub hp_le,
    Nat.cast_sub hp1_le]
  push_cast
  rw [hpn_eq]
  field_simp [hp_ne]
  ring

theorem gaussFun_modularTwoGroup {n : ℕ} (hn : 4 ≤ n) :
    gaussFun (ModularPGroup 2 n) = 3 - 1 / (2 : ℚ) ^ (n - 1) := by
  have h := gaussFun_modularPGroup (p := 2) (by omega) (fun _ => hn)
  norm_num [one_div] at h ⊢
  exact h

/-! ### Dihedral `2`-Groups `D_{2^n}` (`DihedralGroup (2^(n-1))`) -/

theorem card_mulAut_dihedral_two_pow {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (MulAut (DihedralGroup (2 ^ (n - 1)))) = 2 ^ (2 * n - 3) := by
  let m := 2 ^ (n - 1)
  have hm_ge4 : 4 ≤ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have : NeZero m := ⟨by omega⟩
  have hm_pos : 0 < m := by omega
  let toPair : MulAut (DihedralGroup m) → (ZMod m)ˣ × ZMod m := fun φ =>
    let u : ZMod m :=
      match φ (DihedralGroup.r 1) with
      | DihedralGroup.r a => a
      | DihedralGroup.sr _ => 0
    let v : ZMod m :=
      match φ (DihedralGroup.sr 0) with
      | DihedralGroup.r _ => 0
      | DihedralGroup.sr b => b
    have hφr : ∃ a : ZMod m, φ (DihedralGroup.r 1) = DihedralGroup.r a := by
      cases h : φ (DihedralGroup.r 1) with
      | r a => exact ⟨a, rfl⟩
      | sr b =>
        exfalso
        have hord : orderOf (φ (DihedralGroup.r 1)) = m := by
          rw [mulEquiv_orderOf φ, DihedralGroup.orderOf_r_one]
        rw [h, DihedralGroup.orderOf_sr] at hord
        omega
    have hu_eq : φ (DihedralGroup.r 1) = DihedralGroup.r u := by
      obtain ⟨a, ha⟩ := hφr
      dsimp only [u]
      rw [ha]
    have hu_unit : IsUnit u := by
      have hord : orderOf (DihedralGroup.r u) = m := by
        rw [← hu_eq, mulEquiv_orderOf φ, DihedralGroup.orderOf_r_one]
      rw [DihedralGroup.orderOf_r] at hord
      have hgcd : Nat.gcd m u.val = 1 := by
        have hdvd : Nat.gcd m u.val ∣ m := Nat.gcd_dvd_left m u.val
        have hmul := Nat.div_mul_cancel hdvd
        rw [hord] at hmul
        exact Nat.eq_of_mul_eq_mul_left hm_pos (by simpa using hmul)
      rw [← ZMod.natCast_zmod_val u, ZMod.isUnit_iff_coprime]
      exact Nat.coprime_comm.mp hgcd
    (hu_unit.unit, v)
  have hφr_eq : ∀ φ : MulAut (DihedralGroup m),
      φ (DihedralGroup.r 1) = DihedralGroup.r (toPair φ).1.val := by
    intro φ
    cases h : φ (DihedralGroup.r 1) with
    | r a => simp [toPair, h]
    | sr b =>
      exfalso
      have hord : orderOf (φ (DihedralGroup.r 1)) = m := by
        rw [mulEquiv_orderOf φ, DihedralGroup.orderOf_r_one]
      rw [h, DihedralGroup.orderOf_sr] at hord
      omega
  have hφsr_eq : ∀ φ : MulAut (DihedralGroup m),
      φ (DihedralGroup.sr 0) = DihedralGroup.sr (toPair φ).2 := by
    intro φ
    cases h : φ (DihedralGroup.sr 0) with
    | sr b => simp [toPair, h]
    | r b =>
      exfalso
      have hcomm : φ (DihedralGroup.r 1 * DihedralGroup.sr 0) =
          φ (DihedralGroup.sr 0 * DihedralGroup.r 1) := by
        rw [map_mul, map_mul, hφr_eq φ, h, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]
      have heq := φ.injective hcomm
      rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, zero_sub, zero_add] at heq
      have hneg : (-1 : ZMod m) = 1 := DihedralGroup.sr.inj heq
      have h20 : ((2 : ℕ) : ZMod m) = 0 := by
        have := congrArg (fun z : ZMod m => z + 1) hneg
        simpa [one_add_one_eq_two] using this.symm
      have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h20
      have := Nat.le_of_dvd (by decide) hdvd
      omega
  let ofPair : (ZMod m)ˣ × ZMod m → MulAut (DihedralGroup m) := fun ⟨u, v⟩ =>
    { toFun := fun g =>
        match g with
        | DihedralGroup.r i => DihedralGroup.r (u.val * i)
        | DihedralGroup.sr j => DihedralGroup.sr (u.val * j + v)
      invFun := fun g =>
        match g with
        | DihedralGroup.r i => DihedralGroup.r (u⁻¹.val * i)
        | DihedralGroup.sr j => DihedralGroup.sr (u⁻¹.val * (j - v))
      left_inv := fun g => by
        cases g with
        | r i => simp [← mul_assoc]
        | sr j => simp [← mul_assoc]
      right_inv := fun g => by
        cases g with
        | r i => simp [← mul_assoc]
        | sr j => simp [mul_sub, ← mul_assoc]
      map_mul' := fun g₁ g₂ => by
        cases g₁ <;> cases g₂ <;>
          simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
            DihedralGroup.sr_mul_sr] <;>
          congr 1 <;> ring }
  let eAut : MulAut (DihedralGroup m) ≃ (ZMod m)ˣ × ZMod m :=
    { toFun := toPair
      invFun := ofPair
      left_inv := fun φ => by
        ext g
        cases g with
        | r i =>
          have hri : DihedralGroup.r i = (DihedralGroup.r 1 : DihedralGroup m) ^ i.val := by
            rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
          rw [hri, map_pow, map_pow]
          have h1 : ofPair (toPair φ) (DihedralGroup.r 1) = φ (DihedralGroup.r 1) := by
            rw [hφr_eq φ]
            simp [ofPair]
          rw [h1]
        | sr j =>
          have hsrj : DihedralGroup.sr j =
              DihedralGroup.sr 0 * (DihedralGroup.r 1 : DihedralGroup m) ^ j.val := by
            rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val, DihedralGroup.sr_mul_r, zero_add]
          rw [hsrj, map_mul, map_pow, map_mul, map_pow]
          have h1 : ofPair (toPair φ) (DihedralGroup.r 1) = φ (DihedralGroup.r 1) := by
            rw [hφr_eq φ]; simp [ofPair]
          have h2 : ofPair (toPair φ) (DihedralGroup.sr 0) = φ (DihedralGroup.sr 0) := by
            rw [hφsr_eq φ]; simp [ofPair]
          rw [h1, h2]
      right_inv := fun ⟨u, v⟩ => by
        apply Prod.ext
        · apply Units.ext
          simp [toPair, ofPair]
        · simp [toPair, ofPair] }
  rw [Nat.card_congr eAut, Nat.card_eq_fintype_card, Fintype.card_prod,
    ZMod.card_units_eq_totient, ZMod.card,
    Nat.totient_prime_pow Nat.prime_two (by omega : 0 < n - 1)]
  have h1 : 2 ^ (n - 1 - 1) * (2 - 1) * 2 ^ (n - 1) = 2 ^ (2 * n - 3) := by
    have hexp : n - 1 - 1 + (n - 1) = 2 * n - 3 := by omega
    rw [show 2 - 1 = 1 from rfl, mul_one, ← pow_add, hexp]
  exact h1

theorem gaussFun_dihedral_two_pow_ge {n : ℕ} (hn : 3 ≤ n) :
    (7 : ℚ) / 2 ≤ gaussFun (DihedralGroup (2 ^ (n - 1))) := by
  let m := 2 ^ (n - 1)
  have hm_ge4 : 4 ≤ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have : NeZero m := ⟨by omega⟩
  let D := DihedralGroup m
  have hDcard : Fintype.card D = 2 ^ n := by
    rw [DihedralGroup.card]
    change 2 * 2 ^ (n - 1) = 2 ^ n
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hDnc : ¬ IsCyclic D := DihedralGroup.not_isCyclic (by omega)
  let half : ZMod m := ((2 ^ (n - 2) : ℕ) : ZMod m)
  have hhalf_add : half + half = 0 := by
    change ((2 ^ (n - 2) : ℕ) : ZMod m) + ((2 ^ (n - 2) : ℕ) : ZMod m) = 0
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff, ← two_mul]
    have h2m : 2 * 2 ^ (n - 2) = m := pow_mul_pred_pred (by omega)
    rw [h2m]
  have hhalf_ne : half ≠ 0 := by
    intro h0
    have hdvd : m ∣ 2 ^ (n - 2) := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
    omega
  have hhalf_neg : -half = half := (eq_neg_of_add_eq_zero_left hhalf_add).symm
  let z : D := DihedralGroup.r half
  have hz2 : z ^ 2 = 1 := by
    rw [sq, DihedralGroup.r_mul_r, hhalf_add, DihedralGroup.r_zero]
  have hz_ne1 : z ≠ 1 := fun h => hhalf_ne (DihedralGroup.r.inj h)
  have hz_comm : ∀ j : ZMod m, z * DihedralGroup.sr j = DihedralGroup.sr j * z := by
    intro j
    rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, sub_eq_add_neg, hhalf_neg]
  have hsr_ne1 : ∀ j : ZMod m, DihedralGroup.sr j ≠ 1 := fun j h => by cases h
  have hsr2 : ∀ j : ZMod m, (DihedralGroup.sr j) ^ 2 = 1 := fun j => by
    rw [sq, DihedralGroup.sr_mul_self]
  let V4 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  let mkV4 : Fin 3 × ZMod m → {f : V4 →* D // Function.Injective f} := fun ⟨tag, j⟩ =>
    match tag with
    | ⟨0, _⟩ => mkKleinFourHom z (DihedralGroup.sr j) hz2 (hsr2 j) (hz_comm j)
        hz_ne1 (hsr_ne1 j) (fun h => by dsimp only [z] at h; cases h)
    | ⟨1, _⟩ => mkKleinFourHom (DihedralGroup.sr j) z (hsr2 j) hz2 (hz_comm j).symm
        (hsr_ne1 j) hz_ne1 (fun h => by dsimp only [z] at h; cases h)
    | ⟨2, _⟩ => mkKleinFourHom (DihedralGroup.sr j) (DihedralGroup.sr (j + half))
        (hsr2 j) (hsr2 (j + half))
        (by rw [DihedralGroup.sr_mul_sr, DihedralGroup.sr_mul_sr]
            congr 1; rw [add_sub_cancel_left, sub_add_eq_sub_sub, sub_self, zero_sub, hhalf_neg])
        (hsr_ne1 j) (hsr_ne1 _)
        (fun h => hhalf_ne (by
          have h' := DihedralGroup.sr.inj h
          have := congrArg (fun a => a - j) h'
          simpa using this.symm))
  have hmkV4_inj : Function.Injective mkV4 := by
    intro ⟨t₁, j₁⟩ ⟨t₂, j₂⟩ h
    have hl := congrArg (fun f => f.1 (Multiplicative.ofAdd 1, 1)) h
    have hr := congrArg (fun f => f.1 (1, Multiplicative.ofAdd 1)) h
    have hfin3 : ∀ t : Fin 3, t = ⟨0, by decide⟩ ∨ t = ⟨1, by decide⟩ ∨ t = ⟨2, by decide⟩ := by
      decide
    rcases hfin3 t₁ with rfl | rfl | rfl <;> rcases hfin3 t₂ with rfl | rfl | rfl <;>
      dsimp only [mkV4] at hl hr <;>
      rw [mkKleinFourHom_apply_left, mkKleinFourHom_apply_left] at hl <;>
      rw [mkKleinFourHom_apply_right, mkKleinFourHom_apply_right] at hr <;>
      try dsimp only [z] at hl hr
    · exact Prod.ext rfl (DihedralGroup.sr.inj hr)
    · cases hl
    · cases hl
    · cases hl
    · exact Prod.ext rfl (DihedralGroup.sr.inj hl)
    · cases hr
    · cases hl
    · cases hr
    · exact Prod.ext rfl (DihedralGroup.sr.inj hl)
  have hV4_ge : 3 * m ≤ Nat.card {f : V4 →* D // Function.Injective f} := by
    have : Finite (V4 →* D) :=
      Finite.of_injective (fun f : V4 →* D => (f : V4 → D)) DFunLike.coe_injective
    have hle := Nat.card_le_card_of_injective mkV4 hmkV4_inj
    simpa [Nat.card_eq_fintype_card, ZMod.card] using hle
  let Fam : Bool → Type := fun b => if b then D else V4
  let : ∀ b : Bool, Group (Fam b) := fun b => by cases b <;> dsimp [Fam] <;> infer_instance
  let : ∀ b : Bool, Fintype (Fam b) := fun b => by cases b <;> dsimp [Fam] <;> infer_instance
  have hsum_le : ∑ b ∈ (Finset.univ : Finset Bool),
      Nat.card {f : Fam b →* D // Function.Injective f} ≤ noncyclicGaussSum D := by
    refine noncyclicGaussSum_ge_sum_inj Finset.univ Fam ?_ ?_
    · intro b _
      cases b
      · exact not_isCyclic_kleinFour
      · exact hDnc
    · intro b₁ _ b₂ _ hne ⟨e⟩
      have hcard := Fintype.card_congr e.toEquiv
      cases b₁ <;> cases b₂
      · exact hne rfl
      · simp only [Fam, Bool.false_eq_true, ↓reduceIte, hDcard] at hcard
        have hV4c : Fintype.card V4 = 4 := by decide
        rw [hV4c] at hcard
        have h8 : 8 ≤ 2 ^ n := by calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
        omega
      · simp only [Fam, Bool.false_eq_true, ↓reduceIte, hDcard] at hcard
        have hV4c : Fintype.card V4 = 4 := by decide
        rw [hV4c] at hcard
        have h8 : 8 ≤ 2 ^ n := by calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
        omega
      · exact hne rfl
  have hself_ge : 2 ^ (2 * n - 3) ≤ Nat.card {f : D →* D // Function.Injective f} := by
    rw [← card_mulAut_dihedral_two_pow hn]
    have : Finite (D →* D) :=
      Finite.of_injective (fun f : D →* D => (f : D → D)) DFunLike.coe_injective
    exact Nat.card_le_card_of_injective
      (fun φ : MulAut D => ⟨φ.toMonoidHom, φ.injective⟩)
      (fun φ₁ φ₂ h => MulEquiv.ext fun x => congrArg (fun f => f.1 x) h)
  have hnc_ge : 3 * m + 2 ^ (2 * n - 3) ≤ noncyclicGaussSum D := by
    have hbool : ∑ b ∈ (Finset.univ : Finset Bool),
        Nat.card {f : Fam b →* D // Function.Injective f} =
        Nat.card {f : V4 →* D // Function.Injective f} +
        Nat.card {f : D →* D // Function.Injective f} := by
      rw [Fintype.sum_bool, add_comm]
      rfl
    rw [hbool] at hsum_le
    omega
  have h2n_le : 2 ^ n ≤ 2 ^ (2 * n - 3) := Nat.pow_le_pow_right (by decide) (by omega)
  have h5_ge : 5 * 2 ^ (n - 1) ≤ noncyclicGaussSum D := by
    have h2n_eq : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  rw [gaussFun_eq_one_add, hDcard]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  rw [show (7 : ℚ) / 2 = 1 + 5 / 2 by norm_num]
  refine (add_le_add_iff_left (1 : ℚ)).mpr ?_
  push_cast
  rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hpos]
  have hq : (5 : ℚ) * (2 : ℚ) ^ (n - 1) ≤ (noncyclicGaussSum D : ℚ) := by exact_mod_cast h5_ge
  have h2n_q : (2 : ℚ) ^ n = 2 * (2 : ℚ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  nlinarith

/-! ### Generalized Quaternion `2`-Groups `Q_{2^n}` (`QuaternionGroup (2^(n-2))`) -/

theorem card_mulAut_quaternion_eight : Nat.card (MulAut (QuaternionGroup 2)) = 24 := by
  let Q := QuaternionGroup 2
  let P := {p : Q × Q // p.1 ^ 2 = p.2 ^ 2 ∧ p.1 ^ 2 ≠ 1 ∧ p.1 ^ 4 = 1 ∧ p.2 * p.1 = p.1⁻¹ * p.2}
  let toP : MulAut Q → P := fun φ =>
    ⟨(φ (QuaternionGroup.a 1), φ (QuaternionGroup.xa 0)), by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← map_pow, ← map_pow]; congr 1
      · intro h
        have h1 : (QuaternionGroup.a 1 : Q) ^ 2 = 1 :=
          φ.injective (by rw [map_pow, h, map_one])
        exact absurd h1 (by decide)
      · rw [← map_pow]; exact (by decide : (QuaternionGroup.a 1 : Q) ^ 4 = 1) ▸ map_one φ
      · rw [← map_mul, ← map_inv, ← map_mul]; congr 1⟩
  let ofP : P → MulAut Q := fun p =>
    let f := mkQ8Hom p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
    MulEquiv.ofBijective f.1 (Finite.injective_iff_bijective.mp f.2)
  let e : MulAut Q ≃ P :=
    { toFun := toP
      invFun := ofP
      left_inv := fun φ => by
        apply MulEquiv.ext
        intro g
        have h1 : ofP (toP φ) (QuaternionGroup.a 1) = φ (QuaternionGroup.a 1) :=
          mkQ8Hom_apply_a_one _ _ (toP φ).2.1 (toP φ).2.2.1 (toP φ).2.2.2.1 (toP φ).2.2.2.2
        have h2 : ofP (toP φ) (QuaternionGroup.xa 0) = φ (QuaternionGroup.xa 0) :=
          mkQ8Hom_apply_xa_zero _ _ (toP φ).2.1 (toP φ).2.2.1 (toP φ).2.2.2.1 (toP φ).2.2.2.2
        cases g with
        | a i =>
          have hai : QuaternionGroup.a i = (QuaternionGroup.a 1 : Q) ^ i.val := by
            rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]
          rw [hai, map_pow, map_pow, h1]
        | xa j =>
          have hxaj : QuaternionGroup.xa j =
              QuaternionGroup.xa 0 * (QuaternionGroup.a 1 : Q) ^ j.val := by
            rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val, QuaternionGroup.xa_mul_a, zero_add]
          rw [hxaj, map_mul, map_pow, map_mul, map_pow, h1, h2]
      right_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · exact mkQ8Hom_apply_a_one p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
        · exact mkQ8Hom_apply_xa_zero p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

theorem card_mulAut_quaternion_two_pow_ge_four {n : ℕ} (hn : 4 ≤ n) :
    Nat.card (MulAut (QuaternionGroup (2 ^ (n - 2)))) = 2 ^ (2 * n - 3) := by
  let k := 2 ^ (n - 2)
  have hk_ge4 : 4 ≤ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2k_eq : 2 * k = 2 ^ (n - 1) := pow_mul_pred_pred (by omega)
  have : NeZero k := ⟨by omega⟩
  have : NeZero (2 * k) := ⟨by omega⟩
  let Q := QuaternionGroup k
  let toPair : MulAut Q → (ZMod (2 * k))ˣ × ZMod (2 * k) := fun φ =>
    let u : ZMod (2 * k) :=
      match φ (QuaternionGroup.a 1) with
      | QuaternionGroup.a i => i
      | QuaternionGroup.xa _ => 0
    let v : ZMod (2 * k) :=
      match φ (QuaternionGroup.xa 0) with
      | QuaternionGroup.a _ => 0
      | QuaternionGroup.xa j => j
    have hφa : ∃ i : ZMod (2 * k), φ (QuaternionGroup.a 1) = QuaternionGroup.a i := by
      cases h : φ (QuaternionGroup.a 1) with
      | a i => exact ⟨i, rfl⟩
      | xa j =>
        exfalso
        have hord : orderOf (φ (QuaternionGroup.a 1)) = 2 * k := by
          rw [mulEquiv_orderOf φ, QuaternionGroup.orderOf_a_one]
        rw [h, QuaternionGroup.orderOf_xa] at hord
        omega
    have hu_eq : φ (QuaternionGroup.a 1) = QuaternionGroup.a u := by
      obtain ⟨i, hi⟩ := hφa
      dsimp only [u]; rw [hi]
    have hu_unit : IsUnit u := by
      have hord : orderOf (QuaternionGroup.a u) = 2 * k := by
        rw [← hu_eq, mulEquiv_orderOf φ, QuaternionGroup.orderOf_a_one]
      rw [QuaternionGroup.orderOf_a] at hord
      have hgcd : Nat.gcd (2 * k) u.val = 1 := by
        have hdvd : Nat.gcd (2 * k) u.val ∣ 2 * k := Nat.gcd_dvd_left _ _
        have hmul := Nat.div_mul_cancel hdvd
        rw [hord] at hmul
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * k) (by simpa using hmul)
      rw [← ZMod.natCast_zmod_val u, ZMod.isUnit_iff_coprime]
      exact Nat.coprime_comm.mp hgcd
    (hu_unit.unit, v)
  have hφa_eq : ∀ φ : MulAut Q,
      φ (QuaternionGroup.a 1) = QuaternionGroup.a (toPair φ).1.val := by
    intro φ
    cases h : φ (QuaternionGroup.a 1) with
    | a i => simp [toPair, h]
    | xa j =>
      exfalso
      have hord : orderOf (φ (QuaternionGroup.a 1)) = 2 * k := by
        rw [mulEquiv_orderOf φ, QuaternionGroup.orderOf_a_one]
      rw [h, QuaternionGroup.orderOf_xa] at hord
      omega
  have hφxa_eq : ∀ φ : MulAut Q,
      φ (QuaternionGroup.xa 0) = QuaternionGroup.xa (toPair φ).2 := by
    intro φ
    cases h : φ (QuaternionGroup.xa 0) with
    | xa j => simp [toPair, h]
    | a j =>
      exfalso
      have hcomm : φ (QuaternionGroup.a 1 * QuaternionGroup.xa 0) =
          φ (QuaternionGroup.xa 0 * QuaternionGroup.a 1) := by
        rw [map_mul, map_mul, hφa_eq φ, h, QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a,
          add_comm]
      have heq := φ.injective hcomm
      rw [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a, zero_sub, zero_add] at heq
      have hneg : (-1 : ZMod (2 * k)) = 1 := QuaternionGroup.xa.inj heq
      have h20 : ((2 : ℕ) : ZMod (2 * k)) = 0 := by
        have := congrArg (fun z : ZMod (2 * k) => z + 1) hneg
        simpa [one_add_one_eq_two] using this.symm
      have hdvd : 2 * k ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2 * k)).mp h20
      have := Nat.le_of_dvd (by decide) hdvd
      omega
  have hu_mul_k : ∀ u : (ZMod (2 * k))ˣ, u.val * (k : ZMod (2 * k)) = (k : ZMod (2 * k)) := by
    intro u
    have hcop : Nat.Coprime u.val.val (2 * k) := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact u.isUnit
    have hodd : ¬ 2 ∣ u.val.val := fun h2 => by
      have : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd h2 (dvd_mul_right 2 k)
      exact absurd this (by decide)
    have hdiv : u.val.val = 1 + 2 * (u.val.val / 2) := by
      have := Nat.mod_add_div u.val.val 2; omega
    rw [← ZMod.natCast_zmod_val u.val, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    rw [hdiv, add_mul, one_mul, show 2 * (u.val.val / 2) * k = (2 * k) * (u.val.val / 2) by ring,
      Nat.ModEq, Nat.add_mul_mod_self_left]
  let ofPair : (ZMod (2 * k))ˣ × ZMod (2 * k) → MulAut Q := fun ⟨u, v⟩ =>
    { toFun := fun g =>
        match g with
        | QuaternionGroup.a i => QuaternionGroup.a (u.val * i)
        | QuaternionGroup.xa j => QuaternionGroup.xa (u.val * j + v)
      invFun := fun g =>
        match g with
        | QuaternionGroup.a i => QuaternionGroup.a (u⁻¹.val * i)
        | QuaternionGroup.xa j => QuaternionGroup.xa (u⁻¹.val * (j - v))
      left_inv := fun g => by
        cases g with
        | a i => simp [← mul_assoc]
        | xa j => simp [← mul_assoc]
      right_inv := fun g => by
        cases g with
        | a i => simp [← mul_assoc]
        | xa j => simp [mul_sub, ← mul_assoc]
      map_mul' := fun g₁ g₂ => by
        cases g₁ with
        | a i =>
          cases g₂ with
          | a j =>
            rw [QuaternionGroup.a_mul_a]
            change QuaternionGroup.a (u.val * (i + j)) =
              QuaternionGroup.a (u.val * i) * QuaternionGroup.a (u.val * j)
            rw [QuaternionGroup.a_mul_a]; congr 1; ring
          | xa j =>
            rw [QuaternionGroup.a_mul_xa]
            change QuaternionGroup.xa (u.val * (j - i) + v) =
              QuaternionGroup.a (u.val * i) * QuaternionGroup.xa (u.val * j + v)
            rw [QuaternionGroup.a_mul_xa]; congr 1; ring
        | xa i =>
          cases g₂ with
          | a j =>
            rw [QuaternionGroup.xa_mul_a]
            change QuaternionGroup.xa (u.val * (i + j) + v) =
              QuaternionGroup.xa (u.val * i + v) * QuaternionGroup.a (u.val * j)
            rw [QuaternionGroup.xa_mul_a]; congr 1; ring
          | xa j =>
            rw [QuaternionGroup.xa_mul_xa]
            change QuaternionGroup.a (u.val * ((k : ZMod (2 * k)) + j - i)) =
              QuaternionGroup.xa (u.val * i + v) * QuaternionGroup.xa (u.val * j + v)
            rw [QuaternionGroup.xa_mul_xa]
            congr 1
            calc u.val * ((k : ZMod (2 * k)) + j - i)
                = u.val * (k : ZMod (2 * k)) + u.val * j - u.val * i := by ring
              _ = (k : ZMod (2 * k)) + (u.val * j + v) - (u.val * i + v) := by
                rw [hu_mul_k u]; ring }
  let eAut : MulAut Q ≃ (ZMod (2 * k))ˣ × ZMod (2 * k) :=
    { toFun := toPair
      invFun := ofPair
      left_inv := fun φ => by
        ext g
        cases g with
        | a i =>
          have hai : QuaternionGroup.a i = (QuaternionGroup.a 1 : Q) ^ i.val := by
            rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]
          rw [hai, map_pow, map_pow]
          have h1 : ofPair (toPair φ) (QuaternionGroup.a 1) = φ (QuaternionGroup.a 1) := by
            rw [hφa_eq φ]; simp [ofPair]
          rw [h1]
        | xa j =>
          have hxaj : QuaternionGroup.xa j =
              QuaternionGroup.xa 0 * (QuaternionGroup.a 1 : Q) ^ j.val := by
            rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val, QuaternionGroup.xa_mul_a, zero_add]
          rw [hxaj, map_mul, map_pow, map_mul, map_pow]
          have h1 : ofPair (toPair φ) (QuaternionGroup.a 1) = φ (QuaternionGroup.a 1) := by
            rw [hφa_eq φ]; simp [ofPair]
          have h2 : ofPair (toPair φ) (QuaternionGroup.xa 0) = φ (QuaternionGroup.xa 0) := by
            rw [hφxa_eq φ]; simp [ofPair]
          rw [h1, h2]
      right_inv := fun ⟨u, v⟩ => by
        apply Prod.ext
        · apply Units.ext
          simp [toPair, ofPair]
        · simp [toPair, ofPair] }
  rw [Nat.card_congr eAut, Nat.card_eq_fintype_card, Fintype.card_prod,
    ZMod.card_units_eq_totient, ZMod.card, h2k_eq,
    Nat.totient_prime_pow Nat.prime_two (by omega : 0 < n - 1)]
  have h1 : 2 ^ (n - 1 - 1) * (2 - 1) * 2 ^ (n - 1) = 2 ^ (2 * n - 3) := by
    have hexp : n - 1 - 1 + (n - 1) = 2 * n - 3 := by omega
    rw [show 2 - 1 = 1 from rfl, mul_one, ← pow_add, hexp]
  exact h1

theorem card_mulAut_quaternion_two_pow {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (MulAut (QuaternionGroup (2 ^ (n - 2)))) =
      if n = 3 then 24 else 2 ^ (2 * n - 3) := by
  split_ifs with h3
  · subst h3
    simpa using card_mulAut_quaternion_eight
  · exact card_mulAut_quaternion_two_pow_ge_four (by omega)

theorem gaussFun_quaternion_two_pow_ge {n : ℕ} (hn : 3 ≤ n) :
    (4 : ℚ) ≤ gaussFun (QuaternionGroup (2 ^ (n - 2))) := by
  let k := 2 ^ (n - 2)
  have hk_ge2 : 2 ≤ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have : NeZero k := ⟨by omega⟩
  have : NeZero (2 * k) := ⟨by omega⟩
  let Q := QuaternionGroup k
  have hQcard : Fintype.card Q = 4 * k := QuaternionGroup.card
  let q : ZMod (2 * k) := ((2 ^ (n - 3) : ℕ) : ZMod (2 * k))
  have h2q : q + q = (k : ZMod (2 * k)) := by
    dsimp only [q]
    rw [← Nat.cast_add]
    congr 1
    dsimp only [k]
    rw [← two_mul, ← pow_succ']
    congr 1
    omega
  have hk2 : (k : ZMod (2 * k)) + (k : ZMod (2 * k)) = 0 := by
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff, ← two_mul]
  have hk_ne0 : (k : ZMod (2 * k)) ≠ 0 := by
    intro h0
    have hdvd : 2 * k ∣ k := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  let z : Q := QuaternionGroup.a q
  let zinv : Q := QuaternionGroup.a (-q)
  have hz_sq : z ^ 2 = QuaternionGroup.a k := by
    rw [sq, QuaternionGroup.a_mul_a, h2q]
  have hzinv_sq : zinv ^ 2 = QuaternionGroup.a k := by
    rw [sq, QuaternionGroup.a_mul_a]
    congr 1
    linear_combination -h2q - hk2
  have hak_ne1 : (QuaternionGroup.a k : Q) ≠ 1 := fun h => hk_ne0 (QuaternionGroup.a.inj h)
  have hak_sq : (QuaternionGroup.a k : Q) ^ 2 = 1 := by
    rw [sq, QuaternionGroup.a_mul_a, hk2, QuaternionGroup.a_zero]
  have h4_of_sq : ∀ x : Q, x ^ 2 = QuaternionGroup.a k → x ^ 4 = 1 := fun x hx => by
    change x ^ (2 * 2) = 1
    rw [pow_mul, hx, hak_sq]
  have hq_ne_negq : q ≠ -q := fun h => by
    have h0 : q + q = 0 := by
      calc q + q = -q + q := by conv_lhs => arg 1; rw [h]
        _ = 0 := neg_add_cancel q
    rw [h2q] at h0
    exact hk_ne0 h0
  have hinv_xa : ∀ j : ZMod (2 * k), (QuaternionGroup.xa j : Q)⁻¹ =
      QuaternionGroup.xa (j + (k : ZMod (2 * k))) := by
    intro j
    apply inv_eq_of_mul_eq_one_right'
    rw [QuaternionGroup.xa_mul_xa]
    have hadd : (k : ZMod (2 * k)) + j - (j + (k : ZMod (2 * k))) = 0 := by ring
    rw [hadd, QuaternionGroup.a_zero]
  have hinv_z : z⁻¹ = zinv :=
    inv_eq_of_mul_eq_one_right' (by rw [QuaternionGroup.a_mul_a, neg_add_cancel, QuaternionGroup.a_zero])
  have hinv_zinv : zinv⁻¹ = z :=
    inv_eq_of_mul_eq_one_right' (by rw [QuaternionGroup.a_mul_a, add_neg_cancel, QuaternionGroup.a_zero])
  let mkQ : Fin 6 × ZMod (2 * k) → {f : QuaternionGroup 2 →* Q // Function.Injective f} :=
    fun ⟨tag, j⟩ =>
      match tag with
      | ⟨0, _⟩ => mkQ8Hom z (QuaternionGroup.xa j) (by rw [hz_sq, QuaternionGroup.xa_sq])
          (by rw [hz_sq]; exact hak_ne1) (h4_of_sq z hz_sq)
          (by rw [hinv_z, QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa]; congr 1; ring)
      | ⟨1, _⟩ => mkQ8Hom zinv (QuaternionGroup.xa j) (by rw [hzinv_sq, QuaternionGroup.xa_sq])
          (by rw [hzinv_sq]; exact hak_ne1) (h4_of_sq zinv hzinv_sq)
          (by rw [hinv_zinv, QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa]; congr 1; ring)
      | ⟨2, _⟩ => mkQ8Hom (QuaternionGroup.xa j) z (by rw [QuaternionGroup.xa_sq, hz_sq])
          (by rw [QuaternionGroup.xa_sq]; exact hak_ne1)
          (h4_of_sq _ (QuaternionGroup.xa_sq j))
          (by rw [hinv_xa, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]
              congr 1; linear_combination -h2q - hk2)
      | ⟨3, _⟩ => mkQ8Hom (QuaternionGroup.xa j) zinv (by rw [QuaternionGroup.xa_sq, hzinv_sq])
          (by rw [QuaternionGroup.xa_sq]; exact hak_ne1)
          (h4_of_sq _ (QuaternionGroup.xa_sq j))
          (by rw [hinv_xa, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]
              congr 1; linear_combination h2q)
      | ⟨4, _⟩ => mkQ8Hom (QuaternionGroup.xa j) (QuaternionGroup.xa (j + q))
          (by rw [QuaternionGroup.xa_sq, QuaternionGroup.xa_sq])
          (by rw [QuaternionGroup.xa_sq]; exact hak_ne1)
          (h4_of_sq _ (QuaternionGroup.xa_sq j))
          (by rw [hinv_xa, QuaternionGroup.xa_mul_xa, QuaternionGroup.xa_mul_xa]
              congr 1; linear_combination -h2q)
      | ⟨5, _⟩ => mkQ8Hom (QuaternionGroup.xa j) (QuaternionGroup.xa (j - q))
          (by rw [QuaternionGroup.xa_sq, QuaternionGroup.xa_sq])
          (by rw [QuaternionGroup.xa_sq]; exact hak_ne1)
          (h4_of_sq _ (QuaternionGroup.xa_sq j))
          (by rw [hinv_xa, QuaternionGroup.xa_mul_xa, QuaternionGroup.xa_mul_xa]
              congr 1; linear_combination hk2 + h2q)
  let pairOf : Fin 6 × ZMod (2 * k) → Q × Q := fun ⟨tag, j⟩ =>
    match tag with
    | ⟨0, _⟩ => (z, QuaternionGroup.xa j)
    | ⟨1, _⟩ => (zinv, QuaternionGroup.xa j)
    | ⟨2, _⟩ => (QuaternionGroup.xa j, z)
    | ⟨3, _⟩ => (QuaternionGroup.xa j, zinv)
    | ⟨4, _⟩ => (QuaternionGroup.xa j, QuaternionGroup.xa (j + q))
    | ⟨5, _⟩ => (QuaternionGroup.xa j, QuaternionGroup.xa (j - q))
  have hpair_eq : ∀ p : Fin 6 × ZMod (2 * k),
      ((mkQ p).1 (QuaternionGroup.a 1), (mkQ p).1 (QuaternionGroup.xa 0)) = pairOf p := by
    rintro ⟨tag, j⟩
    fin_cases tag <;>
      exact Prod.ext (mkQ8Hom_apply_a_one _ _ _ _ _ _) (mkQ8Hom_apply_xa_zero _ _ _ _ _ _)
  have hpair_inj : Function.Injective pairOf := by
    intro ⟨t₁, j₁⟩ ⟨t₂, j₂⟩ h
    have hl := congrArg Prod.fst h
    have hr := congrArg Prod.snd h
    fin_cases t₁ <;> fin_cases t₂ <;> dsimp only [pairOf, z, zinv] at hl hr
    · exact Prod.ext rfl (QuaternionGroup.xa.inj hr)
    · exact absurd (QuaternionGroup.a.inj hl) hq_ne_negq
    · cases hl
    · cases hl
    · cases hl
    · cases hl
    · exact absurd (QuaternionGroup.a.inj hl).symm hq_ne_negq
    · exact Prod.ext rfl (QuaternionGroup.xa.inj hr)
    · cases hl
    · cases hl
    · cases hl
    · cases hl
    · cases hl
    · cases hl
    · exact Prod.ext rfl (QuaternionGroup.xa.inj hl)
    · exact absurd (QuaternionGroup.a.inj hr) hq_ne_negq
    · cases hr
    · cases hr
    · cases hl
    · cases hl
    · exact absurd (QuaternionGroup.a.inj hr).symm hq_ne_negq
    · exact Prod.ext rfl (QuaternionGroup.xa.inj hl)
    · cases hr
    · cases hr
    · cases hl
    · cases hl
    · cases hr
    · cases hr
    · exact Prod.ext rfl (QuaternionGroup.xa.inj hl)
    · exfalso
      have hj := QuaternionGroup.xa.inj hl; subst hj
      have hq' := QuaternionGroup.xa.inj hr
      exact hq_ne_negq (by linear_combination hq')
    · cases hl
    · cases hl
    · cases hr
    · cases hr
    · exfalso
      have hj := QuaternionGroup.xa.inj hl; subst hj
      have hq' := QuaternionGroup.xa.inj hr
      exact hq_ne_negq (by linear_combination -hq')
    · exact Prod.ext rfl (QuaternionGroup.xa.inj hl)
  have hmkQ_inj : Function.Injective mkQ := by
    intro p₁ p₂ h
    apply hpair_inj
    rw [← hpair_eq p₁, ← hpair_eq p₂, h]
  have hQ8_ge : 12 * k ≤ noncyclicGaussSum Q := by
    have : Finite (QuaternionGroup 2 →* Q) :=
      Finite.of_injective (fun f : QuaternionGroup 2 →* Q => (f : QuaternionGroup 2 → Q))
        DFunLike.coe_injective
    have hle := Nat.card_le_card_of_injective mkQ hmkQ_inj
    have hcard_dom : Nat.card (Fin 6 × ZMod (2 * k)) = 12 * k := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, ZMod.card]
      ring
    rw [hcard_dom] at hle
    exact hle.trans (noncyclicGaussSum_ge_card_inj not_isCyclic_q8)
  rw [gaussFun_eq_one_add, hQcard]
  have hpos : (0 : ℚ) < (4 * k : ℚ) := by positivity
  rw [show (4 : ℚ) = 1 + 3 by norm_num]
  gcongr
  rw [le_div_iff₀ (by exact_mod_cast hpos)]
  have hq : (12 * k : ℚ) ≤ (noncyclicGaussSum Q : ℚ) := by exact_mod_cast hQ8_ge
  push_cast
  linarith

/-! ### Semidihedral `2`-Groups `SD_{2^n}` (`SemidihedralGroup n`) -/

@[simp] private theorem semidihedral_one_fst (n : ℕ) :
    (1 : SemidihedralGroup n).fst = 0 := rfl

@[simp] private theorem semidihedral_one_snd (n : ℕ) :
    (1 : SemidihedralGroup n).snd = 0 := rfl

@[simp] private theorem semidihedral_mul_fst {n : ℕ} (g₁ g₂ : SemidihedralGroup n) :
    (g₁ * g₂).fst = g₁.fst + g₂.fst * sdTwist n g₁.snd := rfl

@[simp] private theorem semidihedral_mul_snd {n : ℕ} (g₁ g₂ : SemidihedralGroup n) :
    (g₁ * g₂).snd = g₁.snd + g₂.snd := rfl

theorem card_semidihedral {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (SemidihedralGroup n) = 2 ^ n := by
  have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (by decide)⟩
  rw [Fintype.card_congr (semidihedralEquivProd n), Fintype.card_prod, ZMod.card, ZMod.card,
    ← pow_succ, Nat.sub_add_cancel hn]

theorem isPGroup_semidihedral {n : ℕ} (hn : 1 ≤ n) :
    IsPGroup 2 (SemidihedralGroup n) := by
  refine IsPGroup.of_card (n := n) ?_
  rw [Nat.card_eq_fintype_card, card_semidihedral hn]

theorem not_commutative_semidihedral {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsMulCommutative (SemidihedralGroup n) := by
  intro hcomm
  have h := congrArg SemidihedralGroup.fst
    (hcomm.is_comm.comm (⟨0, 1⟩ : SemidihedralGroup n) ⟨1, 0⟩)
  simp only [semidihedral_mul_fst, sdTwist, one_ne_zero, ↓reduceIte, hn, zero_add, one_mul,
    zero_mul, add_zero] at h
  have h20 : ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ (n - 1))) = 2 := by
    linear_combination h
  have hsub : ((2 ^ (n - 2) - 2 : ℕ) : ZMod (2 ^ (n - 1))) = 0 := by
    have hle : 2 ≤ 2 ^ (n - 2) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.cast_sub hle, h20]; norm_num
  have hdvd : 2 ^ (n - 1) ∣ 2 ^ (n - 2) - 2 := (ZMod.natCast_eq_zero_iff _ _).mp hsub
  have hpos : 0 < 2 ^ (n - 2) - 2 := by
    have h4 : 4 ≤ 2 ^ (n - 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hle := Nat.le_of_dvd hpos hdvd
  have hlt : 2 ^ (n - 2) < 2 ^ (n - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

theorem card_mulAut_semidihedral {n : ℕ} (hn : 4 ≤ n) :
    Nat.card (MulAut (SemidihedralGroup n)) = 2 ^ (2 * n - 4) := by
  let m := 2 ^ (n - 1)
  have hm_ge8 : 8 ≤ m := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2m : 2 * 2 ^ (n - 2) = m := pow_mul_pred_pred (by omega)
  have : NeZero m := ⟨by omega⟩
  have : NeZero (2 ^ (n - 2)) := ⟨pow_ne_zero (n - 2) (by decide)⟩
  let x : SemidihedralGroup n := ⟨1, 0⟩
  let y : SemidihedralGroup n := ⟨0, 1⟩
  have hx_pow : ∀ k : ℕ, x ^ k = ⟨(k : ZMod m), 0⟩ := by
    intro k
    induction k with
    | zero =>
      apply SemidihedralGroup.ext <;> simp
    | succ k ih =>
      rw [pow_succ, ih]
      apply SemidihedralGroup.ext
      · simp only [semidihedral_mul_fst, sdTwist_zero, mul_one, x]
        push_cast; ring
      · simp [x]
  have hx_ord : orderOf x = m := by
    rw [orderOf_eq_iff (by omega : 0 < m)]
    refine ⟨by rw [hx_pow, ZMod.natCast_self]; rfl, ?_⟩
    intro k hk hkpos hpow
    rw [hx_pow] at hpow
    have h0 : (k : ZMod m) = 0 := congrArg SemidihedralGroup.fst hpow
    have hdvd : m ∣ k := (ZMod.natCast_eq_zero_iff k m).mp h0
    have := Nat.le_of_dvd hkpos hdvd
    omega
  have hsnd1_sq : ∀ a : ZMod m, (⟨a, 1⟩ : SemidihedralGroup n) ^ 2 =
      ⟨a * ((2 ^ (n - 2) : ℕ) : ZMod m), 0⟩ := by
    intro a
    rw [sq]
    apply SemidihedralGroup.ext
    · simp only [semidihedral_mul_fst, sdTwist, one_ne_zero, ↓reduceIte, hn]
      ring
    · simp only [semidihedral_mul_snd]
      decide
  have hsnd1_pow4 : ∀ a : ZMod m, (⟨a, 1⟩ : SemidihedralGroup n) ^ 4 = 1 := by
    intro a
    change (⟨a, 1⟩ : SemidihedralGroup n) ^ (2 * 2) = 1
    rw [pow_mul, hsnd1_sq, sq]
    apply SemidihedralGroup.ext
    · simp only [semidihedral_mul_fst, semidihedral_one_fst, sdTwist_zero, mul_one]
      have h20 : (2 : ZMod m) * ((2 ^ (n - 2) : ℕ) : ZMod m) = 0 := by
        have hcast : (2 : ZMod m) * ((2 ^ (n - 2) : ℕ) : ZMod m) =
            ((2 * 2 ^ (n - 2) : ℕ) : ZMod m) := by push_cast; rfl
        rw [hcast, h2m, ZMod.natCast_self]
      calc a * ((2 ^ (n - 2) : ℕ) : ZMod m) + a * ((2 ^ (n - 2) : ℕ) : ZMod m)
          = a * ((2 : ZMod m) * ((2 ^ (n - 2) : ℕ) : ZMod m)) := by ring
        _ = 0 := by rw [h20, mul_zero]
    · simp
  have hsnd1_sq_eq_one_iff : ∀ a : ZMod m, (⟨a, 1⟩ : SemidihedralGroup n) ^ 2 = 1 ↔ 2 ∣ a.val := by
    intro a
    rw [hsnd1_sq, SemidihedralGroup.ext_iff]
    simp only [semidihedral_one_fst, semidihedral_one_snd, and_true]
    have hcast : a * ((2 ^ (n - 2) : ℕ) : ZMod m) = ((2 ^ (n - 2) * a.val : ℕ) : ZMod m) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]
    rw [hcast, ZMod.natCast_eq_zero_iff]
    have hmul : m = 2 ^ (n - 2) * 2 := by rw [mul_comm, h2m]
    exact ⟨fun hd => dvd_of_eq_mul_dvd' hmul hd (pow_pos (by decide) _),
      fun hd => dvd_of_eq_mul_dvd_right' hmul hd⟩
  have hφx_snd : ∀ φ : MulAut (SemidihedralGroup n), (φ x).snd = 0 := by
    intro φ
    by_contra hne
    have hsnd1 : (φ x).snd = 1 := by
      have hlt := (φ x).snd.val_lt
      have hne0 : (φ x).snd.val ≠ 0 := fun hv => hne ((ZMod.val_eq_zero _).mp hv)
      have hv1 : (φ x).snd.val = 1 := by omega
      rw [← ZMod.natCast_zmod_val (φ x).snd, hv1, Nat.cast_one]
    have hpow4 : (φ x) ^ 4 = 1 := by
      have heq : φ x = ⟨(φ x).fst, 1⟩ := SemidihedralGroup.ext rfl hsnd1
      rw [heq]; exact hsnd1_pow4 _
    have hord : orderOf (φ x) = m := by
      rw [mulEquiv_orderOf φ, hx_ord]
    have hdvd := orderOf_dvd_of_pow_eq_one hpow4
    rw [hord] at hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hφx_unit : ∀ φ : MulAut (SemidihedralGroup n), IsUnit (φ x).fst := by
    intro φ
    have hord : orderOf (φ x) = m := by
      rw [mulEquiv_orderOf φ, hx_ord]
    have hodd : ¬ 2 ∣ (φ x).fst.val := by
      intro hdvd
      have hpow : (φ x) ^ (2 ^ (n - 2)) = 1 := by
        have hxe : φ x = x ^ (φ x).fst.val := by
          rw [hx_pow, ZMod.natCast_zmod_val]
          exact SemidihedralGroup.ext rfl (hφx_snd φ)
        rw [hxe, ← pow_mul, hx_pow]
        apply SemidihedralGroup.ext
        · change (((φ x).fst.val * 2 ^ (n - 2) : ℕ) : ZMod m) = 0
          rw [ZMod.natCast_eq_zero_iff]
          have hmul : m = 2 ^ (n - 2) * 2 := by rw [mul_comm, h2m]
          rw [mul_comm]
          exact dvd_of_eq_mul_dvd_right' hmul hdvd
        · rfl
      have hdv := orderOf_dvd_of_pow_eq_one hpow
      rw [hord] at hdv
      have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdv
      omega
    rw [← ZMod.natCast_zmod_val (φ x).fst, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right (n - 1) ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm)
  have hφy_snd : ∀ φ : MulAut (SemidihedralGroup n), (φ y).snd = 1 := by
    intro φ
    by_contra hne
    have hsnd0 : (φ y).snd = 0 := by
      have hlt := (φ y).snd.val_lt
      have hne1 : (φ y).snd.val ≠ 1 := fun hv =>
        hne (by rw [← ZMod.natCast_zmod_val (φ y).snd, hv, Nat.cast_one])
      exact (ZMod.val_eq_zero _).mp (by omega)
    have hcomm : φ (x * y) = φ (y * x) := by
      rw [map_mul, map_mul]
      apply SemidihedralGroup.ext
      · simp only [semidihedral_mul_fst, hφx_snd φ, hsnd0, sdTwist_zero]; ring
      · simp only [semidihedral_mul_snd]; ring
    have heq := congrArg SemidihedralGroup.fst (φ.injective hcomm)
    simp only [semidihedral_mul_fst, sdTwist, one_ne_zero, ↓reduceIte, hn, zero_add, zero_mul,
      add_zero, one_mul, x, y] at heq
    have h20 : ((2 ^ (n - 2) : ℕ) : ZMod m) = 2 := by linear_combination -heq
    have hsub : ((2 ^ (n - 2) - 2 : ℕ) : ZMod m) = 0 := by
      have hle : 2 ≤ 2 ^ (n - 2) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.cast_sub hle, h20]; norm_num
    have hdvd : m ∣ 2 ^ (n - 2) - 2 := (ZMod.natCast_eq_zero_iff _ _).mp hsub
    have hpos : 0 < 2 ^ (n - 2) - 2 := by
      have h4 : 4 ≤ 2 ^ (n - 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hle := Nat.le_of_dvd hpos hdvd
    have hlt : 2 ^ (n - 2) < m := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hφy_even : ∀ φ : MulAut (SemidihedralGroup n), 2 ∣ (φ y).fst.val := by
    intro φ
    have hy2 : y ^ 2 = 1 := by
      rw [hsnd1_sq_eq_one_iff]; simp
    have hφy2 : (φ y) ^ 2 = 1 := by rw [← map_pow, hy2, map_one]
    have heq : φ y = ⟨(φ y).fst, 1⟩ := SemidihedralGroup.ext rfl (hφy_snd φ)
    rw [heq] at hφy2
    exact (hsnd1_sq_eq_one_iff _).mp hφy2
  let toPair : MulAut (SemidihedralGroup n) → (ZMod m)ˣ × ZMod (2 ^ (n - 2)) := fun φ =>
    ((hφx_unit φ).unit, (((φ y).fst.val / 2 : ℕ) : ZMod (2 ^ (n - 2))))
  let ofPair : (ZMod m)ˣ × ZMod (2 ^ (n - 2)) → MulAut (SemidihedralGroup n) := fun ⟨u, w⟩ =>
    let v : ZMod m := ((2 * w.val : ℕ) : ZMod m)
    have hv_rel : v * (1 + sdTwist n 1) = 0 := by
      simp only [sdTwist, one_ne_zero, ↓reduceIte, hn]
      have h1 : 1 + (((2 ^ (n - 2) : ℕ) : ZMod m) - 1) = ((2 ^ (n - 2) : ℕ) : ZMod m) := by ring
      rw [h1]
      dsimp only [v]
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      have : 2 * w.val * 2 ^ (n - 2) = m * w.val := by rw [← h2m]; ring
      rw [this]
      exact dvd_mul_right m _
    let ψ : SemidihedralGroup n →* SemidihedralGroup n :=
      { toFun := fun g => ⟨u.val * g.fst + if g.snd = 0 then 0 else v, g.snd⟩
        map_one' := by
          apply SemidihedralGroup.ext <;> simp
        map_mul' := fun g₁ g₂ => by
          apply SemidihedralGroup.ext
          · simp only [semidihedral_mul_fst, semidihedral_mul_snd]
            have hval2 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            rcases hval2 g₁.snd with hb₁ | hb₁ <;> rcases hval2 g₂.snd with hb₂ | hb₂
            · simp only [hb₁, hb₂, add_zero, ↓reduceIte, sdTwist_zero, mul_one]; ring
            · simp only [hb₁, hb₂, zero_add, ↓reduceIte, one_ne_zero, sdTwist_zero, mul_one]; ring
            · simp only [hb₁, hb₂, add_zero, ↓reduceIte, one_ne_zero]; ring
            · simp only [hb₁, hb₂, h11, ↓reduceIte, one_ne_zero, add_zero]
              linear_combination -hv_rel
          · rfl }
    have hψ_inj : Function.Injective ψ := by
      intro g₁ g₂ h
      have hsnd : g₁.snd = g₂.snd := by simpa [ψ] using congrArg SemidihedralGroup.snd h
      have hfst : u.val * g₁.fst + (if g₁.snd = 0 then 0 else v) =
          u.val * g₂.fst + (if g₂.snd = 0 then 0 else v) := by
        simpa [ψ] using congrArg SemidihedralGroup.fst h
      rw [hsnd] at hfst
      have hmul : u.val * g₁.fst = u.val * g₂.fst := add_right_cancel hfst
      exact SemidihedralGroup.ext (u.isUnit.mul_left_cancel hmul) hsnd
    MulEquiv.ofBijective ψ (Finite.injective_iff_bijective.mp hψ_inj)
  let eAut : MulAut (SemidihedralGroup n) ≃ (ZMod m)ˣ × ZMod (2 ^ (n - 2)) :=
    { toFun := toPair
      invFun := ofPair
      left_inv := fun φ => by
        apply MulEquiv.ext
        intro g
        have hdecomp : g = x ^ g.fst.val * (if g.snd = 0 then 1 else y) := by
          rw [hx_pow, ZMod.natCast_zmod_val]
          by_cases h0 : g.snd = 0
          · simp only [h0, ↓reduceIte, mul_one]; exact SemidihedralGroup.ext rfl h0
          · have h1 : g.snd = 1 := by
              have hlt := g.snd.val_lt
              have hne0 : g.snd.val ≠ 0 := fun hv => h0 ((ZMod.val_eq_zero _).mp hv)
              rw [← ZMod.natCast_zmod_val g.snd, show g.snd.val = 1 by omega, Nat.cast_one]
            simp only [h0, ↓reduceIte]
            apply SemidihedralGroup.ext
            · simp [y, sdTwist_zero]
            · simp [y, h1]
        have h1 : ofPair (toPair φ) x = φ x := by
          apply SemidihedralGroup.ext
          · change (φ x).fst * 1 + (if (0 : ZMod 2) = 0 then 0 else _) = (φ x).fst
            simp
          · change (0 : ZMod 2) = (φ x).snd
            exact (hφx_snd φ).symm
        have h2 : ofPair (toPair φ) y = φ y := by
          apply SemidihedralGroup.ext
          · change (φ x).fst * 0 + (if (1 : ZMod 2) = 0 then 0 else _) = (φ y).fst
            simp only [mul_zero, zero_add, one_ne_zero, ↓reduceIte]
            have hlt : (φ y).fst.val / 2 < 2 ^ (n - 2) := by
              rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2), mul_comm, h2m]
              exact (φ y).fst.val_lt
            change ((2 * (((φ y).fst.val / 2 : ℕ) : ZMod (2 ^ (n - 2))).val : ℕ) : ZMod m) = _
            rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel' (hφy_even φ),
              ZMod.natCast_zmod_val]
          · change (1 : ZMod 2) = (φ y).snd
            exact (hφy_snd φ).symm
        rw [hdecomp, map_mul, map_pow, map_mul, map_pow, h1]
        split_ifs
        · rw [map_one, map_one]
        · rw [h2]
      right_inv := fun ⟨u, w⟩ => by
        apply Prod.ext
        · apply Units.ext
          change (ofPair (u, w) x).fst = u.val
          change u.val * 1 + (if (0 : ZMod 2) = 0 then 0 else _) = u.val
          simp
        · change ((((ofPair (u, w) y).fst.val / 2 : ℕ)) : ZMod (2 ^ (n - 2))) = w
          have hlt : 2 * w.val < m := by
            rw [← h2m]
            exact Nat.mul_lt_mul_of_pos_left w.val_lt (by decide)
          have hfst : (ofPair (u, w) y).fst = ((2 * w.val : ℕ) : ZMod m) := by
            change u.val * 0 + (if (1 : ZMod 2) = 0 then 0 else ((2 * w.val : ℕ) : ZMod m)) = _
            simp
          rw [hfst, ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ (by decide),
            ZMod.natCast_zmod_val] }
  rw [Nat.card_congr eAut, Nat.card_eq_fintype_card, Fintype.card_prod,
    ZMod.card_units_eq_totient, ZMod.card,
    Nat.totient_prime_pow Nat.prime_two (by omega : 0 < n - 1)]
  have hexp : n - 1 - 1 + (n - 2) = 2 * n - 4 := by omega
  rw [show 2 - 1 = 1 from rfl, mul_one, ← pow_add, hexp]

private theorem card_inj_kleinFour_semidihedral {n : ℕ} (hn : 4 ≤ n) :
    3 * 2 ^ (n - 2) ≤
      Nat.card {f : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →*
        SemidihedralGroup n // Function.Injective f} := by
  let m := 2 ^ (n - 1)
  have h2m : 2 * 2 ^ (n - 2) = m := pow_mul_pred_pred (by omega)
  have : NeZero m := ⟨pow_ne_zero (n - 1) (by decide)⟩
  have : NeZero (2 ^ (n - 2)) := ⟨pow_ne_zero (n - 2) (by decide)⟩
  let half : ZMod m := ((2 ^ (n - 2) : ℕ) : ZMod m)
  have h2half : half + half = 0 := by
    dsimp only [half]
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff, ← two_mul, h2m]
  have hhalf_ne0 : half ≠ 0 := by
    intro h0
    have hdvd : m ∣ 2 ^ (n - 2) := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
    omega
  have hhalf_neg : -half = half := (eq_neg_of_add_eq_zero_left h2half).symm
  have hsd1 : sdTwist n 1 = half - 1 := by simp [sdTwist, hn, half]
  let V4 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  let z : SemidihedralGroup n := ⟨half, 0⟩
  have hz2 : z ^ 2 = 1 := by
    rw [sq]
    apply SemidihedralGroup.ext
    · simp [z, sdTwist_zero, h2half]
    · simp [z]
  have hz_ne1 : z ≠ 1 := fun h => hhalf_ne0 (congrArg SemidihedralGroup.fst h)
  have heven_half : ∀ w : ZMod (2 ^ (n - 2)), ((2 * w.val : ℕ) : ZMod m) * half = 0 := by
    intro w
    dsimp only [half]
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    have : 2 * w.val * 2 ^ (n - 2) = m * w.val := by rw [← h2m]; ring
    rw [this]
    exact dvd_mul_right m _
  have hinv_even : ∀ w : ZMod (2 ^ (n - 2)),
      (⟨((2 * w.val : ℕ) : ZMod m), 1⟩ : SemidihedralGroup n) ^ 2 = 1 := by
    intro w
    rw [sq]
    apply SemidihedralGroup.ext
    · simp only [semidihedral_mul_fst, semidihedral_one_fst, hsd1]
      calc ((2 * w.val : ℕ) : ZMod m) + ((2 * w.val : ℕ) : ZMod m) * (half - 1)
          = ((2 * w.val : ℕ) : ZMod m) * half := by ring
        _ = 0 := heven_half w
    · simp only [semidihedral_mul_snd, semidihedral_one_snd]; decide
  have hinv_even_plus : ∀ w : ZMod (2 ^ (n - 2)),
      (⟨((2 * w.val : ℕ) : ZMod m) + half, 1⟩ : SemidihedralGroup n) ^ 2 = 1 := by
    intro w
    rw [sq]
    apply SemidihedralGroup.ext
    · simp only [semidihedral_mul_fst, semidihedral_one_fst, hsd1]
      have hhalf_sq : half * half = 0 := by
        dsimp only [half]; rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← pow_add]
        exact Nat.pow_dvd_pow 2 (by omega)
      calc (((2 * w.val : ℕ) : ZMod m) + half) +
          (((2 * w.val : ℕ) : ZMod m) + half) * (half - 1)
          = ((2 * w.val : ℕ) : ZMod m) * half + half * half := by ring
        _ = 0 := by rw [heven_half w, hhalf_sq, add_zero]
    · simp only [semidihedral_mul_snd, semidihedral_one_snd]; decide
  have hcomm_z : ∀ a : ZMod m,
      z * (⟨a, 1⟩ : SemidihedralGroup n) = (⟨a, 1⟩ : SemidihedralGroup n) * z := by
    intro a
    apply SemidihedralGroup.ext
    · simp only [semidihedral_mul_fst, sdTwist_zero, hsd1, z]
      have hhalf_sq : half * half = 0 := by
        dsimp only [half]; rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← pow_add]
        exact Nat.pow_dvd_pow 2 (by omega)
      calc half + a * 1 = a + half := by ring
        _ = a + (half * half - half) := by rw [hhalf_sq, zero_sub, hhalf_neg]
        _ = a + half * (half - 1) := by ring
    · simp only [semidihedral_mul_snd, z]; decide
  have hpair_comm : ∀ w : ZMod (2 ^ (n - 2)),
      (⟨((2 * w.val : ℕ) : ZMod m), 1⟩ : SemidihedralGroup n) *
        ⟨((2 * w.val : ℕ) : ZMod m) + half, 1⟩ =
      ⟨((2 * w.val : ℕ) : ZMod m) + half, 1⟩ * ⟨((2 * w.val : ℕ) : ZMod m), 1⟩ := by
    intro w
    apply SemidihedralGroup.ext
    · simp only [semidihedral_mul_fst, hsd1]
      have hhalf_sq : half * half = 0 := by
        dsimp only [half]; rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← pow_add]
        exact Nat.pow_dvd_pow 2 (by omega)
      linear_combination hhalf_sq - h2half
    · simp only [semidihedral_mul_snd]
  have heven_inj : Function.Injective (fun w : ZMod (2 ^ (n - 2)) => ((2 * w.val : ℕ) : ZMod m)) := by
    intro w₁ w₂ h
    have hlt₁ : 2 * w₁.val < m := by rw [← h2m]; exact Nat.mul_lt_mul_of_pos_left w₁.val_lt (by decide)
    have hlt₂ : 2 * w₂.val < m := by rw [← h2m]; exact Nat.mul_lt_mul_of_pos_left w₂.val_lt (by decide)
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hval)
  let mkV4 : Fin 3 × ZMod (2 ^ (n - 2)) →
      {f : V4 →* SemidihedralGroup n // Function.Injective f} := fun ⟨tag, w⟩ =>
    let ew : SemidihedralGroup n := ⟨((2 * w.val : ℕ) : ZMod m), 1⟩
    let ew' : SemidihedralGroup n := ⟨((2 * w.val : ℕ) : ZMod m) + half, 1⟩
    have hew_ne1 : ew ≠ 1 := fun h => one_ne_zero (congrArg SemidihedralGroup.snd h)
    have hew'_ne1 : ew' ≠ 1 := fun h => one_ne_zero (congrArg SemidihedralGroup.snd h)
    match tag with
    | ⟨0, _⟩ => mkKleinFourHom z ew hz2 (hinv_even w) (hcomm_z _) hz_ne1 hew_ne1
        (fun h => zero_ne_one (congrArg SemidihedralGroup.snd h))
    | ⟨1, _⟩ => mkKleinFourHom ew z (hinv_even w) hz2 (hcomm_z _).symm hew_ne1 hz_ne1
        (fun h => one_ne_zero (congrArg SemidihedralGroup.snd h))
    | ⟨2, _⟩ => mkKleinFourHom ew ew' (hinv_even w) (hinv_even_plus w) (hpair_comm w)
        hew_ne1 hew'_ne1 (fun h => hhalf_ne0 (by
          have h' := congrArg SemidihedralGroup.fst h
          linear_combination -h'))
  have hmkV4_inj : Function.Injective mkV4 := by
    intro ⟨t₁, w₁⟩ ⟨t₂, w₂⟩ h
    have hl := congrArg (fun f => f.1 (Multiplicative.ofAdd 1, 1)) h
    have hr := congrArg (fun f => f.1 (1, Multiplicative.ofAdd 1)) h
    have hfin3 : ∀ t : Fin 3, t = ⟨0, by decide⟩ ∨ t = ⟨1, by decide⟩ ∨ t = ⟨2, by decide⟩ := by
      decide
    rcases hfin3 t₁ with rfl | rfl | rfl <;> rcases hfin3 t₂ with rfl | rfl | rfl <;>
      dsimp only [mkV4] at hl hr <;>
      rw [mkKleinFourHom_apply_left, mkKleinFourHom_apply_left] at hl <;>
      rw [mkKleinFourHom_apply_right, mkKleinFourHom_apply_right] at hr
    · exact Prod.ext rfl (heven_inj (congrArg SemidihedralGroup.fst hr))
    · exact absurd (congrArg SemidihedralGroup.snd hl) zero_ne_one
    · exact absurd (congrArg SemidihedralGroup.snd hl) zero_ne_one
    · exact absurd (congrArg SemidihedralGroup.snd hl) one_ne_zero
    · exact Prod.ext rfl (heven_inj (congrArg SemidihedralGroup.fst hl))
    · exact absurd (congrArg SemidihedralGroup.snd hr) zero_ne_one
    · exact absurd (congrArg SemidihedralGroup.snd hl) one_ne_zero
    · exact absurd (congrArg SemidihedralGroup.snd hr) one_ne_zero
    · exact Prod.ext rfl (heven_inj (congrArg SemidihedralGroup.fst hl))
  have : Finite (V4 →* SemidihedralGroup n) :=
    Finite.of_injective (fun f : V4 →* SemidihedralGroup n => (f : V4 → SemidihedralGroup n))
      DFunLike.coe_injective
  have hle := Nat.card_le_card_of_injective mkV4 hmkV4_inj
  simpa [Nat.card_eq_fintype_card, ZMod.card] using hle

private theorem card_inj_q8_semidihedral {n : ℕ} (hn : 4 ≤ n) :
    6 * 2 ^ (n - 2) ≤
      Nat.card {f : QuaternionGroup 2 →* SemidihedralGroup n // Function.Injective f} := by
  let m := 2 ^ (n - 1)
  have h2m : 2 * 2 ^ (n - 2) = m := pow_mul_pred_pred (by omega)
  have : NeZero m := ⟨pow_ne_zero (n - 1) (by decide)⟩
  have : NeZero (2 ^ (n - 2)) := ⟨pow_ne_zero (n - 2) (by decide)⟩
  let half : ZMod m := ((2 ^ (n - 2) : ℕ) : ZMod m)
  let qtr : ZMod m := ((2 ^ (n - 3) : ℕ) : ZMod m)
  have h2qtr : qtr + qtr = half := by
    dsimp only [qtr, half]
    rw [← Nat.cast_add]
    congr 1
    rw [← two_mul, ← pow_succ']
    congr 1
    omega
  have h2half : half + half = 0 := by
    dsimp only [half]
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff, ← two_mul, h2m]
  have hhalf_ne0 : half ≠ 0 := by
    intro h0
    have hdvd : m ∣ 2 ^ (n - 2) := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
    omega
  have hqtr_half : qtr * half = 0 := by
    dsimp only [qtr, half]
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  have hqtr_ne_neg : qtr ≠ -qtr := fun h => by
    have h0 : qtr + qtr = 0 := by
      calc qtr + qtr = -qtr + qtr := by conv_lhs => arg 1; rw [h]
        _ = 0 := neg_add_cancel qtr
    rw [h2qtr] at h0
    exact hhalf_ne0 h0
  have hsd1 : sdTwist n 1 = half - 1 := by simp [sdTwist, hn, half]
  let z : SemidihedralGroup n := ⟨half, 0⟩
  have hz2 : z ^ 2 = 1 := by
    rw [sq]
    apply SemidihedralGroup.ext
    · simp [z, sdTwist_zero, h2half]
    · simp [z]
  have hz_ne1 : z ≠ 1 := fun h => hhalf_ne0 (congrArg SemidihedralGroup.fst h)
  have heven_half : ∀ w : ZMod (2 ^ (n - 2)), ((2 * w.val : ℕ) : ZMod m) * half = 0 := by
    intro w
    dsimp only [half]
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    have : 2 * w.val * 2 ^ (n - 2) = m * w.val := by rw [← h2m]; ring
    rw [this]
    exact dvd_mul_right m _
  have heven_inj : Function.Injective (fun w : ZMod (2 ^ (n - 2)) => ((2 * w.val : ℕ) : ZMod m)) := by
    intro w₁ w₂ h
    have hlt₁ : 2 * w₁.val < m := by rw [← h2m]; exact Nat.mul_lt_mul_of_pos_left w₁.val_lt (by decide)
    have hlt₂ : 2 * w₂.val < m := by rw [← h2m]; exact Nat.mul_lt_mul_of_pos_left w₂.val_lt (by decide)
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hval)
  let qEl : SemidihedralGroup n := ⟨qtr, 0⟩
  let qElInv : SemidihedralGroup n := ⟨-qtr, 0⟩
  have hqEl_sq : qEl ^ 2 = z := by
    rw [sq]; apply SemidihedralGroup.ext
    · simp [qEl, z, sdTwist_zero, h2qtr]
    · simp [qEl, z]
  have hqElInv_sq : qElInv ^ 2 = z := by
    rw [sq]; apply SemidihedralGroup.ext
    · simp only [semidihedral_mul_fst, sdTwist_zero, mul_one, qElInv, z]
      linear_combination -h2qtr - h2half
    · simp [qElInv, z]
  have hodd_sq : ∀ w : ZMod (2 ^ (n - 2)),
      (⟨((2 * w.val + 1 : ℕ) : ZMod m), 1⟩ : SemidihedralGroup n) ^ 2 = z := by
    intro w
    rw [sq]; apply SemidihedralGroup.ext
    · simp only [semidihedral_mul_fst, hsd1, Nat.cast_add, Nat.cast_one, z]
      calc ((2 * w.val : ℕ) : ZMod m) + 1 + (((2 * w.val : ℕ) : ZMod m) + 1) * (half - 1)
          = ((2 * w.val : ℕ) : ZMod m) * half + half := by ring
        _ = half := by rw [heven_half w, zero_add]
    · simp only [semidihedral_mul_snd, z]; decide
  have hodd_shift_sq : ∀ (w : ZMod (2 ^ (n - 2))) (s : ZMod m),
      s * half = 0 → (⟨((2 * w.val + 1 : ℕ) : ZMod m) + s, 1⟩ : SemidihedralGroup n) ^ 2 = z := by
    intro w s hs
    rw [sq]; apply SemidihedralGroup.ext
    · simp only [semidihedral_mul_fst, hsd1, Nat.cast_add, Nat.cast_one, z]
      calc ((2 * w.val : ℕ) : ZMod m) + 1 + s + (((2 * w.val : ℕ) : ZMod m) + 1 + s) * (half - 1)
          = ((2 * w.val : ℕ) : ZMod m) * half + s * half + half := by ring
        _ = half := by rw [heven_half w, hs, zero_add, zero_add]
    · simp only [semidihedral_mul_snd, z]; decide
  have h4_of_z : ∀ g : SemidihedralGroup n, g ^ 2 = z → g ^ 4 = 1 := fun g hg => by
    change g ^ (2 * 2) = 1
    rw [pow_mul, hg, hz2]
  have hinv_qEl : qEl⁻¹ = qElInv :=
    inv_eq_of_mul_eq_one_right' (by
      apply SemidihedralGroup.ext
      · simp [qEl, qElInv, sdTwist_zero]
      · simp [qEl, qElInv])
  have hinv_qElInv : qElInv⁻¹ = qEl :=
    inv_eq_of_mul_eq_one_right' (by
      apply SemidihedralGroup.ext
      · simp [qEl, qElInv, sdTwist_zero]
      · simp [qEl, qElInv])
  have hinv_odd : ∀ w : ZMod (2 ^ (n - 2)),
      (⟨((2 * w.val + 1 : ℕ) : ZMod m), 1⟩ : SemidihedralGroup n)⁻¹ =
      ⟨((2 * w.val + 1 : ℕ) : ZMod m) + half, 1⟩ := by
    intro w
    apply inv_eq_of_mul_eq_one_right'
    apply SemidihedralGroup.ext
    · simp only [semidihedral_mul_fst, semidihedral_one_fst, hsd1, Nat.cast_add, Nat.cast_one]
      linear_combination heven_half w + h2half
    · simp only [semidihedral_mul_snd, semidihedral_one_snd]; decide
  have hodd_inj : Function.Injective (fun w : ZMod (2 ^ (n - 2)) =>
      ((2 * w.val + 1 : ℕ) : ZMod m)) := by
    intro w₁ w₂ h
    dsimp only at h
    have h' : ((2 * w₁.val : ℕ) : ZMod m) = ((2 * w₂.val : ℕ) : ZMod m) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at h
      exact add_right_cancel h
    exact heven_inj h'
  let mkQ : Fin 6 × ZMod (2 ^ (n - 2)) →
      {f : QuaternionGroup 2 →* SemidihedralGroup n // Function.Injective f} :=
    fun ⟨tag, w⟩ =>
      let tw : SemidihedralGroup n := ⟨((2 * w.val + 1 : ℕ) : ZMod m), 1⟩
      let tw_p : SemidihedralGroup n := ⟨((2 * w.val + 1 : ℕ) : ZMod m) + qtr, 1⟩
      let tw_m : SemidihedralGroup n := ⟨((2 * w.val + 1 : ℕ) : ZMod m) - qtr, 1⟩
      have htw_sq : tw ^ 2 = z := hodd_sq w
      have htwp_sq : tw_p ^ 2 = z := hodd_shift_sq w qtr hqtr_half
      have htwm_sq : tw_m ^ 2 = z := by
        have htwm_eq : tw_m = ⟨((2 * w.val + 1 : ℕ) : ZMod m) + (-qtr), 1⟩ :=
          SemidihedralGroup.ext (sub_eq_add_neg _ _) rfl
        rw [htwm_eq]
        exact hodd_shift_sq w (-qtr) (by rw [neg_mul, hqtr_half, neg_zero])
      match tag with
      | ⟨0, _⟩ => mkQ8Hom qEl tw (by rw [hqEl_sq, htw_sq]) (by rw [hqEl_sq]; exact hz_ne1)
          (h4_of_z qEl hqEl_sq)
          (by rw [hinv_qEl]; apply SemidihedralGroup.ext
              · simp only [semidihedral_mul_fst, sdTwist_zero, hsd1, qEl, qElInv, tw]
                linear_combination hqtr_half
              · simp only [semidihedral_mul_snd, qEl, qElInv, tw]; decide)
      | ⟨1, _⟩ => mkQ8Hom qElInv tw (by rw [hqElInv_sq, htw_sq]) (by rw [hqElInv_sq]; exact hz_ne1)
          (h4_of_z qElInv hqElInv_sq)
          (by rw [hinv_qElInv]; apply SemidihedralGroup.ext
              · simp only [semidihedral_mul_fst, sdTwist_zero, hsd1, qEl, qElInv, tw]
                linear_combination -hqtr_half
              · simp only [semidihedral_mul_snd, qEl, qElInv, tw]; decide)
      | ⟨2, _⟩ => mkQ8Hom tw qEl (by rw [htw_sq, hqEl_sq]) (by rw [htw_sq]; exact hz_ne1)
          (h4_of_z tw htw_sq)
          (by rw [hinv_odd w]; apply SemidihedralGroup.ext
              · simp only [semidihedral_mul_fst, sdTwist_zero, hsd1, qEl, tw]
                linear_combination h2qtr - hqtr_half
              · simp only [semidihedral_mul_snd, qEl, tw]; decide)
      | ⟨3, _⟩ => mkQ8Hom tw qElInv (by rw [htw_sq, hqElInv_sq]) (by rw [htw_sq]; exact hz_ne1)
          (h4_of_z tw htw_sq)
          (by rw [hinv_odd w]; apply SemidihedralGroup.ext
              · simp only [semidihedral_mul_fst, sdTwist_zero, hsd1, qElInv, tw]
                linear_combination -h2qtr - h2half + hqtr_half
              · simp only [semidihedral_mul_snd, qElInv, tw]; decide)
      | ⟨4, _⟩ => mkQ8Hom tw tw_p (by rw [htw_sq, htwp_sq]) (by rw [htw_sq]; exact hz_ne1)
          (h4_of_z tw htw_sq)
          (by rw [hinv_odd w]; apply SemidihedralGroup.ext
              · simp only [semidihedral_mul_fst, hsd1, tw, tw_p]
                linear_combination h2qtr - hqtr_half
              · simp only [semidihedral_mul_snd, tw, tw_p])
      | ⟨5, _⟩ => mkQ8Hom tw tw_m (by rw [htw_sq, htwm_sq]) (by rw [htw_sq]; exact hz_ne1)
          (h4_of_z tw htw_sq)
          (by rw [hinv_odd w]; apply SemidihedralGroup.ext
              · simp only [semidihedral_mul_fst, hsd1, tw, tw_m]
                linear_combination -h2qtr - h2half + hqtr_half
              · simp only [semidihedral_mul_snd, tw, tw_m])
  let pairOf : Fin 6 × ZMod (2 ^ (n - 2)) → SemidihedralGroup n × SemidihedralGroup n :=
    fun ⟨tag, w⟩ =>
      let tw : SemidihedralGroup n := ⟨((2 * w.val + 1 : ℕ) : ZMod m), 1⟩
      match tag with
      | ⟨0, _⟩ => (qEl, tw)
      | ⟨1, _⟩ => (qElInv, tw)
      | ⟨2, _⟩ => (tw, qEl)
      | ⟨3, _⟩ => (tw, qElInv)
      | ⟨4, _⟩ => (tw, ⟨((2 * w.val + 1 : ℕ) : ZMod m) + qtr, 1⟩)
      | ⟨5, _⟩ => (tw, ⟨((2 * w.val + 1 : ℕ) : ZMod m) - qtr, 1⟩)
  have hpair_eq : ∀ p : Fin 6 × ZMod (2 ^ (n - 2)),
      ((mkQ p).1 (QuaternionGroup.a 1), (mkQ p).1 (QuaternionGroup.xa 0)) = pairOf p := by
    rintro ⟨tag, w⟩
    fin_cases tag <;>
      exact Prod.ext (mkQ8Hom_apply_a_one _ _ _ _ _ _) (mkQ8Hom_apply_xa_zero _ _ _ _ _ _)
  have hpair_inj : Function.Injective pairOf := by
    intro ⟨t₁, w₁⟩ ⟨t₂, w₂⟩ h
    have hl := congrArg Prod.fst h
    have hr := congrArg Prod.snd h
    fin_cases t₁ <;> fin_cases t₂ <;> dsimp only [pairOf, qEl, qElInv] at hl hr
    · exact Prod.ext rfl (hodd_inj (congrArg SemidihedralGroup.fst hr))
    · exact absurd (congrArg SemidihedralGroup.fst hl) hqtr_ne_neg
    · exact absurd (congrArg SemidihedralGroup.snd hl) zero_ne_one
    · exact absurd (congrArg SemidihedralGroup.snd hl) zero_ne_one
    · exact absurd (congrArg SemidihedralGroup.snd hl) zero_ne_one
    · exact absurd (congrArg SemidihedralGroup.snd hl) zero_ne_one
    · exact absurd (congrArg SemidihedralGroup.fst hl).symm hqtr_ne_neg
    · exact Prod.ext rfl (hodd_inj (congrArg SemidihedralGroup.fst hr))
    · exact absurd (congrArg SemidihedralGroup.snd hl) zero_ne_one
    · exact absurd (congrArg SemidihedralGroup.snd hl) zero_ne_one
    · exact absurd (congrArg SemidihedralGroup.snd hl) zero_ne_one
    · exact absurd (congrArg SemidihedralGroup.snd hl) zero_ne_one
    · exact absurd (congrArg SemidihedralGroup.snd hl) one_ne_zero
    · exact absurd (congrArg SemidihedralGroup.snd hl) one_ne_zero
    · exact Prod.ext rfl (hodd_inj (congrArg SemidihedralGroup.fst hl))
    · exact absurd (congrArg SemidihedralGroup.fst hr) hqtr_ne_neg
    · exact absurd (congrArg SemidihedralGroup.snd hr) zero_ne_one
    · exact absurd (congrArg SemidihedralGroup.snd hr) zero_ne_one
    · exact absurd (congrArg SemidihedralGroup.snd hl) one_ne_zero
    · exact absurd (congrArg SemidihedralGroup.snd hl) one_ne_zero
    · exact absurd (congrArg SemidihedralGroup.fst hr).symm hqtr_ne_neg
    · exact Prod.ext rfl (hodd_inj (congrArg SemidihedralGroup.fst hl))
    · exact absurd (congrArg SemidihedralGroup.snd hr) zero_ne_one
    · exact absurd (congrArg SemidihedralGroup.snd hr) zero_ne_one
    · exact absurd (congrArg SemidihedralGroup.snd hl) one_ne_zero
    · exact absurd (congrArg SemidihedralGroup.snd hl) one_ne_zero
    · exact absurd (congrArg SemidihedralGroup.snd hr) one_ne_zero
    · exact absurd (congrArg SemidihedralGroup.snd hr) one_ne_zero
    · exact Prod.ext rfl (hodd_inj (congrArg SemidihedralGroup.fst hl))
    · exfalso
      have hw := hodd_inj (congrArg SemidihedralGroup.fst hl); subst hw
      have hq' := congrArg SemidihedralGroup.fst hr
      exact hqtr_ne_neg (by linear_combination hq')
    · exact absurd (congrArg SemidihedralGroup.snd hl) one_ne_zero
    · exact absurd (congrArg SemidihedralGroup.snd hl) one_ne_zero
    · exact absurd (congrArg SemidihedralGroup.snd hr) one_ne_zero
    · exact absurd (congrArg SemidihedralGroup.snd hr) one_ne_zero
    · exfalso
      have hw := hodd_inj (congrArg SemidihedralGroup.fst hl); subst hw
      have hq' := congrArg SemidihedralGroup.fst hr
      exact hqtr_ne_neg (by linear_combination -hq')
    · exact Prod.ext rfl (hodd_inj (congrArg SemidihedralGroup.fst hl))
  have hmkQ_inj : Function.Injective mkQ := by
    intro p₁ p₂ h
    apply hpair_inj
    rw [← hpair_eq p₁, ← hpair_eq p₂, h]
  have : Finite (QuaternionGroup 2 →* SemidihedralGroup n) :=
    Finite.of_injective
      (fun f : QuaternionGroup 2 →* SemidihedralGroup n =>
        (f : QuaternionGroup 2 → SemidihedralGroup n))
      DFunLike.coe_injective
  have hle := Nat.card_le_card_of_injective mkQ hmkQ_inj
  simpa [Nat.card_eq_fintype_card, ZMod.card] using hle

theorem gaussFun_semidihedral_ge {n : ℕ} (hn : 4 ≤ n) :
    (17 : ℚ) / 4 ≤ gaussFun (SemidihedralGroup n) := by
  have hSDcard : Fintype.card (SemidihedralGroup n) = 2 ^ n := card_semidihedral (by omega)
  have hSDnc : ¬ IsCyclic (SemidihedralGroup n) := fun hc =>
    not_commutative_semidihedral hn inferInstance
  let V4 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  have hV4_ge : 3 * 2 ^ (n - 2) ≤
      Nat.card {f : V4 →* SemidihedralGroup n // Function.Injective f} :=
    card_inj_kleinFour_semidihedral hn
  have hQ8_ge : 6 * 2 ^ (n - 2) ≤
      Nat.card {f : QuaternionGroup 2 →* SemidihedralGroup n // Function.Injective f} :=
    card_inj_q8_semidihedral hn
  -- Combine V₄, Q₈, and SD_{2^n} itself (pairwise distinct orders 4 < 8 < 16 ≤ 2^n)
  let Fam : Fin 3 → Type := fun
    | ⟨0, _⟩ => V4
    | ⟨1, _⟩ => QuaternionGroup 2
    | ⟨2, _⟩ => SemidihedralGroup n
  let : ∀ i : Fin 3, Group (Fam i) := fun
    | ⟨0, _⟩ => inferInstanceAs (Group V4)
    | ⟨1, _⟩ => inferInstanceAs (Group (QuaternionGroup 2))
    | ⟨2, _⟩ => inferInstanceAs (Group (SemidihedralGroup n))
  let : ∀ i : Fin 3, Fintype (Fam i) := fun
    | ⟨0, _⟩ => inferInstanceAs (Fintype V4)
    | ⟨1, _⟩ => inferInstanceAs (Fintype (QuaternionGroup 2))
    | ⟨2, _⟩ => inferInstanceAs (Fintype (SemidihedralGroup n))
  have hsum_le : ∑ i ∈ (Finset.univ : Finset (Fin 3)),
      Nat.card {f : Fam i →* SemidihedralGroup n // Function.Injective f} ≤
      noncyclicGaussSum (SemidihedralGroup n) := by
    refine noncyclicGaussSum_ge_sum_inj Finset.univ Fam ?_ ?_
    · intro i _
      rcases i with ⟨_ | _ | _ | k, hk⟩
      · exact not_isCyclic_kleinFour
      · exact not_isCyclic_q8
      · exact hSDnc
      · omega
    · intro i _ j _ hne ⟨e⟩
      have hcard := Fintype.card_congr e.toEquiv
      have h16 : 16 ≤ 2 ^ n := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
      have hV4c : Fintype.card V4 = 4 := by decide
      have hQ8c : Fintype.card (QuaternionGroup 2) = 8 := by decide
      rcases i with ⟨_ | _ | _ | k₁, hk₁⟩ <;> rcases j with ⟨_ | _ | _ | k₂, hk₂⟩
      all_goals first
        | omega
        | (dsimp only [Fam] at hcard; rw [hV4c, hQ8c] at hcard; omega)
        | (dsimp only [Fam] at hcard; rw [hV4c, hSDcard] at hcard; omega)
        | (dsimp only [Fam] at hcard; rw [hQ8c, hSDcard] at hcard; omega)
  have hself_ge : 2 ^ (2 * n - 4) ≤
      Nat.card {f : SemidihedralGroup n →* SemidihedralGroup n // Function.Injective f} := by
    rw [← card_mulAut_semidihedral hn]
    have : Finite (SemidihedralGroup n →* SemidihedralGroup n) :=
      Finite.of_injective
        (fun f : SemidihedralGroup n →* SemidihedralGroup n =>
          (f : SemidihedralGroup n → SemidihedralGroup n))
        DFunLike.coe_injective
    exact Nat.card_le_card_of_injective
      (fun φ : MulAut (SemidihedralGroup n) => ⟨φ.toMonoidHom, φ.injective⟩)
      (fun φ₁ φ₂ h => MulEquiv.ext fun g => congrArg (fun f => f.1 g) h)
  have hnc_ge : 3 * 2 ^ (n - 2) + 6 * 2 ^ (n - 2) + 2 ^ (2 * n - 4) ≤
      noncyclicGaussSum (SemidihedralGroup n) := by
    have hfin3 : ∑ i ∈ (Finset.univ : Finset (Fin 3)),
        Nat.card {f : Fam i →* SemidihedralGroup n // Function.Injective f} =
        Nat.card {f : V4 →* SemidihedralGroup n // Function.Injective f} +
        Nat.card {f : QuaternionGroup 2 →* SemidihedralGroup n // Function.Injective f} +
        Nat.card {f : SemidihedralGroup n →* SemidihedralGroup n // Function.Injective f} := by
      rw [Fin.sum_univ_three]
    rw [hfin3] at hsum_le
    omega
  have h2n_le : 2 ^ n ≤ 2 ^ (2 * n - 4) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2n_eq : 2 ^ n = 4 * 2 ^ (n - 2) := by
    calc 2 ^ n = 2 ^ (2 + (n - 2)) := by rw [Nat.add_sub_of_le (by omega)]
      _ = 2 ^ 2 * 2 ^ (n - 2) := by rw [pow_add]
      _ = 4 * 2 ^ (n - 2) := by norm_num
  have h13_ge : 13 * 2 ^ (n - 2) ≤ noncyclicGaussSum (SemidihedralGroup n) := by omega
  rw [gaussFun_eq_one_add, hSDcard]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  rw [show (17 : ℚ) / 4 = 1 + 13 / 4 by norm_num]
  refine (add_le_add_iff_left (1 : ℚ)).mpr ?_
  push_cast
  rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 4) hpos]
  have hq : (13 : ℚ) * (2 : ℚ) ^ (n - 2) ≤ (noncyclicGaussSum (SemidihedralGroup n) : ℚ) := by
    exact_mod_cast h13_ge
  have h2n_q : (2 : ℚ) ^ n = 4 * (2 : ℚ) ^ (n - 2) := by exact_mod_cast h2n_eq
  nlinarith

end GaussGroupFunction
