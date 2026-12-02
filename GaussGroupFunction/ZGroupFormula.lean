module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import Mathlib.GroupTheory.Transfer
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import GaussGroupFunction.Defs

/-!
# Exact Gauss Function Formula and Classification for All-Sylow-Cyclic (Z-) Groups

Formalizes the Burnside–Hölder structure theorem for finite groups all of whose Sylow
subgroups are cyclic (Z-groups), the explicit split coprime metacyclic model
`CoprimeMetacyclic u v r` (`ℤ/uℤ ⋊_r ℤ/vℤ`), the exact closed-form formula for
`gaussFun (CoprimeMetacyclic u v r)` together with its prime-power singleton bound,
concrete witness evaluations, and the complete classification of Z-groups below `4`
(showing that no Z-group takes a value in `(2, 3) ∪ (3, 4)`).
-/

set_option autoImplicit false

@[expose] public section

namespace GaussGroupFunction

open scoped BigOperators

/-! ### Explicit split coprime metacyclic model `CoprimeMetacyclic u v r` -/

private theorem pow_mod_of_pow_eq_one {G : Type*} [Group G] {x : G} {m : ℕ}
    (hxm : x ^ m = 1) (k : ℕ) : x ^ (k % m) = x ^ k := by
  have hdiv : k = k % m + m * (k / m) := by
    have := Nat.mod_add_div k m
    omega
  conv_rhs => rw [hdiv, pow_add, pow_mul, hxm, one_pow, mul_one]

private theorem metacyclicTwist_nsmul (u v : ℕ) (r : (ZMod u)ˣ) (n : ℕ) (b : ZMod v) :
    metacyclicTwist u v r (n • b) = (metacyclicTwist u v r b) ^ n := by
  induction n with
  | zero => simp [metacyclicTwist_zero]
  | succ n ih => rw [succ_nsmul, metacyclicTwist_add, ih, pow_succ]

private theorem metacyclicTwist_neg (u v : ℕ) (r : (ZMod u)ˣ) (b : ZMod v) :
    metacyclicTwist u v r (-b) = (metacyclicTwist u v r b)⁻¹ := by
  apply mul_right_cancel (b := metacyclicTwist u v r b)
  rw [← metacyclicTwist_add, neg_add_cancel, metacyclicTwist_zero, inv_mul_cancel]

private theorem metacyclicTwist_eq {u v : ℕ} {r : (ZMod u)ˣ} (hr : r ^ v = 1) (hv : 0 < v)
    (b : ZMod v) : metacyclicTwist u v r b = r ^ b.val := by
  simp [metacyclicTwist, hr, hv]

private theorem metacyclicTwist_natCast {u v : ℕ} {r : (ZMod u)ˣ} (hr : r ^ v = 1) (hv : 0 < v)
    (k : ℕ) : metacyclicTwist u v r (k : ZMod v) = r ^ k := by
  have : NeZero v := ⟨hv.ne'⟩
  rw [metacyclicTwist_eq hr hv, ZMod.val_natCast, pow_mod_of_pow_eq_one hr]

private theorem metacyclicTwist_one {u v : ℕ} {r : (ZMod u)ˣ} (hr : r ^ v = 1) (hv : 0 < v) :
    metacyclicTwist u v r 1 = r := by
  simpa using metacyclicTwist_natCast hr hv 1

@[simp] private theorem coprimeMetacyclic_one_fst (u v : ℕ) (r : (ZMod u)ˣ) :
    (1 : CoprimeMetacyclic u v r).fst = 0 := rfl

@[simp] private theorem coprimeMetacyclic_one_snd (u v : ℕ) (r : (ZMod u)ˣ) :
    (1 : CoprimeMetacyclic u v r).snd = 0 := rfl

@[simp] private theorem coprimeMetacyclic_mul_fst {u v : ℕ} {r : (ZMod u)ˣ}
    (g₁ g₂ : CoprimeMetacyclic u v r) :
    (g₁ * g₂).fst = g₁.fst + (metacyclicTwist u v r g₁.snd : ZMod u) * g₂.fst := rfl

@[simp] private theorem coprimeMetacyclic_mul_snd {u v : ℕ} {r : (ZMod u)ˣ}
    (g₁ g₂ : CoprimeMetacyclic u v r) :
    (g₁ * g₂).snd = g₁.snd + g₂.snd := rfl

@[simp] private theorem coprimeMetacyclic_inv_fst {u v : ℕ} {r : (ZMod u)ˣ}
    (g : CoprimeMetacyclic u v r) :
    g⁻¹.fst = -((metacyclicTwist u v r (-g.snd) : ZMod u) * g.fst) := rfl

@[simp] private theorem coprimeMetacyclic_inv_snd {u v : ℕ} {r : (ZMod u)ˣ}
    (g : CoprimeMetacyclic u v r) :
    g⁻¹.snd = -g.snd := rfl

theorem card_coprimeMetacyclic {u v : ℕ} [NeZero u] [NeZero v] {r : (ZMod u)ˣ} :
    Fintype.card (CoprimeMetacyclic u v r) = u * v := by
  rw [Fintype.card_congr (coprimeMetacyclicEquivProd u v r), Fintype.card_prod, ZMod.card, ZMod.card]

@[simp] theorem zmodFiveUnitTwo_val : (zmodFiveUnitTwo : ZMod 5) = 2 := rfl

private theorem orderOf_zmodFiveUnitTwo : orderOf zmodFiveUnitTwo = 4 := by
  rw [orderOf_eq_iff (by decide : 0 < 4)]
  refine ⟨by decide, fun m hm hm0 => ?_⟩
  interval_cases m <;> decide

private theorem coprimeMetacyclic_mk_eq_mul {u v : ℕ} {r : (ZMod u)ˣ} (a : ZMod u) (b : ZMod v) :
    (⟨a, b⟩ : CoprimeMetacyclic u v r) = ⟨a, 0⟩ * ⟨0, b⟩ := by
  apply CoprimeMetacyclic.ext <;> simp

private theorem coprimeMetacyclic_pow {u v : ℕ} {r : (ZMod u)ˣ}
    (g : CoprimeMetacyclic u v r) (n : ℕ) :
    g ^ n = ⟨g.fst * ∑ i ∈ Finset.range n, (metacyclicTwist u v r g.snd : ZMod u) ^ i,
      n • g.snd⟩ := by
  induction n with
  | zero =>
    apply CoprimeMetacyclic.ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    apply CoprimeMetacyclic.ext
    · simp only [coprimeMetacyclic_mul_fst, Finset.sum_range_succ, metacyclicTwist_nsmul,
        Units.val_pow_eq_pow_val]
      ring
    · simp only [coprimeMetacyclic_mul_snd, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

private theorem coprimeMetacyclic_pow_fst_zero {u v : ℕ} {r : (ZMod u)ˣ} (a : ZMod u) (n : ℕ) :
    (⟨a, 0⟩ : CoprimeMetacyclic u v r) ^ n = ⟨n • a, 0⟩ := by
  rw [coprimeMetacyclic_pow]
  apply CoprimeMetacyclic.ext
  · simp [metacyclicTwist_zero, nsmul_eq_mul, mul_comm]
  · simp

private theorem coprimeMetacyclic_pow_snd_zero {u v : ℕ} {r : (ZMod u)ˣ} (b : ZMod v) (n : ℕ) :
    (⟨0, b⟩ : CoprimeMetacyclic u v r) ^ n = ⟨0, n • b⟩ := by
  rw [coprimeMetacyclic_pow]
  apply CoprimeMetacyclic.ext <;> simp

private theorem coprimeMetacyclic_conj_fst {u v : ℕ} {r : (ZMod u)ˣ}
    (x a : ZMod u) (b : ZMod v) :
    (⟨x, 0⟩ : CoprimeMetacyclic u v r) * ⟨a, b⟩ * ⟨x, 0⟩⁻¹ =
      ⟨a + (1 - (metacyclicTwist u v r b : ZMod u)) * x, b⟩ := by
  apply CoprimeMetacyclic.ext
  · simp only [coprimeMetacyclic_mul_fst, coprimeMetacyclic_mul_snd, coprimeMetacyclic_inv_fst,
      neg_zero, metacyclicTwist_zero, Units.val_one, one_mul, zero_add]
    ring
  · simp

private theorem coprimeMetacyclic_conj_snd {u v : ℕ} {r : (ZMod u)ˣ}
    (a : ZMod u) (b : ZMod v) :
    (⟨0, b⟩ : CoprimeMetacyclic u v r) * ⟨a, 0⟩ * ⟨0, b⟩⁻¹ =
      ⟨(metacyclicTwist u v r b : ZMod u) * a, 0⟩ := by
  apply CoprimeMetacyclic.ext
  · simp
  · simp

/-! ### Structural isomorphisms of `CoprimeMetacyclic` -/

/-- When `u = 1`, `CoprimeMetacyclic 1 v r` is isomorphic to `Multiplicative (ZMod v)`. -/
def coprimeMetacyclicOneLeftMulEquiv (v : ℕ) (r : (ZMod 1)ˣ) :
    CoprimeMetacyclic 1 v r ≃* Multiplicative (ZMod v) where
  toFun g := Multiplicative.ofAdd g.snd
  invFun y := ⟨0, Multiplicative.toAdd y⟩
  left_inv g := by
    apply CoprimeMetacyclic.ext
    · exact Subsingleton.elim _ _
    · rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Inverting the action parameter `r ↦ r⁻¹` produces an isomorphic metacyclic group. -/
def coprimeMetacyclicInvActionMulEquiv {u v : ℕ} {r : (ZMod u)ˣ} (hv : 0 < v) (hr : r ^ v = 1) :
    CoprimeMetacyclic u v r⁻¹ ≃* CoprimeMetacyclic u v r where
  toFun g := ⟨g.fst, -g.snd⟩
  invFun g := ⟨g.fst, -g.snd⟩
  left_inv g := by apply CoprimeMetacyclic.ext <;> simp
  right_inv g := by apply CoprimeMetacyclic.ext <;> simp
  map_mul' g₁ g₂ := by
    have hrinv : (r⁻¹) ^ v = 1 := by rw [inv_pow, hr, inv_one]
    have htw : metacyclicTwist u v r⁻¹ g₁.snd = metacyclicTwist u v r (-g₁.snd) := by
      rw [metacyclicTwist_neg, metacyclicTwist_eq hrinv hv, metacyclicTwist_eq hr hv, inv_pow]
    apply CoprimeMetacyclic.ext
    · simp only [coprimeMetacyclic_mul_fst, htw]
    · simp only [coprimeMetacyclic_mul_snd, neg_add]

/-- When `v = v₁ * m` with `Nat.Coprime v₁ m` and `r ^ v₁ = 1`, the coprime central factor
`Multiplicative (ZMod m)` splits off directly. -/
def coprimeMetacyclicSplitMulEquiv {u v₁ m : ℕ} {r : (ZMod u)ˣ}
    (hv₁ : 0 < v₁) (hm : 0 < m) (hcop : Nat.Coprime v₁ m) (hr : r ^ v₁ = 1) :
    CoprimeMetacyclic u (v₁ * m) r ≃*
      CoprimeMetacyclic u v₁ r × Multiplicative (ZMod m) := by
  have : NeZero v₁ := ⟨hv₁.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  have hvm : 0 < v₁ * m := Nat.mul_pos hv₁ hm
  have : NeZero (v₁ * m) := ⟨hvm.ne'⟩
  have hrvm : r ^ (v₁ * m) = 1 := by rw [pow_mul, hr, one_pow]
  let crt := ZMod.chineseRemainder hcop
  refine
    { toFun := fun g =>
        (⟨g.fst, (crt g.snd).1⟩, Multiplicative.ofAdd (crt g.snd).2)
      invFun := fun p =>
        ⟨p.1.fst, crt.symm (p.1.snd, Multiplicative.toAdd p.2)⟩
      left_inv := fun g => by
        apply CoprimeMetacyclic.ext
        · rfl
        · simp
      right_inv := fun ⟨⟨a, b₁⟩, b₂⟩ => by
        apply Prod.ext
        · apply CoprimeMetacyclic.ext
          · rfl
          · simp
        · simp
      map_mul' := fun g₁ g₂ => by
        have htw : metacyclicTwist u (v₁ * m) r g₁.snd =
            metacyclicTwist u v₁ r (crt g₁.snd).1 := by
          rw [metacyclicTwist_eq hrvm hvm, metacyclicTwist_eq hr hv₁]
          have hval : (crt g₁.snd).1.val = g₁.snd.val % v₁ := by
            have h1 : (crt g₁.snd).1 = ZMod.castHom (dvd_mul_right v₁ m) (ZMod v₁) g₁.snd := by
              simp [crt, ZMod.chineseRemainder]
            rw [h1]
            have h2 : g₁.snd = (g₁.snd.val : ZMod (v₁ * m)) := (ZMod.natCast_zmod_val g₁.snd).symm
            conv_lhs => rw [h2, map_natCast, ZMod.val_natCast]
          rw [hval, pow_mod_of_pow_eq_one hr]
        apply Prod.ext
        · apply CoprimeMetacyclic.ext
          · simp only [Prod.fst_mul, coprimeMetacyclic_mul_fst, htw]
          · simp only [Prod.fst_mul, coprimeMetacyclic_mul_snd, map_add, Prod.fst_add]
        · change Multiplicative.ofAdd (crt (g₁.snd + g₂.snd)).2 =
            Multiplicative.ofAdd (crt g₁.snd).2 * Multiplicative.ofAdd (crt g₂.snd).2
          rw [map_add, Prod.snd_add]
          rfl }

/-- When `d = d₀ * d₁` with `Nat.Coprime d₀ d₁` and `r ≡ 1 (mod d₀)`, the central factor
`Multiplicative (ZMod d₀)` splits off from `CoprimeMetacyclic (d₀ * d₁) e r`. -/
def coprimeMetacyclicFactorMulEquiv {d₀ d₁ e : ℕ} {r : (ZMod (d₀ * d₁))ˣ}
    (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (he : 0 < e) (hcop : Nat.Coprime d₀ d₁)
    (hre : r ^ e = 1) (hr0 : ZMod.unitsMap (dvd_mul_right d₀ d₁) r = 1) :
    CoprimeMetacyclic (d₀ * d₁) e r ≃*
      Multiplicative (ZMod d₀) ×
        CoprimeMetacyclic d₁ e (ZMod.unitsMap (dvd_mul_left d₁ d₀) r) := by
  have : NeZero d₀ := ⟨hd₀.ne'⟩
  have : NeZero d₁ := ⟨hd₁.ne'⟩
  have : NeZero (d₀ * d₁) := ⟨(Nat.mul_pos hd₀ hd₁).ne'⟩
  have : NeZero e := ⟨he.ne'⟩
  let r₁ : (ZMod d₁)ˣ := ZMod.unitsMap (dvd_mul_left d₁ d₀) r
  have hr₁e : r₁ ^ e = 1 := by
    rw [← map_pow, hre, map_one]
  let crt := ZMod.chineseRemainder hcop
  have hcrt0 : (crt (r : ZMod (d₀ * d₁))).1 = 1 := by
    have h1 := congrArg Units.val hr0
    simpa [ZMod.unitsMap_def, crt, ZMod.chineseRemainder] using h1
  have hcrt1 : (crt (r : ZMod (d₀ * d₁))).2 = (r₁ : ZMod d₁) := by
    simp [r₁, ZMod.unitsMap_def, crt, ZMod.chineseRemainder]
  refine
    { toFun := fun g =>
        (Multiplicative.ofAdd (crt g.fst).1, ⟨(crt g.fst).2, g.snd⟩)
      invFun := fun p =>
        ⟨crt.symm (Multiplicative.toAdd p.1, p.2.fst), p.2.snd⟩
      left_inv := fun g => by
        apply CoprimeMetacyclic.ext
        · simp
        · rfl
      right_inv := fun ⟨a₀, ⟨a₁, b⟩⟩ => by
        apply Prod.ext
        · simp
        · apply CoprimeMetacyclic.ext
          · simp
          · rfl
      map_mul' := fun g₁ g₂ => by
        apply Prod.ext
        · change Multiplicative.ofAdd
            (crt (g₁.fst + (metacyclicTwist (d₀ * d₁) e r g₁.snd : ZMod (d₀ * d₁)) * g₂.fst)).1 =
            Multiplicative.ofAdd (crt g₁.fst).1 * Multiplicative.ofAdd (crt g₂.fst).1
          rw [metacyclicTwist_eq hre he, Units.val_pow_eq_pow_val, map_add, map_mul, map_pow]
          simp only [Prod.fst_add, Prod.fst_mul, Prod.pow_fst, hcrt0, one_pow, one_mul]
          rfl
        · apply CoprimeMetacyclic.ext
          · change (crt (g₁.fst + (metacyclicTwist (d₀ * d₁) e r g₁.snd : ZMod (d₀ * d₁)) * g₂.fst)).2 =
              (crt g₁.fst).2 + (metacyclicTwist d₁ e r₁ g₁.snd : ZMod d₁) * (crt g₂.fst).2
            rw [metacyclicTwist_eq hre he, metacyclicTwist_eq hr₁e he,
              Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_add, map_mul, map_pow]
            simp only [Prod.snd_add, Prod.snd_mul, Prod.pow_snd, hcrt1]
          · rfl }

/-! ### Prime-power action arithmetic and automorphism counts -/

/-- Multiplicative order of `r` modulo `p` (returning `1` when `¬ p ∣ u`). -/
noncomputable def primeActionOrder (u : ℕ) (r : (ZMod u)ˣ) (p : ℕ) : ℕ :=
  if h : p ∣ u then orderOf (ZMod.unitsMap h r) else 1

/-- Prime divisors `p ∣ u` on which the order-`e` subgroup of `ℤ/vℤ` acts nontrivially. -/
noncomputable def activePrimes (u v : ℕ) (r : (ZMod u)ˣ) (e : ℕ) : Finset ℕ :=
  open Classical in
  u.primeFactors.filter (fun p => ¬ primeActionOrder u r p ∣ v / e)

/-- Action order `m_p(e) = m_p / gcd(m_p, v / e)` of `b ^ (v / e)` modulo `p`. -/
noncomputable def activeOrder (u v : ℕ) (r : (ZMod u)ˣ) (e p : ℕ) : ℕ :=
  primeActionOrder u r p / Nat.gcd (primeActionOrder u r p) (v / e)

/-- Product of Sylow prime powers of `u` for primes in `activePrimes u v r e`. -/
noncomputable def activePart (u v : ℕ) (r : (ZMod u)ˣ) (e : ℕ) : ℕ :=
  ∏ p ∈ activePrimes u v r e, p ^ (u.factorization p)

/-- Product of Sylow prime powers of `u` for primes not in `activePrimes u v r e`. -/
noncomputable def centralPart (u v : ℕ) (r : (ZMod u)ˣ) (e : ℕ) : ℕ :=
  ∏ p ∈ u.primeFactors \ activePrimes u v r e, p ^ (u.factorization p)

private theorem primeActionOrder_of_dvd {u p : ℕ} {r : (ZMod u)ˣ} (h : p ∣ u) :
    primeActionOrder u r p = orderOf (ZMod.unitsMap h r) := by
  simp [primeActionOrder, h]

private theorem primeActionOrder_pos {u : ℕ} (r : (ZMod u)ˣ) (p : ℕ) (hp : p ≠ 0) :
    0 < primeActionOrder u r p := by
  unfold primeActionOrder
  split_ifs with h
  · have : NeZero p := ⟨hp⟩
    exact orderOf_pos (ZMod.unitsMap h r)
  · exact Nat.one_pos

private theorem primeActionOrder_dvd_of_pow_eq_one {u v p : ℕ} {r : (ZMod u)ˣ}
    (hrv : r ^ v = 1) : primeActionOrder u r p ∣ v := by
  unfold primeActionOrder
  split_ifs with h
  · refine orderOf_dvd_of_pow_eq_one ?_
    rw [← map_pow, hrv, map_one]
  · exact one_dvd v

private theorem primeActionOrder_dvd_sub_one {u p : ℕ} {r : (ZMod u)ˣ}
    (hp : p.Prime) (hpu : p ∣ u) : primeActionOrder u r p ∣ p - 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [primeActionOrder_of_dvd hpu]
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  rw [← hcard]
  exact orderOf_dvd_card

private theorem zmod_unitsMap_eq_one_iff_mod {u p : ℕ} (hu : 0 < u) {r : (ZMod u)ˣ}
    (hp : p.Prime) (hpu : p ∣ u) :
    ZMod.unitsMap hpu r = 1 ↔ (r : ZMod u).val % p = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero u := ⟨hu.ne'⟩
  constructor
  · intro h
    have hv := congrArg Units.val h
    simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one] at hv
    have hrval : (r : ZMod u) = ((r : ZMod u).val : ZMod u) := (ZMod.natCast_zmod_val _).symm
    rw [hrval, map_natCast] at hv
    have hval := congrArg ZMod.val hv
    rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt] at hval
    exact hval
  · intro h
    apply Units.ext
    simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one]
    have hrval : (r : ZMod u) = ((r : ZMod u).val : ZMod u) := (ZMod.natCast_zmod_val _).symm
    rw [hrval, map_natCast]
    apply ZMod.val_injective
    rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt, h]

private theorem primeActionOrder_eq_one_iff {u p : ℕ} (hu : 0 < u) {r : (ZMod u)ˣ}
    (hp : p.Prime) (hpu : p ∣ u) :
    primeActionOrder u r p = 1 ↔ (r : ZMod u).val % p = 1 := by
  rw [primeActionOrder_of_dvd hpu, orderOf_eq_one_iff, zmod_unitsMap_eq_one_iff_mod hu hp hpu]

private theorem two_le_primeActionOrder {u p : ℕ} (hu : 0 < u) {r : (ZMod u)ˣ}
    (hp : p.Prime) (hpu : p ∣ u) (hact : (r : ZMod u).val % p ≠ 1) :
    2 ≤ primeActionOrder u r p := by
  have hpos := primeActionOrder_pos r p hp.ne_zero
  have hne1 : primeActionOrder u r p ≠ 1 := fun h =>
    hact ((primeActionOrder_eq_one_iff hu hp hpu).mp h)
  omega

private theorem odd_of_active_metacyclic {u : ℕ} (hu : 0 < u) {r : (ZMod u)ˣ}
    (hact : ∀ p, p.Prime → p ∣ u → (r : ZMod u).val % p ≠ 1) : Odd u := by
  rw [Nat.odd_iff]
  by_contra h
  have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
  have hne := hact 2 Nat.prime_two h2u
  have : NeZero u := ⟨hu.ne'⟩
  have hcop : Nat.Coprime (r : ZMod u).val u := (ZMod.isUnit_iff_coprime _ _).mp (by
    rw [ZMod.natCast_zmod_val]
    exact r.isUnit)
  have hcop2 : Nat.Coprime (r : ZMod u).val 2 := hcop.coprime_dvd_right h2u
  have hndvd : ¬ 2 ∣ (r : ZMod u).val := fun h2 =>
    Nat.prime_two.not_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd h2 dvd_rfl)
  have hmod2 : (r : ZMod u).val % 2 = 1 := by
    have hlt : (r : ZMod u).val % 2 < 2 := Nat.mod_lt _ (by decide)
    have hne0 : (r : ZMod u).val % 2 ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  exact hne hmod2

/-- Prime-power lifting: for a unit `a ∈ (ZMod (p^k))ˣ` whose order is coprime to `p`,
reducing modulo `p` preserves the multiplicative order (and `a = 1 ↔ a ≡ 1 (mod p)`). -/
private theorem eq_one_of_unitsMap_prime_eq_one {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {a : (ZMod (p ^ k))ˣ} (hcop : Nat.Coprime (orderOf a) p)
    (h1 : ZMod.unitsMap (dvd_pow_self p (by omega : k ≠ 0)) a = 1) : a = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hord_val : orderOf (a : ZMod (p ^ k)) = orderOf a :=
    orderOf_injective (Units.coeHom (ZMod (p ^ k))) Units.val_injective a
  have hcop' : Nat.Coprime (orderOf (a : ZMod (p ^ k))) (p ^ k) := by
    rw [hord_val]
    exact hcop.pow_right k
  rcases ZMod.eq_one_or_isUnit_sub_one (n := p ^ k) (p := p) (k := k) rfl (a : ZMod (p ^ k)) hcop' with
    ha1 | hunit
  · exact Units.ext ha1
  · exfalso
    have hmap : ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) ((a : ZMod (p ^ k)) - 1) = 0 := by
      rw [map_sub, map_one]
      have hv := congrArg Units.val h1
      simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one] at hv
      rw [hv, sub_self]
    have hunit0 : IsUnit (0 : ZMod p) := hmap ▸ hunit.map (ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p))
    exact not_isUnit_zero hunit0

private theorem orderOf_prime_pow_units_eq {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {a : (ZMod (p ^ k))ˣ} (hcop : Nat.Coprime (orderOf a) p) :
    orderOf a = orderOf (ZMod.unitsMap (dvd_pow_self p (by omega : k ≠ 0)) a) := by
  have hd1 : orderOf (ZMod.unitsMap (dvd_pow_self p (by omega : k ≠ 0)) a) ∣ orderOf a :=
    orderOf_map_dvd _ a
  have hd2 : orderOf a ∣ orderOf (ZMod.unitsMap (dvd_pow_self p (by omega : k ≠ 0)) a) := by
    refine orderOf_dvd_of_pow_eq_one ?_
    set m := orderOf (ZMod.unitsMap (dvd_pow_self p (by omega : k ≠ 0)) a)
    have hcop_pow : Nat.Coprime (orderOf (a ^ m)) p :=
      hcop.coprime_dvd_left (orderOf_pow_dvd m)
    refine eq_one_of_unitsMap_prime_eq_one hp hk hcop_pow ?_
    rw [map_pow]
    exact pow_orderOf_eq_one _
  exact Nat.dvd_antisymm hd2 hd1

private theorem prod_primeFactors_filter_mul_sdiff (n : ℕ) (hn : 0 < n) (P : Finset ℕ)
    (hP : P ⊆ n.primeFactors) :
    (∏ p ∈ n.primeFactors \ P, p ^ n.factorization p) *
      (∏ p ∈ P, p ^ n.factorization p) = n := by
  have hdisj : Disjoint (n.primeFactors \ P) P := Finset.sdiff_disjoint
  rw [← Finset.prod_union hdisj, Finset.sdiff_union_of_subset hP]
  exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm

private theorem coprime_prod_primeFactors_sdiff (n : ℕ) (P : Finset ℕ) (hP : P ⊆ n.primeFactors) :
    Nat.Coprime (∏ p ∈ n.primeFactors \ P, p ^ n.factorization p)
      (∏ p ∈ P, p ^ n.factorization p) := by
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  have hp_mem := Finset.mem_sdiff.mp hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem.1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hP hq)
  have hpq : p ≠ q := fun h => hp_mem.2 (h ▸ hq)
  exact ((Nat.coprime_primes hp_prime hq_prime).mpr hpq).pow _ _

private theorem prod_primeFactors_subset_pos (n : ℕ) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    0 < ∏ p ∈ S, p ^ n.factorization p :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (hS hp)).pos _

private theorem prod_primeFactors_subset_dvd {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hS : S ⊆ n.primeFactors) : (∏ p ∈ S, p ^ n.factorization p) ∣ n :=
  ⟨∏ p ∈ n.primeFactors \ S, p ^ n.factorization p,
    by rw [mul_comm]; exact (prod_primeFactors_filter_mul_sdiff n hn S hS).symm⟩

private theorem zmod_unitsMap_apply_comp {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c) (x : (ZMod c)ˣ) :
    ZMod.unitsMap hab (ZMod.unitsMap hbc x) = ZMod.unitsMap (hab.trans hbc) x := by
  change ((ZMod.unitsMap hab).comp (ZMod.unitsMap hbc)) x = _
  rw [ZMod.unitsMap_comp]

private theorem zmod_eq_one_of_forall_prime {m v : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m v)
    {s : (ZMod m)ˣ} (hsv : s ^ v = 1)
    (h1 : ∀ (p : ℕ) (hp : p ∈ m.primeFactors),
      ZMod.unitsMap (Nat.dvd_of_mem_primeFactors hp) s = 1) : s = 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  have hval_sub : ∀ p ∈ m.primeFactors,
      ZMod.unitsMap (Nat.ordProj_dvd m p) s = 1 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hk_pos : 1 ≤ m.factorization p :=
      (hp_prime.dvd_iff_one_le_factorization hm.ne').mp (Nat.dvd_of_mem_primeFactors hp)
    have hsp_pow : (ZMod.unitsMap (Nat.ordProj_dvd m p) s) ^ v = 1 := by
      rw [← map_pow, hsv, map_one]
    have hcop_ord : Nat.Coprime (orderOf (ZMod.unitsMap (Nat.ordProj_dvd m p) s)) p := by
      have hdvd : orderOf (ZMod.unitsMap (Nat.ordProj_dvd m p) s) ∣ v :=
        orderOf_dvd_of_pow_eq_one hsp_pow
      exact (hcop.symm.coprime_dvd_left hdvd).coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)
    refine eq_one_of_unitsMap_prime_eq_one hp_prime hk_pos hcop_ord ?_
    rw [zmod_unitsMap_apply_comp]
    exact h1 p hp
  apply Units.ext
  rw [Units.val_one]
  have hdiff : ((s : ZMod m) - 1).val = 0 := by
    have hdvd_m : m ∣ ((s : ZMod m) - 1).val := by
      by_cases h0 : ((s : ZMod m) - 1).val = 0
      · simp [h0]
      · rw [← Nat.factorization_prime_le_iff_dvd hm.ne' h0]
        intro p hp
        by_cases hpm : p ∈ m.primeFactors
        · rw [← hp.pow_dvd_iff_le_factorization h0]
          have hs1 := congrArg Units.val (hval_sub p hpm)
          simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one] at hs1
          have hcast : ZMod.castHom (Nat.ordProj_dvd m p) (ZMod (p ^ m.factorization p))
              ((s : ZMod m) - 1) = 0 := by
            rw [map_sub, map_one, hs1, sub_self]
          have hval : ((s : ZMod m) - 1) = ((((s : ZMod m) - 1).val : ℕ) : ZMod m) :=
            (ZMod.natCast_zmod_val _).symm
          rw [hval, map_natCast, ZMod.natCast_eq_zero_iff] at hcast
          exact hcast
        · have hf0 : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hpm
          rw [hf0]
          exact Nat.zero_le _
    exact Nat.eq_zero_of_dvd_of_lt hdvd_m ((s : ZMod m) - 1).val_lt
  exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hdiff)

private theorem isUnit_sub_one_of_forall_prime {m : ℕ} (hm : 0 < m) {s : (ZMod m)ˣ}
    (hact : ∀ (p : ℕ) (hp : p ∈ m.primeFactors),
      ZMod.unitsMap (Nat.dvd_of_mem_primeFactors hp) s ≠ 1) :
    IsUnit ((s : ZMod m) - 1) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hr : ((s : ZMod m) - 1) = ((((s : ZMod m) - 1).val : ℕ) : ZMod m) :=
    (ZMod.natCast_zmod_val _).symm
  rw [hr, ZMod.isUnit_iff_coprime]
  rw [Nat.coprime_comm]
  refine Nat.Coprime.symm ?_
  by_contra hncop
  obtain ⟨p, hp, hpm, hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp (fun hc => hncop hc.symm)
  have hpm_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩
  apply hact p hpm_mem
  apply Units.ext
  simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one]
  have h0 : ZMod.castHom (Nat.dvd_of_mem_primeFactors hpm_mem) (ZMod p) ((s : ZMod m) - 1) = 0 := by
    rw [hr, map_natCast, ZMod.natCast_eq_zero_iff]
    exact hpx
  rw [map_sub, map_one, sub_eq_zero] at h0
  exact h0

private theorem orderOf_eq_lcm_primeActionOrder {m v : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m v)
    {s : (ZMod m)ˣ} (hsv : s ^ v = 1) :
    orderOf s = m.primeFactors.lcm (fun p => primeActionOrder m s p) := by
  have : NeZero m := ⟨hm.ne'⟩
  refine Nat.dvd_antisymm ?_ ?_
  · refine orderOf_dvd_of_pow_eq_one ?_
    set L := m.primeFactors.lcm (fun p => primeActionOrder m s p)
    have hpow_v : (s ^ L) ^ v = 1 := by rw [← pow_mul, mul_comm, pow_mul, hsv, one_pow]
    refine zmod_eq_one_of_forall_prime hm hcop hpow_v fun p hp => ?_
    rw [map_pow]
    have hdvd : orderOf (ZMod.unitsMap (Nat.dvd_of_mem_primeFactors hp) s) ∣ L := by
      rw [← primeActionOrder_of_dvd (Nat.dvd_of_mem_primeFactors hp)]
      exact Finset.dvd_lcm hp
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd
  · refine Finset.lcm_dvd fun p hp => ?_
    rw [primeActionOrder_of_dvd (Nat.dvd_of_mem_primeFactors hp)]
    exact orderOf_map_dvd _ s

private theorem card_unitsMap_ker {e M : ℕ} (he : 0 < e) (hMe : M ∣ e) :
    Nat.card (ZMod.unitsMap hMe).ker * Nat.totient M = Nat.totient e := by
  have : NeZero e := ⟨he.ne'⟩
  have hM_pos : 0 < M := Nat.pos_of_dvd_of_pos hMe he
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hsurj : Function.Surjective (ZMod.unitsMap hMe) := ZMod.unitsMap_surjective hMe
  have hquot : Nat.card ((ZMod e)ˣ ⧸ (ZMod.unitsMap hMe).ker) = Nat.totient M := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hlag := Subgroup.card_mul_index (ZMod.unitsMap hMe).ker
  rw [Subgroup.index_eq_card, hquot, Nat.card_eq_fintype_card (α := (ZMod e)ˣ),
    ZMod.card_units_eq_totient] at hlag
  exact hlag

private theorem totient_dvd_totient_of_dvd {e M : ℕ} (he : 0 < e) (hMe : M ∣ e) :
    Nat.totient M ∣ Nat.totient e :=
  ⟨Nat.card (ZMod.unitsMap hMe).ker, by rw [mul_comm]; exact (card_unitsMap_ker he hMe).symm⟩

/-- Exact cardinality of `MulAut (CoprimeMetacyclic d e r)` when `r - 1` is a unit modulo `d`. -/
private theorem card_mulAut_coprimeMetacyclic_active {d e : ℕ} {r : (ZMod d)ˣ}
    (hd : 0 < d) (he : 0 < e) (hcop : Nat.Coprime d e) (hre : r ^ e = 1)
    (hunit : IsUnit ((r : ZMod d) - 1)) :
    Nat.card (MulAut (CoprimeMetacyclic d e r)) =
      d * Nat.totient d * (Nat.totient e / Nat.totient (orderOf r)) := by
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero e := ⟨he.ne'⟩
  let M := orderOf r
  have hM_pos : 0 < M := orderOf_pos r
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hMe : M ∣ e := orderOf_dvd_of_pow_eq_one hre
  have hgeom : ∑ i ∈ Finset.range e, (r : ZMod d) ^ i = 0 := by
    have hmul := geom_sum_mul (r : ZMod d) e
    have hpow : (r : ZMod d) ^ e = 1 := by
      rw [← Units.val_pow_eq_pow_val, hre, Units.val_one]
    rw [hpow, sub_self] at hmul
    obtain ⟨u, hu⟩ := hunit
    have hmul' : (∑ i ∈ Finset.range e, (r : ZMod d) ^ i) * (u : ZMod d) = 0 := by
      rwa [hu]
    have := congrArg (· * (u⁻¹ : ZMod d)) hmul'
    simpa [mul_assoc] using this
  have hker_pow : ∀ k : (ZMod.unitsMap hMe).ker, r ^ (k.1 : ZMod e).val = r := by
    intro k
    by_cases hM1 : M = 1
    · have hr1 : r = 1 := orderOf_eq_one_iff.mp hM1
      simp [hr1]
    · have hM2 : 1 < M := by omega
      have h1 : ((k.1 : ZMod e).val : ZMod M) = 1 := by
        have hk := congrArg Units.val k.2
        simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one] at hk
        have hval : (k.1 : ZMod e) = ((k.1 : ZMod e).val : ZMod e) := (ZMod.natCast_zmod_val _).symm
        rw [hval, map_natCast] at hk
        exact hk
      have hmod : (k.1 : ZMod e).val % M = 1 := by
        have := congrArg ZMod.val h1
        rwa [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hM2] at this
      rw [← pow_mod_of_pow_eq_one (pow_orderOf_eq_one r), hmod, pow_one]
  have hpow_tk_eq_one : ∀ (t : ZMod d) (k : (ZMod.unitsMap hMe).ker),
      (⟨t, (k.1 : ZMod e)⟩ : CoprimeMetacyclic d e r) ^ e = 1 := by
    intro t k
    rw [coprimeMetacyclic_pow]
    apply CoprimeMetacyclic.ext
    · rw [metacyclicTwist_eq hre he, hker_pow k]
      simp [hgeom]
    · simp [nsmul_eq_mul]
  have hcomm_tk : ∀ (t : ZMod d) (k : (ZMod.unitsMap hMe).ker) (a : ZMod d) (n : ℕ),
      (⟨t, (k.1 : ZMod e)⟩ : CoprimeMetacyclic d e r) ^ n * ⟨a, 0⟩ =
        ⟨(r : ZMod d) ^ n * a, 0⟩ * (⟨t, (k.1 : ZMod e)⟩ : CoprimeMetacyclic d e r) ^ n := by
    intro t k a n
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      have hstep : (⟨t, (k.1 : ZMod e)⟩ : CoprimeMetacyclic d e r) * ⟨a, 0⟩ =
          ⟨(r : ZMod d) * a, 0⟩ * ⟨t, (k.1 : ZMod e)⟩ := by
        apply CoprimeMetacyclic.ext
        · simp only [coprimeMetacyclic_mul_fst, metacyclicTwist_eq hre he,
            hker_pow k, ZMod.val_zero, pow_zero, Units.val_one, one_mul]
          ring
        · simp
      calc
        (⟨t, (k.1 : ZMod e)⟩ : CoprimeMetacyclic d e r) ^ (n + 1) * ⟨a, 0⟩
          = (⟨t, (k.1 : ZMod e)⟩ ^ n) * (⟨t, (k.1 : ZMod e)⟩ * ⟨a, 0⟩) := by
            rw [pow_succ, mul_assoc]
        _ = (⟨t, (k.1 : ZMod e)⟩ ^ n * ⟨(r : ZMod d) * a, 0⟩) * ⟨t, (k.1 : ZMod e)⟩ := by
            rw [hstep, mul_assoc]
        _ = (⟨(r : ZMod d) ^ n * ((r : ZMod d) * a), 0⟩ * ⟨t, (k.1 : ZMod e)⟩ ^ n) *
              ⟨t, (k.1 : ZMod e)⟩ := by rw [ih]
        _ = ⟨(r : ZMod d) ^ (n + 1) * a, 0⟩ * ⟨t, (k.1 : ZMod e)⟩ ^ (n + 1) := by
            rw [mul_assoc, ← pow_succ]
            congr 1
            apply CoprimeMetacyclic.ext
            · simp only [pow_succ, mul_assoc]
            · rfl
  have hfst_snd_zero : ∀ (φ : MulAut (CoprimeMetacyclic d e r)) (a : ZMod d),
      (φ ⟨a, 0⟩).snd = 0 := by
    intro φ a
    have hpow : (φ ⟨a, 0⟩) ^ d = 1 := by
      rw [← map_pow, coprimeMetacyclic_pow_fst_zero]
      have hda : d • a = 0 := by simp [nsmul_eq_mul]
      rw [hda]
      exact map_one φ
    have hsnd : d • (φ ⟨a, 0⟩).snd = 0 := by
      have := congrArg CoprimeMetacyclic.snd hpow
      simpa [coprimeMetacyclic_pow] using this
    rw [nsmul_eq_mul] at hsnd
    have hdu : IsUnit (d : ZMod e) := (ZMod.isUnit_iff_coprime d e).mpr hcop
    obtain ⟨u, hu⟩ := hdu
    have := congrArg ((u⁻¹ : ZMod e) * ·) hsnd
    rw [← hu] at this
    simpa [mul_assoc] using this
  have hphi_fst : ∀ (φ : MulAut (CoprimeMetacyclic d e r)) (a : ZMod d),
      φ ⟨a, 0⟩ = ⟨(φ ⟨1, 0⟩).fst * a, 0⟩ := by
    intro φ a
    have ha : (⟨a, 0⟩ : CoprimeMetacyclic d e r) = ⟨1, 0⟩ ^ a.val := by
      rw [coprimeMetacyclic_pow_fst_zero]
      apply CoprimeMetacyclic.ext
      · simp [nsmul_eq_mul]
      · rfl
    rw [ha, map_pow]
    have h1 : φ ⟨1, 0⟩ = ⟨(φ ⟨1, 0⟩).fst, 0⟩ := CoprimeMetacyclic.ext rfl (hfst_snd_zero φ 1)
    rw [h1, coprimeMetacyclic_pow_fst_zero]
    apply CoprimeMetacyclic.ext
    · simp [nsmul_eq_mul, mul_comm]
    · rfl
  have hphi_snd : ∀ (φ : MulAut (CoprimeMetacyclic d e r)) (g : CoprimeMetacyclic d e r),
      (φ g).snd = (φ ⟨0, 1⟩).snd * g.snd := by
    intro φ g
    have hg : g = ⟨g.fst, 0⟩ * ⟨0, 1⟩ ^ g.snd.val := by
      rw [coprimeMetacyclic_pow_snd_zero]
      apply CoprimeMetacyclic.ext
      · simp
      · simp [nsmul_eq_mul]
    conv_lhs => rw [hg]
    rw [map_mul, map_pow, coprimeMetacyclic_mul_snd, hfst_snd_zero φ g.fst, zero_add]
    have hp := congrArg CoprimeMetacyclic.snd (coprimeMetacyclic_pow (φ ⟨0, 1⟩) g.snd.val)
    rw [hp]
    simp [nsmul_eq_mul, mul_comm]
  let toTriple : MulAut (CoprimeMetacyclic d e r) → (ZMod d)ˣ × ZMod d × (ZMod.unitsMap hMe).ker :=
    fun φ =>
      have hw : (φ ⟨1, 0⟩).fst * (φ.symm ⟨1, 0⟩).fst = 1 := by
        have h := congrArg CoprimeMetacyclic.fst (φ.apply_symm_apply ⟨1, 0⟩)
        have h1 := hphi_fst φ (φ.symm ⟨1, 0⟩).fst
        have h2 : φ.symm ⟨1, 0⟩ = ⟨(φ.symm ⟨1, 0⟩).fst, 0⟩ :=
          CoprimeMetacyclic.ext rfl (hfst_snd_zero φ.symm 1)
        rw [h2, h1] at h
        exact h
      have hk_unit : (φ ⟨0, 1⟩).snd * (φ.symm ⟨0, 1⟩).snd = 1 := by
        have h := congrArg CoprimeMetacyclic.snd (φ.apply_symm_apply ⟨0, 1⟩)
        rw [hphi_snd φ (φ.symm ⟨0, 1⟩)] at h
        exact h
      let w : (ZMod d)ˣ := Units.mkOfMulEqOne _ _ hw
      let k : (ZMod e)ˣ := Units.mkOfMulEqOne _ _ hk_unit
      have hk_mem : k ∈ (ZMod.unitsMap hMe).ker := by
        rw [MonoidHom.mem_ker]
        by_cases he1 : e = 1
        · subst he1
          have hM1 : M = 1 := Nat.eq_one_of_dvd_one hMe
          have : Subsingleton (ZMod M)ˣ := by rw [hM1]; infer_instance
          exact Subsingleton.elim _ _
        · have hconj : (⟨0, 1⟩ : CoprimeMetacyclic d e r) * ⟨1, 0⟩ * ⟨0, 1⟩⁻¹ = ⟨(r : ZMod d), 0⟩ := by
            rw [coprimeMetacyclic_conj_snd, metacyclicTwist_one hre he, mul_one]
          have hphi_conj := congrArg (fun x => (φ x).fst) hconj
          rw [map_mul, map_mul, map_inv, hphi_fst φ (r : ZMod d)] at hphi_conj
          have hlhs : (φ ⟨0, 1⟩ * φ ⟨1, 0⟩ * (φ ⟨0, 1⟩)⁻¹).fst =
              (r : ZMod d) ^ (k : ZMod e).val * (w : ZMod d) := by
            have h1 : φ ⟨1, 0⟩ = ⟨(w : ZMod d), 0⟩ := CoprimeMetacyclic.ext rfl (hfst_snd_zero φ 1)
            rw [h1]
            simp only [coprimeMetacyclic_mul_fst, coprimeMetacyclic_mul_snd, coprimeMetacyclic_inv_fst,
              add_zero, mul_neg]
            have hinv : (metacyclicTwist d e r (φ ⟨0, 1⟩).snd : ZMod d) *
                (metacyclicTwist d e r (-(φ ⟨0, 1⟩).snd) : ZMod d) = 1 := by
              rw [← Units.val_mul, ← metacyclicTwist_add, add_neg_cancel, metacyclicTwist_zero,
                Units.val_one]
            have hcalc : (φ ⟨0, 1⟩).fst + (metacyclicTwist d e r (φ ⟨0, 1⟩).snd : ZMod d) * (w : ZMod d) +
                -((metacyclicTwist d e r (φ ⟨0, 1⟩).snd : ZMod d) *
                  ((metacyclicTwist d e r (-(φ ⟨0, 1⟩).snd) : ZMod d) * (φ ⟨0, 1⟩).fst)) =
                (metacyclicTwist d e r (φ ⟨0, 1⟩).snd : ZMod d) * (w : ZMod d) := by
              rw [← mul_assoc, hinv, one_mul]
              ring
            rw [hcalc, metacyclicTwist_eq hre he, Units.val_pow_eq_pow_val]
            rfl
          rw [hlhs] at hphi_conj
          have hrk : r ^ (k : ZMod e).val = r := by
            apply Units.ext
            have hmul : ((r ^ (k : ZMod e).val : (ZMod d)ˣ) : ZMod d) * (w : ZMod d) =
                (r : ZMod d) * (w : ZMod d) := by
              rw [Units.val_pow_eq_pow_val, hphi_conj, mul_comm]
              rfl
            have := congrArg (· * (w⁻¹ : ZMod d)) hmul
            simpa [mul_assoc] using this
          have hk_pos : 1 ≤ (k : ZMod e).val := by
            by_contra h0
            have hval0 : (k : ZMod e).val = 0 := by omega
            have hk0 : (k : ZMod e) = 0 := (ZMod.val_eq_zero _).mp hval0
            have hunit0 : IsUnit (0 : ZMod e) := hk0 ▸ k.isUnit
            have h01 : (0 : ZMod e) = 1 := by
              obtain ⟨u, hu⟩ := hunit0
              have := congrArg (· * (u⁻¹ : ZMod e)) hu
              simpa using this.symm
            have hcard1 := congrArg ZMod.val h01
            rw [ZMod.val_zero, ZMod.val_one_eq_one_mod] at hcard1
            have : 1 < e := by omega
            rw [Nat.mod_eq_of_lt this] at hcard1
            omega
          have hrk_sub : r ^ ((k : ZMod e).val - 1) = 1 := by
            apply mul_right_cancel (b := r)
            rw [← pow_succ, Nat.sub_add_cancel hk_pos, hrk, one_mul]
          have hdvd : M ∣ (k : ZMod e).val - 1 := orderOf_dvd_of_pow_eq_one hrk_sub
          apply Units.ext
          simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one]
          have hval : (k : ZMod e) = ((k : ZMod e).val : ZMod e) := (ZMod.natCast_zmod_val _).symm
          rw [hval, map_natCast]
          have hsub0 : (((k : ZMod e).val - 1 : ℕ) : ZMod M) = 0 :=
            (ZMod.natCast_eq_zero_iff _ M).mpr hdvd
          rw [Nat.cast_sub hk_pos, Nat.cast_one, sub_eq_zero] at hsub0
          exact hsub0
      (w, (φ ⟨0, 1⟩).fst, ⟨k, hk_mem⟩)
  let fromTriple : (ZMod d)ˣ × ZMod d × (ZMod.unitsMap hMe).ker →
      MulAut (CoprimeMetacyclic d e r) :=
    fun ⟨w, t, k⟩ =>
      let f : CoprimeMetacyclic d e r →* CoprimeMetacyclic d e r :=
        { toFun := fun g => ⟨(w : ZMod d) * g.fst, 0⟩ * (⟨t, (k.1 : ZMod e)⟩ : CoprimeMetacyclic d e r) ^ g.snd.val
          map_one' := by
            simp only [coprimeMetacyclic_one_fst, coprimeMetacyclic_one_snd, mul_zero,
              ZMod.val_zero, pow_zero, mul_one]
            rfl
          map_mul' := fun g₁ g₂ => by
            have hpow_add : (⟨t, (k.1 : ZMod e)⟩ : CoprimeMetacyclic d e r) ^ (g₁.snd + g₂.snd).val =
                (⟨t, (k.1 : ZMod e)⟩ : CoprimeMetacyclic d e r) ^ g₁.snd.val *
                  (⟨t, (k.1 : ZMod e)⟩ : CoprimeMetacyclic d e r) ^ g₂.snd.val := by
              rw [ZMod.val_add, pow_mod_of_pow_eq_one (hpow_tk_eq_one t k), pow_add]
            have hfst_mul : (⟨(w : ZMod d) * (g₁ * g₂).fst, 0⟩ : CoprimeMetacyclic d e r) =
                ⟨(w : ZMod d) * g₁.fst, 0⟩ *
                  ⟨(r : ZMod d) ^ g₁.snd.val * ((w : ZMod d) * g₂.fst), 0⟩ := by
              apply CoprimeMetacyclic.ext
              · simp only [coprimeMetacyclic_mul_fst, metacyclicTwist_eq hre he,
                  ZMod.val_zero, pow_zero, Units.val_one, one_mul, Units.val_pow_eq_pow_val]
                ring
              · simp
            change ⟨(w : ZMod d) * (g₁ * g₂).fst, 0⟩ *
                (⟨t, (k.1 : ZMod e)⟩ : CoprimeMetacyclic d e r) ^ (g₁.snd + g₂.snd).val = _
            rw [hfst_mul, hpow_add]
            let x₁ : CoprimeMetacyclic d e r := ⟨(w : ZMod d) * g₁.fst, 0⟩
            let x₂ : CoprimeMetacyclic d e r := ⟨(w : ZMod d) * g₂.fst, 0⟩
            let x₂' : CoprimeMetacyclic d e r :=
              ⟨(r : ZMod d) ^ g₁.snd.val * ((w : ZMod d) * g₂.fst), 0⟩
            let y : CoprimeMetacyclic d e r := ⟨t, (k.1 : ZMod e)⟩
            have hc : y ^ g₁.snd.val * x₂ = x₂' * y ^ g₁.snd.val :=
              hcomm_tk t k ((w : ZMod d) * g₂.fst) g₁.snd.val
            change (x₁ * x₂') * (y ^ g₁.snd.val * y ^ g₂.snd.val) =
              (x₁ * y ^ g₁.snd.val) * (x₂ * y ^ g₂.snd.val)
            calc
              (x₁ * x₂') * (y ^ g₁.snd.val * y ^ g₂.snd.val)
                = x₁ * (x₂' * y ^ g₁.snd.val) * y ^ g₂.snd.val := by group
              _ = x₁ * (y ^ g₁.snd.val * x₂) * y ^ g₂.snd.val := by rw [← hc]
              _ = (x₁ * y ^ g₁.snd.val) * (x₂ * y ^ g₂.snd.val) := by group }
      have hfinj : Function.Injective f := by
        rw [injective_iff_map_eq_one']
        intro g
        constructor
        · intro hfg
          have hsnd : (k.1 : ZMod e) * g.snd = 0 := by
            have h := congrArg CoprimeMetacyclic.snd hfg
            have hp := congrArg CoprimeMetacyclic.snd
              (coprimeMetacyclic_pow (⟨t, (k.1 : ZMod e)⟩ : CoprimeMetacyclic d e r) g.snd.val)
            simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, coprimeMetacyclic_mul_snd, zero_add,
              coprimeMetacyclic_one_snd] at h
            rw [hp] at h
            simpa [nsmul_eq_mul, mul_comm] using h
          have hg2 : g.snd = 0 := by
            have := congrArg ((k.1⁻¹ : ZMod e) * ·) hsnd
            simpa [mul_assoc] using this
          have hfst : (w : ZMod d) * g.fst = 0 := by
            have h := congrArg CoprimeMetacyclic.fst hfg
            simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, hg2, ZMod.val_zero, pow_zero,
              mul_one, coprimeMetacyclic_one_fst] at h
            exact h
          have hg1 : g.fst = 0 := by
            have := congrArg ((w⁻¹ : ZMod d) * ·) hfst
            simpa [mul_assoc] using this
          exact CoprimeMetacyclic.ext hg1 hg2
        · intro h; rw [h, map_one]
      MulEquiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  let eqv : MulAut (CoprimeMetacyclic d e r) ≃ (ZMod d)ˣ × ZMod d × (ZMod.unitsMap hMe).ker :=
    { toFun := toTriple
      invFun := fromTriple
      left_inv := fun φ => by
        ext g
        · have hg : g = ⟨g.fst, 0⟩ * ⟨0, 1⟩ ^ g.snd.val := by
            rw [coprimeMetacyclic_pow_snd_zero]
            apply CoprimeMetacyclic.ext
            · simp
            · simp [nsmul_eq_mul]
          conv_rhs => rw [hg, map_mul, map_pow, hphi_fst φ g.fst]
          rfl
        · have hg : g = ⟨g.fst, 0⟩ * ⟨0, 1⟩ ^ g.snd.val := by
            rw [coprimeMetacyclic_pow_snd_zero]
            apply CoprimeMetacyclic.ext
            · simp
            · simp [nsmul_eq_mul]
          conv_rhs => rw [hg, map_mul, map_pow, hphi_fst φ g.fst]
          rfl
      right_inv := fun ⟨w, t, k⟩ => by
        apply Prod.ext
        · apply Units.ext
          change (fromTriple (w, t, k) ⟨1, 0⟩).fst = (w : ZMod d)
          simp [fromTriple]
        · apply Prod.ext
          · change (fromTriple (w, t, k) ⟨0, 1⟩).fst = t
            by_cases he1 : e = 1
            · subst he1
              have hr1 : r = 1 := by simpa using hre
              rw [hr1, Units.val_one, sub_self] at hunit
              have h01 : (0 : ZMod d) = 1 := by
                obtain ⟨u, hu⟩ := hunit
                have := congrArg (· * (u⁻¹ : ZMod d)) hu
                simpa using this.symm
              have : Subsingleton (ZMod d) := subsingleton_of_zero_eq_one h01
              exact Subsingleton.elim _ _
            · have h1v : (1 : ZMod e).val = 1 := by
                rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
              simp [fromTriple, h1v, metacyclicTwist_zero]
          · apply Subtype.ext
            apply Units.ext
            change (fromTriple (w, t, k) ⟨0, 1⟩).snd = (k.1 : ZMod e)
            by_cases he1 : e = 1
            · subst he1
              exact Subsingleton.elim _ _
            · have h1v : (1 : ZMod e).val = 1 := by
                rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
              simp [fromTriple, h1v] }
  rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_prod]
  have hker_card : Nat.card (ZMod.unitsMap hMe).ker = Nat.totient e / Nat.totient M :=
    (Nat.div_eq_of_eq_mul_left (Nat.totient_pos.mpr hM_pos) (card_unitsMap_ker he hMe).symm).symm
  rw [hker_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.card_eq_fintype_card, ZMod.card]
  ring

private theorem card_mulAut_coprimeMetacyclic_split {d₀ d₁ e : ℕ} {r : (ZMod (d₀ * d₁))ˣ}
    (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (he : 0 < e) (hcop01 : Nat.Coprime d₀ d₁)
    (hcop : Nat.Coprime (d₀ * d₁) e) (hre : r ^ e = 1)
    (hr0 : ZMod.unitsMap (dvd_mul_right d₀ d₁) r = 1)
    (hunit₁ : IsUnit ((ZMod.unitsMap (dvd_mul_left d₁ d₀) r : ZMod d₁) - 1)) :
    Nat.card (MulAut (CoprimeMetacyclic (d₀ * d₁) e r)) =
      d₁ * Nat.totient (d₀ * d₁) * (Nat.totient e / Nat.totient (orderOf r)) := by
  have : NeZero d₀ := ⟨hd₀.ne'⟩
  have : NeZero d₁ := ⟨hd₁.ne'⟩
  have : NeZero (d₀ * d₁) := ⟨(Nat.mul_pos hd₀ hd₁).ne'⟩
  have : NeZero e := ⟨he.ne'⟩
  let r₁ : (ZMod d₁)ˣ := ZMod.unitsMap (dvd_mul_left d₁ d₀) r
  have hr₁_e : r₁ ^ e = 1 := by rw [← map_pow, hre, map_one]
  have hord_eq : orderOf r₁ = orderOf r := by
    refine Nat.dvd_antisymm (orderOf_map_dvd _ r) (orderOf_dvd_of_pow_eq_one ?_)
    let hcrt := ZMod.chineseRemainder hcop01
    apply Units.ext
    apply hcrt.injective
    rw [Units.val_one, map_one, Units.val_pow_eq_pow_val, map_pow]
    apply Prod.ext
    · rw [Prod.pow_fst, Prod.fst_one]
      have hc0 : (hcrt (r : ZMod (d₀ * d₁))).1 = 1 := by
        have h := congrArg Units.val hr0
        simpa [ZMod.unitsMap_def, hcrt, ZMod.chineseRemainder] using h
      rw [hc0, one_pow]
    · rw [Prod.pow_snd, Prod.snd_one]
      have hc1 : (hcrt (r : ZMod (d₀ * d₁))).2 = (r₁ : ZMod d₁) := by
        simp [r₁, ZMod.unitsMap_def, hcrt, ZMod.chineseRemainder]
      rw [hc1, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  have heqv := coprimeMetacyclicFactorMulEquiv hd₀ hd₁ he hcop01 hre hr0
  have hcop_prod : Nat.Coprime (Nat.card (Multiplicative (ZMod d₀)))
      (Nat.card (CoprimeMetacyclic d₁ e r₁)) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card, card_coprimeMetacyclic]
    exact hcop01.mul_right (hcop.coprime_dvd_left (dvd_mul_right d₀ d₁))
  rw [card_mulAut_congr heqv, card_mulAut_prod_of_coprime hcop_prod,
    IsCyclic.card_mulAut, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card,
    card_mulAut_coprimeMetacyclic_active hd₁ he (hcop.coprime_dvd_left (dvd_mul_left d₁ d₀)) hr₁_e hunit₁,
    hord_eq, Nat.totient_mul hcop01]
  ring

/-- Exact cardinality of `MulAut (CoprimeMetacyclic d e r)` for any coprime split metacyclic group. -/
private theorem card_mulAut_coprimeMetacyclic {d e : ℕ} {r : (ZMod d)ˣ}
    (hd : 0 < d) (he : 0 < e) (hcop : Nat.Coprime d e) (hre : r ^ e = 1) :
    Nat.card (MulAut (CoprimeMetacyclic d e r)) =
      (∏ p ∈ d.primeFactors.filter (fun p => (r : ZMod d).val % p ≠ 1), p ^ d.factorization p) *
        Nat.totient d * (Nat.totient e / Nat.totient (orderOf r)) := by
  classical
  set P₁ := d.primeFactors.filter (fun p => (r : ZMod d).val % p ≠ 1) with hP₁_def
  have hP₁ : P₁ ⊆ d.primeFactors := Finset.filter_subset _ _
  set d₁ := ∏ p ∈ P₁, p ^ d.factorization p with hd₁_def
  set d₀ := ∏ p ∈ d.primeFactors \ P₁, p ^ d.factorization p with hd₀_def
  have hd₀_pos : 0 < d₀ := prod_primeFactors_subset_pos d _ Finset.sdiff_subset
  have hd₁_pos : 0 < d₁ := prod_primeFactors_subset_pos d _ hP₁
  have hmul : d₀ * d₁ = d := prod_primeFactors_filter_mul_sdiff d hd P₁ hP₁
  have hcop01 : Nat.Coprime d₀ d₁ := coprime_prod_primeFactors_sdiff d P₁ hP₁
  have hp_in_d₀ : ∀ p ∈ d₀.primeFactors, p ∣ d ∧ (r : ZMod d).val % p = 1 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd₀ : p ∣ d₀ := Nat.dvd_of_mem_primeFactors hp
    have hpd : p ∣ d := hpd₀.trans ⟨d₁, hmul.symm⟩
    have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpd, hd.ne'⟩
    refine ⟨hpd, ?_⟩
    by_contra hne
    have hmemP₁ : p ∈ P₁ := Finset.mem_filter.mpr ⟨hp_mem, hne⟩
    have hpd₁ : p ∣ d₁ := dvd_trans (dvd_pow_self p
      (Nat.pos_iff_ne_zero.mp ((hp_prime.dvd_iff_one_le_factorization hd.ne').mp hpd)))
      (Finset.dvd_prod_of_mem _ hmemP₁)
    exact hp_prime.not_dvd_one (hcop01.gcd_eq_one ▸ Nat.dvd_gcd hpd₀ hpd₁)
  have hp_in_d₁ : ∀ p ∈ d₁.primeFactors, p ∣ d ∧ (r : ZMod d).val % p ≠ 1 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd₁ : p ∣ d₁ := Nat.dvd_of_mem_primeFactors hp
    have hpd : p ∣ d := hpd₁.trans ⟨d₀, by rw [mul_comm]; exact hmul.symm⟩
    have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpd, hd.ne'⟩
    refine ⟨hpd, ?_⟩
    intro heq
    have hnotP₁ : p ∉ P₁ := fun hm => (Finset.mem_filter.mp hm).2 heq
    have hpd₀ : p ∣ d₀ := dvd_trans (dvd_pow_self p
      (Nat.pos_iff_ne_zero.mp ((hp_prime.dvd_iff_one_le_factorization hd.ne').mp hpd)))
      (Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨hp_mem, hnotP₁⟩))
    exact hp_prime.not_dvd_one (hcop01.gcd_eq_one ▸ Nat.dvd_gcd hpd₀ hpd₁)
  have haux : ∀ {d' : ℕ} (h : d₀ * d₁ = d') (r' : (ZMod d')ˣ),
      0 < d' → Nat.Coprime d' e → r' ^ e = 1 →
      (∀ p ∈ d₀.primeFactors, p ∣ d' ∧ (r' : ZMod d').val % p = 1) →
      (∀ p ∈ d₁.primeFactors, p ∣ d' ∧ (r' : ZMod d').val % p ≠ 1) →
      Nat.card (MulAut (CoprimeMetacyclic d' e r')) =
        d₁ * Nat.totient d' * (Nat.totient e / Nat.totient (orderOf r')) := by
    rintro _ rfl r' hd' hcop' hre' hp0 hp1
    have hr0 : ZMod.unitsMap (dvd_mul_right d₀ d₁) r' = 1 := by
      have hcop0e : Nat.Coprime d₀ e := hcop'.coprime_dvd_left (dvd_mul_right d₀ d₁)
      have hr0e : (ZMod.unitsMap (dvd_mul_right d₀ d₁) r') ^ e = 1 := by
        rw [← map_pow, hre', map_one]
      refine zmod_eq_one_of_forall_prime hd₀_pos hcop0e hr0e fun p hp => ?_
      rw [zmod_unitsMap_apply_comp]
      exact (zmod_unitsMap_eq_one_iff_mod hd' (Nat.prime_of_mem_primeFactors hp) (hp0 p hp).1).mpr
        (hp0 p hp).2
    have hunit₁ : IsUnit ((ZMod.unitsMap (dvd_mul_left d₁ d₀) r' : ZMod d₁) - 1) := by
      refine isUnit_sub_one_of_forall_prime hd₁_pos fun p hp => ?_
      rw [zmod_unitsMap_apply_comp]
      intro h1
      exact (hp1 p hp).2
        ((zmod_unitsMap_eq_one_iff_mod hd' (Nat.prime_of_mem_primeFactors hp) (hp1 p hp).1).mp h1)
    exact card_mulAut_coprimeMetacyclic_split hd₀_pos hd₁_pos he hcop01 hcop' hre' hr0 hunit₁
  exact haux hmul r hd hcop hre hp_in_d₀ hp_in_d₁

/-! ### Subgroup bijection and conjugacy in `CoprimeMetacyclic u v r` -/

private theorem zmod_dvd_val_add {n m : ℕ} (hn : 0 < n) (hmn : m ∣ n) {a b : ZMod n}
    (ha : m ∣ a.val) (hb : m ∣ b.val) : m ∣ (a + b).val := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [ZMod.val_add]
  have hmod := Nat.mod_add_div (a.val + b.val) n
  have hsum : m ∣ a.val + b.val := dvd_add ha hb
  have hmul : m ∣ n * ((a.val + b.val) / n) := hmn.mul_right _
  have hsub : (a.val + b.val) % n = a.val + b.val - n * ((a.val + b.val) / n) := by omega
  rw [hsub]
  exact Nat.dvd_sub hsum hmul

private theorem zmod_dvd_val_mul_right {n m : ℕ} (hn : 0 < n) (hmn : m ∣ n) (c : ZMod n)
    {a : ZMod n} (ha : m ∣ a.val) : m ∣ (c * a).val := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [ZMod.val_mul]
  have hmod := Nat.mod_add_div (c.val * a.val) n
  have hprod : m ∣ c.val * a.val := ha.mul_left _
  have hmul : m ∣ n * ((c.val * a.val) / n) := hmn.mul_right _
  have hsub : (c.val * a.val) % n = c.val * a.val - n * ((c.val * a.val) / n) := by omega
  rw [hsub]
  exact Nat.dvd_sub hprod hmul

private theorem zmod_dvd_val_neg {n m : ℕ} (hn : 0 < n) (hmn : m ∣ n) {a : ZMod n}
    (ha : m ∣ a.val) : m ∣ (-a).val := by
  have : NeZero n := ⟨hn.ne'⟩
  by_cases ha0 : a = 0
  · simp [ha0]
  · have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha0 ((ZMod.val_eq_zero a).mp h))
    have hval : (-a).val = n - a.val := by
      rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    exact Nat.dvd_sub hmn ha

private theorem zmod_cast_mul_div_of_modEq {u d a b : ℕ} (hd : d ∣ u) (hab : a % d = b % d) :
    (((u / d) * a : ℕ) : ZMod u) = (((u / d) * b : ℕ) : ZMod u) := by
  rw [ZMod.natCast_eq_natCast_iff]
  set k := u / d
  change (k * a) % u = (k * b) % u
  have hmul : k * d = u := Nat.div_mul_cancel hd
  rw [← hmul, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hab]

/-- Every subgroup `K` of `Multiplicative (ZMod n)` consists precisely of the multiples of
`n / Nat.card K`. -/
private theorem mem_subgroup_zmod_iff_dvd_val {n : ℕ} (hn : 0 < n)
    (K : Subgroup (Multiplicative (ZMod n))) (x : Multiplicative (ZMod n)) :
    x ∈ K ↔ (n / Nat.card K) ∣ (Multiplicative.toAdd x).val := by
  have : NeZero n := ⟨hn.ne'⟩
  let d := Nat.card K
  have hd_dvd : d ∣ n := by
    have h := Subgroup.card_subgroup_dvd_card K
    rwa [Nat.card_eq_fintype_card (α := Multiplicative (ZMod n)),
      Fintype.card_multiplicative, ZMod.card] at h
  have hd_pos : 0 < d := Nat.card_pos
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hnd_dvd : n / d ∣ n := Nat.div_dvd_of_dvd hd_dvd
  have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos
  have hnd_mul : (n / d) * d = n := Nat.div_mul_cancel hd_dvd
  let Kstd : Subgroup (Multiplicative (ZMod n)) :=
    { carrier := {y | (n / d) ∣ (Multiplicative.toAdd y).val}
      one_mem' := by simp
      mul_mem' := fun ha hb => zmod_dvd_val_add hn hnd_dvd ha hb
      inv_mem' := fun ha => zmod_dvd_val_neg hn hnd_dvd ha }
  have hle : K ≤ Kstd := by
    intro y hy
    have hpow : (⟨y, hy⟩ : K) ^ d = 1 := by
      have : Fintype K := Fintype.ofFinite K
      have h := pow_card_eq_one (x := (⟨y, hy⟩ : K))
      rwa [← Nat.card_eq_fintype_card] at h
    have hy_pow : y ^ d = 1 := congrArg Subtype.val hpow
    have hadd : (d : ℕ) • Multiplicative.toAdd y = 0 := by
      simpa using congrArg Multiplicative.toAdd hy_pow
    rw [nsmul_eq_mul] at hadd
    have hcast : ((d * (Multiplicative.toAdd y).val : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      exact hadd
    have hndvd : n ∣ d * (Multiplicative.toAdd y).val := (ZMod.natCast_eq_zero_iff _ n).mp hcast
    have hndvd' : d * (n / d) ∣ d * (Multiplicative.toAdd y).val := by
      rw [mul_comm, hnd_mul]; exact hndvd
    exact (Nat.mul_dvd_mul_iff_left hd_pos).mp hndvd'
  have hcard_std : Nat.card Kstd = d := by
    let e : ZMod d ≃ Kstd :=
      { toFun := fun a =>
          ⟨Multiplicative.ofAdd (((n / d) * a.val : ℕ) : ZMod n), by
            show (n / d) ∣ (((n / d) * a.val : ℕ) : ZMod n).val
            have hlt : (n / d) * a.val < n :=
              (Nat.mul_lt_mul_of_pos_left a.val_lt hnd_pos).trans_eq hnd_mul
            rw [ZMod.val_natCast_of_lt hlt]
            exact dvd_mul_right _ _⟩
        invFun := fun y => (((Multiplicative.toAdd y.1).val / (n / d) : ℕ) : ZMod d)
        left_inv := fun a => by
          have hlt : (n / d) * a.val < n :=
            (Nat.mul_lt_mul_of_pos_left a.val_lt hnd_pos).trans_eq hnd_mul
          simp only [toAdd_ofAdd, ZMod.val_natCast_of_lt hlt,
            Nat.mul_div_cancel_left _ hnd_pos, ZMod.natCast_zmod_val]
        right_inv := fun ⟨y, hy⟩ => by
          apply Subtype.ext
          have hlt : (Multiplicative.toAdd y).val / (n / d) < d := by
            rw [Nat.div_lt_iff_lt_mul hnd_pos, mul_comm, hnd_mul]
            exact (Multiplicative.toAdd y).val_lt
          simp only [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel' hy,
            ZMod.natCast_zmod_val, ofAdd_toAdd] }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
  have heq : K = Kstd := Subgroup.eq_of_le_of_card_ge hle hcard_std.le
  rw [heq, hcard_std]
  rfl

/-- Canonical standard subgroup `H_{d,e} = U_d ⋊ V_e` of `CoprimeMetacyclic u v r`. -/
private def standardSubgroup {u v d e : ℕ} {r : (ZMod u)ˣ}
    (hu : 0 < u) (hv : 0 < v) (hd : d ∣ u) (he : e ∣ v) :
    Subgroup (CoprimeMetacyclic u v r) where
  carrier := {g | (u / d) ∣ g.fst.val ∧ (v / e) ∣ g.snd.val}
  one_mem' := ⟨by simp, by simp⟩
  mul_mem' := by
    intro g₁ g₂ h₁ h₂
    refine ⟨?_, ?_⟩
    · exact zmod_dvd_val_add hu (Nat.div_dvd_of_dvd hd) h₁.1
        (zmod_dvd_val_mul_right hu (Nat.div_dvd_of_dvd hd) _ h₂.1)
    · exact zmod_dvd_val_add hv (Nat.div_dvd_of_dvd he) h₁.2 h₂.2
  inv_mem' := by
    intro g hg
    refine ⟨?_, ?_⟩
    · exact zmod_dvd_val_neg hu (Nat.div_dvd_of_dvd hd)
        (zmod_dvd_val_mul_right hu (Nat.div_dvd_of_dvd hd) _ hg.1)
    · exact zmod_dvd_val_neg hv (Nat.div_dvd_of_dvd he) hg.2

/-- The standard subgroup `H_{d,e}` is isomorphic to `CoprimeMetacyclic d e (r_d ^ (v / e))`. -/
private def standardSubgroupMulEquiv {u v d e : ℕ} {r : (ZMod u)ˣ}
    (hu : 0 < u) (hv : 0 < v) (hrv : r ^ v = 1) (hd : d ∣ u) (he : e ∣ v) :
    CoprimeMetacyclic d e ((ZMod.unitsMap hd r) ^ (v / e)) ≃*
      standardSubgroup (r := r) hu hv hd he := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hu
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he hv
  have : NeZero u := ⟨hu.ne'⟩
  have : NeZero v := ⟨hv.ne'⟩
  have : NeZero d := ⟨hd_pos.ne'⟩
  have : NeZero e := ⟨he_pos.ne'⟩
  have hud_pos : 0 < u / d := Nat.div_pos (Nat.le_of_dvd hu hd) hd_pos
  have hve_pos : 0 < v / e := Nat.div_pos (Nat.le_of_dvd hv he) he_pos
  have hud_mul : (u / d) * d = u := Nat.div_mul_cancel hd
  have hve_mul : (v / e) * e = v := Nat.div_mul_cancel he
  let r' : (ZMod d)ˣ := (ZMod.unitsMap hd r) ^ (v / e)
  have hr'_e : r' ^ e = 1 := by
    change ((ZMod.unitsMap hd r) ^ (v / e)) ^ e = 1
    rw [← pow_mul, hve_mul, ← map_pow, hrv, map_one]
  refine
    { toFun := fun g =>
        ⟨⟨(((u / d) * g.fst.val : ℕ) : ZMod u), (((v / e) * g.snd.val : ℕ) : ZMod v)⟩, by
          have hlt1 : (u / d) * g.fst.val < u :=
            (Nat.mul_lt_mul_of_pos_left g.fst.val_lt hud_pos).trans_eq hud_mul
          have hlt2 : (v / e) * g.snd.val < v :=
            (Nat.mul_lt_mul_of_pos_left g.snd.val_lt hve_pos).trans_eq hve_mul
          exact ⟨by rw [ZMod.val_natCast_of_lt hlt1]; exact dvd_mul_right _ _,
            by rw [ZMod.val_natCast_of_lt hlt2]; exact dvd_mul_right _ _⟩⟩
      invFun := fun g =>
        ⟨((g.1.fst.val / (u / d) : ℕ) : ZMod d), ((g.1.snd.val / (v / e) : ℕ) : ZMod e)⟩
      left_inv := fun g => by
        have hlt1 : (u / d) * g.fst.val < u :=
          (Nat.mul_lt_mul_of_pos_left g.fst.val_lt hud_pos).trans_eq hud_mul
        have hlt2 : (v / e) * g.snd.val < v :=
          (Nat.mul_lt_mul_of_pos_left g.snd.val_lt hve_pos).trans_eq hve_mul
        apply CoprimeMetacyclic.ext
        · simp only [ZMod.val_natCast_of_lt hlt1, Nat.mul_div_cancel_left _ hud_pos,
            ZMod.natCast_zmod_val]
        · simp only [ZMod.val_natCast_of_lt hlt2, Nat.mul_div_cancel_left _ hve_pos,
            ZMod.natCast_zmod_val]
      right_inv := fun ⟨⟨a, b⟩, ha, hb⟩ => by
        apply Subtype.ext
        have hlt1 : a.val / (u / d) < d := by
          rw [Nat.div_lt_iff_lt_mul hud_pos, mul_comm, hud_mul]; exact a.val_lt
        have hlt2 : b.val / (v / e) < e := by
          rw [Nat.div_lt_iff_lt_mul hve_pos, mul_comm, hve_mul]; exact b.val_lt
        apply CoprimeMetacyclic.ext
        · simp only [ZMod.val_natCast_of_lt hlt1, Nat.mul_div_cancel' ha, ZMod.natCast_zmod_val]
        · simp only [ZMod.val_natCast_of_lt hlt2, Nat.mul_div_cancel' hb, ZMod.natCast_zmod_val]
      map_mul' := fun g₁ g₂ => by
        apply Subtype.ext
        apply CoprimeMetacyclic.ext
        · change (((u / d) * (g₁ * g₂).fst.val : ℕ) : ZMod u) =
            (((u / d) * g₁.fst.val : ℕ) : ZMod u) +
              (metacyclicTwist u v r (((v / e) * g₁.snd.val : ℕ) : ZMod v) : ZMod u) *
                (((u / d) * g₂.fst.val : ℕ) : ZMod u)
          have htw_u : (metacyclicTwist u v r (((v / e) * g₁.snd.val : ℕ) : ZMod v) : ZMod u) =
              ((r ^ ((v / e) * g₁.snd.val) : (ZMod u)ˣ) : ZMod u) := by
            rw [metacyclicTwist_natCast hrv hv]
          have htw_d : metacyclicTwist d e r' g₁.snd =
              ZMod.unitsMap hd (r ^ ((v / e) * g₁.snd.val)) := by
            rw [metacyclicTwist_eq hr'_e he_pos]
            change ((ZMod.unitsMap hd r) ^ (v / e)) ^ g₁.snd.val = _
            rw [← pow_mul, ← map_pow]
          have hmod_r : ((metacyclicTwist d e r' g₁.snd : ZMod d).val) % d =
              ((r ^ ((v / e) * g₁.snd.val) : (ZMod u)ˣ) : ZMod u).val % d := by
            rw [htw_d]
            have hcast : ((ZMod.unitsMap hd (r ^ ((v / e) * g₁.snd.val)) : (ZMod d)ˣ) : ZMod d) =
                ((((r ^ ((v / e) * g₁.snd.val) : (ZMod u)ˣ) : ZMod u).val : ℕ) : ZMod d) := by
              simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass]
              have hv1 : ((r ^ ((v / e) * g₁.snd.val) : (ZMod u)ˣ) : ZMod u) =
                  ((((r ^ ((v / e) * g₁.snd.val) : (ZMod u)ˣ) : ZMod u).val : ℕ) : ZMod u) :=
                (ZMod.natCast_zmod_val _).symm
              conv_lhs => rw [hv1, map_natCast]
            rw [hcast, ZMod.val_natCast, Nat.mod_mod]
          rw [htw_u]
          have hmod_fst : (g₁ * g₂).fst.val % d =
              (g₁.fst.val + ((r ^ ((v / e) * g₁.snd.val) : (ZMod u)ˣ) : ZMod u).val * g₂.fst.val) % d := by
            simp only [coprimeMetacyclic_mul_fst, ZMod.val_add, ZMod.val_mul, Nat.mod_mod]
            rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, hmod_r, ← Nat.mul_mod, ← Nat.add_mod]
          rw [zmod_cast_mul_div_of_modEq hd hmod_fst]
          have hcast_r : ((r ^ ((v / e) * g₁.snd.val) : (ZMod u)ˣ) : ZMod u) =
              ((((r ^ ((v / e) * g₁.snd.val) : (ZMod u)ˣ) : ZMod u).val : ℕ) : ZMod u) :=
            (ZMod.natCast_zmod_val _).symm
          conv_rhs => rw [hcast_r]
          push_cast
          ring
        · change (((v / e) * (g₁.snd + g₂.snd).val : ℕ) : ZMod v) =
            (((v / e) * g₁.snd.val : ℕ) : ZMod v) + (((v / e) * g₂.snd.val : ℕ) : ZMod v)
          have hmod : (g₁.snd + g₂.snd).val % e = (g₁.snd.val + g₂.snd.val) % e := by
            rw [ZMod.val_add, Nat.mod_mod]
          rw [zmod_cast_mul_div_of_modEq he hmod]
          push_cast
          ring }

private theorem card_standardSubgroup {u v d e : ℕ} {r : (ZMod u)ˣ}
    (hu : 0 < u) (hv : 0 < v) (hrv : r ^ v = 1) (hd : d ∣ u) (he : e ∣ v) :
    Nat.card (standardSubgroup (r := r) hu hv hd he) = d * e := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hu
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he hv
  have : NeZero d := ⟨hd_pos.ne'⟩
  have : NeZero e := ⟨he_pos.ne'⟩
  rw [← Nat.card_congr (standardSubgroupMulEquiv hu hv hrv hd he).toEquiv,
    Nat.card_eq_fintype_card, card_coprimeMetacyclic]

private theorem activePrimes_subset (u v : ℕ) (r : (ZMod u)ˣ) (e : ℕ) :
    activePrimes u v r e ⊆ u.primeFactors := by
  classical
  exact Finset.filter_subset _ _

private theorem activePart_pos {u v : ℕ} {r : (ZMod u)ˣ} (e : ℕ) :
    0 < activePart u v r e :=
  prod_primeFactors_subset_pos u (activePrimes u v r e) (activePrimes_subset u v r e)

private theorem centralPart_pos {u v : ℕ} {r : (ZMod u)ˣ} (e : ℕ) :
    0 < centralPart u v r e :=
  prod_primeFactors_subset_pos u _ Finset.sdiff_subset

private theorem centralPart_mul_activePart {u v : ℕ} (hu : 0 < u) {r : (ZMod u)ˣ} (e : ℕ) :
    centralPart u v r e * activePart u v r e = u :=
  prod_primeFactors_filter_mul_sdiff u hu (activePrimes u v r e) (activePrimes_subset u v r e)

private theorem coprime_centralPart_activePart (u v : ℕ) (r : (ZMod u)ˣ) (e : ℕ) :
    Nat.Coprime (centralPart u v r e) (activePart u v r e) :=
  coprime_prod_primeFactors_sdiff u (activePrimes u v r e) (activePrimes_subset u v r e)

private theorem activePart_dvd {u v : ℕ} (hu : 0 < u) {r : (ZMod u)ˣ} (e : ℕ) :
    activePart u v r e ∣ u :=
  prod_primeFactors_subset_dvd hu (activePrimes u v r e) (activePrimes_subset u v r e)

private theorem centralPart_dvd {u v : ℕ} (hu : 0 < u) {r : (ZMod u)ˣ} (e : ℕ) :
    centralPart u v r e ∣ u :=
  prod_primeFactors_subset_dvd hu _ Finset.sdiff_subset

private theorem gcd_activePart_eq_prod {u v d : ℕ} (hu : 0 < u) {r : (ZMod u)ˣ} (e : ℕ)
    (hd : d ∣ u) :
    Nat.gcd d (activePart u v r e) =
      ∏ p ∈ (activePrimes u v r e).filter (· ∣ d), p ^ d.factorization p := by
  classical
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hu
  have hact_pos : 0 < activePart u v r e := activePart_pos e
  have hgcd_pos : 0 < Nat.gcd d (activePart u v r e) := Nat.gcd_pos_of_pos_left _ hd_pos
  have hT_sub : (activePrimes u v r e).filter (· ∣ d) ⊆ d.primeFactors := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp_prime := Nat.prime_of_mem_primeFactors (activePrimes_subset u v r e hp'.1)
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp'.2, hd_pos.ne'⟩
  have hprod_pos : 0 < ∏ p ∈ (activePrimes u v r e).filter (· ∣ d), p ^ d.factorization p :=
    prod_primeFactors_subset_pos d _ hT_sub
  refine Nat.eq_of_factorization_eq hgcd_pos.ne' hprod_pos.ne' fun p => ?_
  rw [Nat.factorization_gcd hd_pos.ne' hact_pos.ne', Finsupp.inf_apply]
  have hfac_prod : ∀ (S : Finset ℕ) (f : ℕ → ℕ), (∀ q ∈ S, q.Prime) →
      (∏ q ∈ S, q ^ f q).factorization p = if p ∈ S then f p else 0 := by
    intro S f hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert q s hq ih =>
      have hq_prime : q.Prime := hS q (Finset.mem_insert_self q s)
      have hs_prime : ∀ x ∈ s, x.Prime := fun x hx => hS x (Finset.mem_insert_of_mem hx)
      have hs_pos : 0 < ∏ x ∈ s, x ^ f x := Finset.prod_pos fun x hx => pow_pos (hs_prime x hx).pos _
      rw [Finset.prod_insert hq, Nat.factorization_mul (pow_ne_zero _ hq_prime.ne_zero) hs_pos.ne',
        Finsupp.add_apply, hq_prime.factorization_pow, Finsupp.single_apply, ih hs_prime]
      by_cases hpq : q = p
      · subst hpq
        simp [hq]
      · simp [hpq, Ne.symm hpq]
  rw [hfac_prod _ _ (fun q hq => Nat.prime_of_mem_primeFactors (activePrimes_subset u v r e (Finset.mem_filter.mp hq).1))]
  have hact_fac : (activePart u v r e).factorization p =
      if p ∈ activePrimes u v r e then u.factorization p else 0 :=
    hfac_prod _ _ (fun q hq => Nat.prime_of_mem_primeFactors (activePrimes_subset u v r e hq))
  rw [hact_fac]
  by_cases hp_act : p ∈ activePrimes u v r e
  · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (activePrimes_subset u v r e hp_act)
    have hle : d.factorization p ≤ u.factorization p :=
      (Nat.factorization_le_iff_dvd hd_pos.ne' hu.ne').mpr hd p
    simp only [hp_act, ↓reduceIte, inf_eq_left.mpr hle, Finset.mem_filter, true_and]
    by_cases hpd : p ∣ d
    · simp [hpd]
    · simp only [hpd, ↓reduceIte]
      exact Nat.factorization_eq_zero_of_not_dvd hpd
  · simp [hp_act]

private theorem unitsMap_pow_centralPart_eq_one {u v : ℕ} (hu : 0 < u) (hcop : Nat.Coprime u v)
    {r : (ZMod u)ˣ} (hrv : r ^ v = 1) (e : ℕ) :
    ZMod.unitsMap (centralPart_dvd (v := v) (r := r) hu e) (r ^ (v / e)) = 1 := by
  have hc_pos : 0 < centralPart u v r e := centralPart_pos e
  have hcop_c : Nat.Coprime (centralPart u v r e) v :=
    hcop.coprime_dvd_left (centralPart_dvd (v := v) (r := r) hu e)
  have hpow : (ZMod.unitsMap (centralPart_dvd (v := v) (r := r) hu e) (r ^ (v / e))) ^ v = 1 := by
    rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hrv, one_pow, map_one]
  refine zmod_eq_one_of_forall_prime hc_pos hcop_c hpow fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpc : p ∣ centralPart u v r e := Nat.dvd_of_mem_primeFactors hp
  have hpu : p ∣ u := hpc.trans (centralPart_dvd (v := v) (r := r) hu e)
  have hp_mem : p ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpu, hu.ne'⟩
  have hp_not_act : p ∉ activePrimes u v r e := by
    intro hmem
    have hpa : p ∣ activePart u v r e := dvd_trans
      (dvd_pow_self p (Nat.pos_iff_ne_zero.mp ((hp_prime.dvd_iff_one_le_factorization hu.ne').mp hpu)))
      (Finset.dvd_prod_of_mem _ hmem)
    exact hp_prime.not_dvd_one
      ((coprime_centralPart_activePart u v r e).gcd_eq_one ▸ Nat.dvd_gcd hpc hpa)
  have hdvd_ve : primeActionOrder u r p ∣ v / e := by
    by_contra hndvd
    exact hp_not_act (Finset.mem_filter.mpr ⟨hp_mem, hndvd⟩)
  rw [zmod_unitsMap_apply_comp, map_pow]
  rw [primeActionOrder_of_dvd hpu] at hdvd_ve
  exact orderOf_dvd_iff_pow_eq_one.mp hdvd_ve

private theorem isUnit_one_sub_unitsMap_pow_activePart {u v : ℕ} (hu : 0 < u)
    {r : (ZMod u)ˣ} (e : ℕ) :
    IsUnit (1 - (ZMod.unitsMap (activePart_dvd (v := v) (r := r) hu e) (r ^ (v / e)) :
      ZMod (activePart u v r e))) := by
  have ha_pos : 0 < activePart u v r e := activePart_pos e
  have hunit_sub : IsUnit ((ZMod.unitsMap (activePart_dvd (v := v) (r := r) hu e) (r ^ (v / e)) :
      ZMod (activePart u v r e)) - 1) := by
    refine isUnit_sub_one_of_forall_prime ha_pos fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpa : p ∣ activePart u v r e := Nat.dvd_of_mem_primeFactors hp
    have hpu : p ∣ u := hpa.trans (activePart_dvd (v := v) (r := r) hu e)
    have hp_mem : p ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpu, hu.ne'⟩
    have hp_in_act : p ∈ activePrimes u v r e := by
      by_contra hnot
      have hpc : p ∣ centralPart u v r e := dvd_trans
        (dvd_pow_self p (Nat.pos_iff_ne_zero.mp ((hp_prime.dvd_iff_one_le_factorization hu.ne').mp hpu)))
        (Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨hp_mem, hnot⟩))
      exact hp_prime.not_dvd_one
        ((coprime_centralPart_activePart u v r e).gcd_eq_one ▸ Nat.dvd_gcd hpc hpa)
    have hndvd : ¬ primeActionOrder u r p ∣ v / e := (Finset.mem_filter.mp hp_in_act).2
    rw [zmod_unitsMap_apply_comp, map_pow]
    intro h1
    apply hndvd
    rw [primeActionOrder_of_dvd hpu]
    exact orderOf_dvd_of_pow_eq_one h1
  have hneg : 1 - (ZMod.unitsMap (activePart_dvd (v := v) (r := r) hu e) (r ^ (v / e)) :
        ZMod (activePart u v r e)) =
      -((ZMod.unitsMap (activePart_dvd (v := v) (r := r) hu e) (r ^ (v / e)) :
        ZMod (activePart u v r e)) - 1) := by ring
  rw [hneg]
  exact hunit_sub.neg

/-- Exact parametrization of all subgroups of `CoprimeMetacyclic u v r` by triples `(d, e, c)`,
where `d ∣ u`, `e ∣ v`, and `c ∈ ZMod (activePart u v r e / gcd d (activePart u v r e))`. -/
private theorem exists_subgroup_equiv_coprimeMetacyclic {u v : ℕ} {r : (ZMod u)ˣ}
    (hu : 0 < u) (hv : 0 < v) (hcop : Nat.Coprime u v) (hrv : r ^ v = 1) :
    ∃ (eqv : Subgroup (CoprimeMetacyclic u v r) ≃
      Σ de : {d : ℕ // d ∈ u.divisors} × {e : ℕ // e ∈ v.divisors},
        ZMod (activePart u v r de.2.1 / Nat.gcd de.1.1 (activePart u v r de.2.1))),
      ∀ H : Subgroup (CoprimeMetacyclic u v r),
        Nonempty (H ≃*
          CoprimeMetacyclic (eqv H).1.1.1 (eqv H).1.2.1
            ((ZMod.unitsMap (Nat.dvd_of_mem_divisors (eqv H).1.1.2) r) ^ (v / (eqv H).1.2.1))) := by
  have : NeZero u := ⟨hu.ne'⟩
  have : NeZero v := ⟨hv.ne'⟩
  let G := CoprimeMetacyclic u v r
  let Usub : Subgroup G :=
    { carrier := {g | g.snd = 0}
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb => by
        change a.snd = 0 at ha
        change b.snd = 0 at hb
        change a.snd + b.snd = 0
        rw [ha, hb, add_zero]
      inv_mem' := fun {a} ha => by
        change a.snd = 0 at ha
        change -a.snd = 0
        rw [ha, neg_zero] }
  let eU : Usub ≃* Multiplicative (ZMod u) :=
    { toFun := fun g => Multiplicative.ofAdd g.1.fst
      invFun := fun a => ⟨⟨Multiplicative.toAdd a, 0⟩, rfl⟩
      left_inv := fun ⟨⟨a, b⟩, hb⟩ => by
        change b = 0 at hb
        apply Subtype.ext; apply CoprimeMetacyclic.ext
        · rfl
        · exact hb.symm
      right_inv := fun _ => rfl
      map_mul' := fun ⟨⟨a₁, b₁⟩, hb₁⟩ ⟨⟨a₂, b₂⟩, _⟩ => by
        change b₁ = 0 at hb₁
        change Multiplicative.ofAdd (a₁ + (metacyclicTwist u v r b₁ : ZMod u) * a₂) =
          Multiplicative.ofAdd (a₁ + a₂)
        rw [hb₁, metacyclicTwist_zero, Units.val_one, one_mul] }
  let projV : G →* Multiplicative (ZMod v) :=
    { toFun := fun g => Multiplicative.ofAdd g.snd
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hker_projV : projV.ker = Usub := by
    ext g
    simp [projV, Usub]
  have hmem_U : ∀ (H : Subgroup G) (a : ZMod u),
      (⟨a, 0⟩ : G) ∈ H ↔ (u / Nat.card (H ⊓ Usub : Subgroup G)) ∣ a.val := by
    intro H a
    let K : Subgroup (Multiplicative (ZMod u)) := (H.subgroupOf Usub).map eU.toMonoidHom
    have hcard_K : Nat.card K = Nat.card (H ⊓ Usub : Subgroup G) := by
      have he1 : (H.subgroupOf Usub) ≃* K := Subgroup.equivMapOfInjective _ _ eU.injective
      have he2 : (H ⊓ Usub : Subgroup G) ≃* (H.subgroupOf Usub) :=
        { toFun := fun g => ⟨⟨g.1, g.2.2⟩, g.2.1⟩
          invFun := fun g => ⟨g.1.1, g.2, g.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      rw [← Nat.card_congr he1.toEquiv, ← Nat.card_congr he2.toEquiv]
    have hiff : (⟨a, 0⟩ : G) ∈ H ↔ Multiplicative.ofAdd a ∈ K := by
      simp only [K, Subgroup.mem_map, Subgroup.mem_subgroupOf]
      constructor
      · intro ha
        exact ⟨⟨⟨a, 0⟩, rfl⟩, ha, rfl⟩
      · rintro ⟨⟨⟨a', b'⟩, hb'⟩, hmem, heq⟩
        have ha' : a' = a := Multiplicative.ofAdd.injective heq
        subst ha'
        have hb0 : b' = 0 := hb'
        subst hb0
        exact hmem
    rw [hiff, mem_subgroup_zmod_iff_dvd_val hu K, hcard_K, toAdd_ofAdd]
  have hcard_H : ∀ H : Subgroup G,
      Nat.card H = Nat.card (H ⊓ Usub : Subgroup G) * Nat.card (H.map projV : Subgroup (Multiplicative (ZMod v))) := by
    intro H
    let f : H →* Multiplicative (ZMod v) := projV.domRestrict H
    have hrange : f.range = H.map projV := by
      ext y
      simp [f, Subgroup.mem_map]
    have hker : Nat.card f.ker = Nat.card (H ⊓ Usub : Subgroup G) := by
      let eK : f.ker ≃ (H ⊓ Usub : Subgroup G) :=
        { toFun := fun g => ⟨g.1.1, g.1.2, by
            have hg : projV g.1.1 = 1 := g.2
            exact Multiplicative.ofAdd.injective hg⟩
          invFun := fun g => ⟨⟨g.1, g.2.1⟩, by
            show Multiplicative.ofAdd g.1.snd = 1
            have hg : g.1.snd = 0 := g.2.2
            rw [hg]; rfl⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Nat.card_congr eK
    have hlag := Subgroup.card_mul_index f.ker
    rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,
      hrange, hker] at hlag
    exact hlag.symm
  -- Helper constructing the conjugating element `x_c` for `(d, e, c)`
  let conjElem : ∀ (d e : ℕ), d ∈ u.divisors → e ∈ v.divisors →
      ZMod (activePart u v r e / Nat.gcd d (activePart u v r e)) → ZMod u :=
    fun d e _ _ c =>
      let crt := ZMod.chineseRemainder (coprime_centralPart_activePart u v r e)
      let w := (isUnit_one_sub_unitsMap_pow_activePart (v := v) hu (r := r) e).unit
      let xmul : ZMod (centralPart u v r e * activePart u v r e) :=
        crt.symm (0, ((w⁻¹ : (ZMod (activePart u v r e))ˣ) : ZMod (activePart u v r e)) *
          (c.val : ZMod (activePart u v r e)))
      (ZMod.castHom (by rw [centralPart_mul_activePart hu e]) (ZMod u)) xmul
  have hconjElem_prop : ∀ (d e : ℕ) (hd : d ∈ u.divisors) (he : e ∈ v.divisors)
      (c : ZMod (activePart u v r e / Nat.gcd d (activePart u v r e))),
      let x := conjElem d e hd he c
      let s := (1 - (metacyclicTwist u v r ((v / e : ℕ) : ZMod v) : ZMod u)) * x
      (centralPart u v r e ∣ s.val) ∧
        (s.val % (activePart u v r e / Nat.gcd d (activePart u v r e)) = c.val) := by
    intro d e hd he c
    dsimp only [conjElem]
    let u₀ := centralPart u v r e
    let u₁ := activePart u v r e
    have hu₀_pos : 0 < u₀ := centralPart_pos e
    have hu₁_pos : 0 < u₁ := activePart_pos e
    have hmul : u₀ * u₁ = u := centralPart_mul_activePart hu e
    have hcop01 : Nat.Coprime u₀ u₁ := coprime_centralPart_activePart u v r e
    have : NeZero u₀ := ⟨hu₀_pos.ne'⟩
    have : NeZero u₁ := ⟨hu₁_pos.ne'⟩
    have : NeZero (u₀ * u₁) := ⟨(Nat.mul_pos hu₀_pos hu₁_pos).ne'⟩
    let crt := ZMod.chineseRemainder hcop01
    let w : (ZMod u₁)ˣ := (isUnit_one_sub_unitsMap_pow_activePart (v := v) hu (r := r) e).unit
    let xmul : ZMod (u₀ * u₁) := crt.symm (0, ((w⁻¹ : (ZMod u₁)ˣ) : ZMod u₁) * (c.val : ZMod u₁))
    let x : ZMod u := ZMod.castHom (by rw [hmul]) (ZMod u) xmul
    let s : ZMod u := (1 - (metacyclicTwist u v r ((v / e : ℕ) : ZMod v) : ZMod u)) * x
    have htw : (metacyclicTwist u v r ((v / e : ℕ) : ZMod v) : ZMod u) =
        ((r ^ (v / e) : (ZMod u)ˣ) : ZMod u) := by
      rw [metacyclicTwist_natCast hrv hv]
    have hs_cast0 : ZMod.castHom (centralPart_dvd hu e) (ZMod u₀) s = 0 := by
      change ZMod.castHom (centralPart_dvd hu e) (ZMod u₀)
        ((1 - (metacyclicTwist u v r ((v / e : ℕ) : ZMod v) : ZMod u)) * x) = 0
      rw [map_mul]
      have hx0 : ZMod.castHom (centralPart_dvd hu e) (ZMod u₀) x = 0 := by
        have hcomp : ZMod.castHom (centralPart_dvd hu e) (ZMod u₀) x =
            ZMod.castHom (dvd_mul_right u₀ u₁) (ZMod u₀) xmul := by
          change ((ZMod.castHom (centralPart_dvd hu e) (ZMod u₀)).comp
            (ZMod.castHom (by rw [hmul]) (ZMod u))) xmul = _
          rw [ZMod.castHom_comp]
        rw [hcomp]
        have h1 : ZMod.castHom (dvd_mul_right u₀ u₁) (ZMod u₀) xmul = (crt xmul).1 := by
          simp [crt, ZMod.chineseRemainder]
        rw [h1]
        simp [xmul]
      rw [hx0, mul_zero]
    have hs_cast1 : ZMod.castHom (activePart_dvd hu e) (ZMod u₁) s = (c.val : ZMod u₁) := by
      change ZMod.castHom (activePart_dvd hu e) (ZMod u₁)
        ((1 - (metacyclicTwist u v r ((v / e : ℕ) : ZMod v) : ZMod u)) * x) = (c.val : ZMod u₁)
      rw [htw, map_mul, map_sub, map_one]
      have hx1 : ZMod.castHom (activePart_dvd hu e) (ZMod u₁) x =
          ((w⁻¹ : (ZMod u₁)ˣ) : ZMod u₁) * (c.val : ZMod u₁) := by
        have hcomp : ZMod.castHom (activePart_dvd hu e) (ZMod u₁) x =
            ZMod.castHom (dvd_mul_left u₁ u₀) (ZMod u₁) xmul := by
          change ((ZMod.castHom (activePart_dvd hu e) (ZMod u₁)).comp
            (ZMod.castHom (by rw [hmul]) (ZMod u))) xmul = _
          rw [ZMod.castHom_comp]
        rw [hcomp]
        have h1 : ZMod.castHom (dvd_mul_left u₁ u₀) (ZMod u₁) xmul = (crt xmul).2 := by
          simp [crt, ZMod.chineseRemainder]
        rw [h1]
        simp [xmul]
      have hw_val : (1 - ZMod.castHom (activePart_dvd hu e) (ZMod u₁) ((r ^ (v / e) : (ZMod u)ˣ) : ZMod u)) =
          (w : ZMod u₁) := by
        have hw0 : (w : ZMod u₁) =
            1 - (ZMod.unitsMap (activePart_dvd (v := v) (r := r) hu e) (r ^ (v / e)) : ZMod u₁) :=
          IsUnit.unit_spec (isUnit_one_sub_unitsMap_pow_activePart (v := v) hu (r := r) e)
        rw [hw0]
        rfl
      rw [hx1, hw_val, ← mul_assoc, Units.mul_inv, one_mul]
    have hdvd0 : u₀ ∣ s.val := by
      have hval : s = (s.val : ZMod u) := (ZMod.natCast_zmod_val s).symm
      rw [hval, map_natCast, ZMod.natCast_eq_zero_iff] at hs_cast0
      exact hs_cast0
    have hmod1 : s.val % (u₁ / Nat.gcd d u₁) = c.val := by
      have hd1_dvd : Nat.gcd d u₁ ∣ u₁ := Nat.gcd_dvd_right d u₁
      have hq_dvd : u₁ / Nat.gcd d u₁ ∣ u₁ := Nat.div_dvd_of_dvd hd1_dvd
      have hq_pos : 0 < u₁ / Nat.gcd d u₁ :=
        Nat.div_pos (Nat.le_of_dvd hu₁_pos hd1_dvd) (Nat.gcd_pos_of_pos_right d hu₁_pos)
      have : NeZero (u₁ / Nat.gcd d u₁) := ⟨hq_pos.ne'⟩
      have hval : s = (s.val : ZMod u) := (ZMod.natCast_zmod_val s).symm
      rw [hval, map_natCast] at hs_cast1
      have hcast_q := congrArg (ZMod.castHom hq_dvd (ZMod (u₁ / Nat.gcd d u₁))) hs_cast1
      rw [map_natCast, map_natCast] at hcast_q
      have hval_q := congrArg ZMod.val hcast_q
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt c.val_lt] at hval_q
      exact hval_q
    exact ⟨hdvd0, hmod1⟩
  let Idx := Σ de : {d : ℕ // d ∈ u.divisors} × {e : ℕ // e ∈ v.divisors},
      ZMod (activePart u v r de.2.1 / Nat.gcd de.1.1 (activePart u v r de.2.1))
  let fromIdx : Idx → Subgroup G := fun ⟨⟨⟨d, hd⟩, ⟨e, he⟩⟩, c⟩ =>
    (standardSubgroup (r := r) hu hv (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he)).map
      (MulAut.conj (⟨conjElem d e hd he c, 0⟩ : G)).toMonoidHom
  -- Key properties of every subgroup `H : Subgroup G`
  have hH_d_mem : ∀ H : Subgroup G, Nat.card (H ⊓ Usub : Subgroup G) ∈ u.divisors := by
    intro H
    rw [Nat.mem_divisors]
    refine ⟨?_, hu.ne'⟩
    have hdvd : Nat.card (H ⊓ Usub : Subgroup G) ∣ Nat.card Usub :=
      Subgroup.card_dvd_of_le inf_le_right
    rwa [Nat.card_congr eU.toEquiv, Nat.card_eq_fintype_card (α := Multiplicative (ZMod u)),
      Fintype.card_multiplicative, ZMod.card] at hdvd
  have hH_e_mem : ∀ H : Subgroup G,
      Nat.card (H.map projV : Subgroup (Multiplicative (ZMod v))) ∈ v.divisors := by
    intro H
    rw [Nat.mem_divisors]
    refine ⟨?_, hv.ne'⟩
    have hdvd := Subgroup.card_subgroup_dvd_card (H.map projV)
    rwa [Nat.card_eq_fintype_card (α := Multiplicative (ZMod v)),
      Fintype.card_multiplicative, ZMod.card] at hdvd
  have hH_exists_lift : ∀ H : Subgroup G,
      ∃ a : ZMod u, (⟨a, ((v / Nat.card (H.map projV) : ℕ) : ZMod v)⟩ : G) ∈ H := by
    intro H
    let e := Nat.card (H.map projV : Subgroup (Multiplicative (ZMod v)))
    have he_dvd : e ∣ v := Nat.dvd_of_mem_divisors (hH_e_mem H)
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hv
    have hve_lt : v / e < v ∨ e = 1 := by
      by_cases he1 : e = 1
      · exact Or.inr he1
      · exact Or.inl (Nat.div_lt_self hv (by omega))
    have hmemV : Multiplicative.ofAdd ((v / e : ℕ) : ZMod v) ∈ H.map projV := by
      rw [mem_subgroup_zmod_iff_dvd_val hv (H.map projV), toAdd_ofAdd]
      rcases hve_lt with hlt | he1
      · rw [ZMod.val_natCast_of_lt hlt]
      · simp [he1]
    rw [Subgroup.mem_map] at hmemV
    obtain ⟨g, hgH, hge⟩ := hmemV
    have hgsnd : g.snd = ((v / e : ℕ) : ZMod v) := Multiplicative.ofAdd.injective hge
    refine ⟨g.fst, ?_⟩
    have hg_eq : (⟨g.fst, ((v / e : ℕ) : ZMod v)⟩ : G) = g :=
      CoprimeMetacyclic.ext rfl hgsnd.symm
    exact hg_eq.symm ▸ hgH
  have hH_lift_central : ∀ (H : Subgroup G) (a : ZMod u),
      let d := Nat.card (H ⊓ Usub : Subgroup G)
      let e := Nat.card (H.map projV : Subgroup (Multiplicative (ZMod v)))
      (⟨a, ((v / e : ℕ) : ZMod v)⟩ : G) ∈ H →
        (centralPart u v r e / Nat.gcd d (centralPart u v r e)) ∣ a.val := by
    intro H a d e haH
    have hd_dvd : d ∣ u := Nat.dvd_of_mem_divisors (hH_d_mem H)
    have he_dvd : e ∣ v := Nat.dvd_of_mem_divisors (hH_e_mem H)
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hu
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hv
    set u₀ := centralPart u v r e
    set u₁ := activePart u v r e
    have hu₀_pos : 0 < u₀ := centralPart_pos e
    have hu₀_dvd : u₀ ∣ u := centralPart_dvd hu e
    have hcop01 : Nat.Coprime u₀ u₁ := coprime_centralPart_activePart u v r e
    have hmul_u : u₀ * u₁ = u := centralPart_mul_activePart hu e
    have hd_eq : Nat.gcd d u₀ * Nat.gcd d u₁ = d := by
      rw [← Nat.Coprime.gcd_mul d hcop01, hmul_u, Nat.gcd_eq_left hd_dvd]
    have hpowH : (⟨a, ((v / e : ℕ) : ZMod v)⟩ : G) ^ e ∈ H := H.pow_mem haH e
    have hsnd0 : e • ((v / e : ℕ) : ZMod v) = 0 := by
      rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' he_dvd, ZMod.natCast_self]
    rw [coprimeMetacyclic_pow, hsnd0] at hpowH
    have hdvd_ud : (u / d) ∣
        (a * ∑ i ∈ Finset.range e,
          (metacyclicTwist u v r ((v / e : ℕ) : ZMod v) : ZMod u) ^ i).val :=
      (hmem_U H _).mp hpowH
    have hq0_dvd_ud : (u₀ / Nat.gcd d u₀) ∣ (u / d) := by
      have hd0_dvd : Nat.gcd d u₀ ∣ u₀ := Nat.gcd_dvd_right d u₀
      have hd1_dvd : Nat.gcd d u₁ ∣ u₁ := Nat.gcd_dvd_right d u₁
      have hmul_q : (u₀ / Nat.gcd d u₀) * (u₁ / Nat.gcd d u₁) = u / d := by
        apply Nat.eq_of_mul_eq_mul_right hd_pos
        calc
          (u₀ / Nat.gcd d u₀) * (u₁ / Nat.gcd d u₁) * d
            = (u₀ / Nat.gcd d u₀) * (u₁ / Nat.gcd d u₁) * (Nat.gcd d u₀ * Nat.gcd d u₁) := by
              rw [hd_eq]
          _ = ((u₀ / Nat.gcd d u₀) * Nat.gcd d u₀) * ((u₁ / Nat.gcd d u₁) * Nat.gcd d u₁) := by ring
          _ = u₀ * u₁ := by rw [Nat.div_mul_cancel hd0_dvd, Nat.div_mul_cancel hd1_dvd]
          _ = u := hmul_u
          _ = (u / d) * d := (Nat.div_mul_cancel hd_dvd).symm
      exact ⟨u₁ / Nat.gcd d u₁, hmul_q.symm⟩
    have hdvd_q0 : (u₀ / Nat.gcd d u₀) ∣
        (a * ∑ i ∈ Finset.range e,
          (metacyclicTwist u v r ((v / e : ℕ) : ZMod v) : ZMod u) ^ i).val :=
      hq0_dvd_ud.trans hdvd_ud
    -- Evaluate modulo `u₀`
    have : NeZero u₀ := ⟨hu₀_pos.ne'⟩
    have hsum_u0 : ZMod.castHom hu₀_dvd (ZMod u₀)
        (∑ i ∈ Finset.range e, (metacyclicTwist u v r ((v / e : ℕ) : ZMod v) : ZMod u) ^ i) =
        (e : ZMod u₀) := by
      rw [metacyclicTwist_natCast hrv hv, map_sum]
      have hterm : ∀ i ∈ Finset.range e,
          ZMod.castHom hu₀_dvd (ZMod u₀) (((r ^ (v / e) : (ZMod u)ˣ) : ZMod u) ^ i) = 1 := by
        intro i _
        rw [map_pow]
        have h1 : ZMod.castHom hu₀_dvd (ZMod u₀) ((r ^ (v / e) : (ZMod u)ˣ) : ZMod u) = 1 := by
          have h := congrArg Units.val (unitsMap_pow_centralPart_eq_one hu hcop hrv e)
          simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one] at h
          exact h
        rw [h1, one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hq0_dvd_u0 : (u₀ / Nat.gcd d u₀) ∣ u₀ := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d u₀)
    have hq0_pos : 0 < u₀ / Nat.gcd d u₀ :=
      Nat.div_pos (Nat.le_of_dvd hu₀_pos (Nat.gcd_dvd_right d u₀)) (Nat.gcd_pos_of_pos_right d hu₀_pos)
    have : NeZero (u₀ / Nat.gcd d u₀) := ⟨hq0_pos.ne'⟩
    have hzero_q0 : (((a.val * e : ℕ)) : ZMod (u₀ / Nat.gcd d u₀)) = 0 := by
      have h1 : ZMod.castHom (hq0_dvd_u0.trans hu₀_dvd) (ZMod (u₀ / Nat.gcd d u₀))
          (a * ∑ i ∈ Finset.range e,
            (metacyclicTwist u v r ((v / e : ℕ) : ZMod v) : ZMod u) ^ i) = 0 := by
        have hval : (a * ∑ i ∈ Finset.range e,
            (metacyclicTwist u v r ((v / e : ℕ) : ZMod v) : ZMod u) ^ i) =
          (((a * ∑ i ∈ Finset.range e,
            (metacyclicTwist u v r ((v / e : ℕ) : ZMod v) : ZMod u) ^ i).val : ℕ) : ZMod u) :=
          (ZMod.natCast_zmod_val _).symm
        rw [hval, map_natCast, ZMod.natCast_eq_zero_iff]
        exact hdvd_q0
      have hcomp : ZMod.castHom (hq0_dvd_u0.trans hu₀_dvd) (ZMod (u₀ / Nat.gcd d u₀)) =
          (ZMod.castHom hq0_dvd_u0 (ZMod (u₀ / Nat.gcd d u₀))).comp (ZMod.castHom hu₀_dvd (ZMod u₀)) := by
        rw [ZMod.castHom_comp]
      rw [hcomp, RingHom.comp_apply, map_mul, hsum_u0, map_mul, map_natCast] at h1
      have ha_cast : ZMod.castHom hq0_dvd_u0 (ZMod (u₀ / Nat.gcd d u₀))
          (ZMod.castHom hu₀_dvd (ZMod u₀) a) = (a.val : ZMod (u₀ / Nat.gcd d u₀)) := by
        have hv1 : a = (a.val : ZMod u) := (ZMod.natCast_zmod_val a).symm
        conv_lhs => rw [hv1, map_natCast, map_natCast]
      rw [ha_cast] at h1
      simpa [Nat.cast_mul] using h1
    have hdvd_ae : (u₀ / Nat.gcd d u₀) ∣ a.val * e :=
      (ZMod.natCast_eq_zero_iff _ _).mp hzero_q0
    have hcop_q0_e : Nat.Coprime (u₀ / Nat.gcd d u₀) e :=
      (hcop.coprime_dvd_left (hq0_dvd_u0.trans hu₀_dvd)).coprime_dvd_right he_dvd
    exact hcop_q0_e.dvd_of_dvd_mul_right hdvd_ae
  -- Inverse map `toIdx : Subgroup G → Idx`
  let toIdx : Subgroup G → Idx := fun H =>
    let d := Nat.card (H ⊓ Usub : Subgroup G)
    let e := Nat.card (H.map projV : Subgroup (Multiplicative (ZMod v)))
    let aH := Classical.choose (hH_exists_lift H)
    ⟨⟨⟨d, hH_d_mem H⟩, ⟨e, hH_e_mem H⟩⟩,
      (aH.val : ZMod (activePart u v r e / Nat.gcd d (activePart u v r e)))⟩
  have hfrom_to : ∀ H : Subgroup G, fromIdx (toIdx H) = H := by
    intro H
    let d := Nat.card (H ⊓ Usub : Subgroup G)
    let e := Nat.card (H.map projV : Subgroup (Multiplicative (ZMod v)))
    have hd_mem := hH_d_mem H
    have he_mem := hH_e_mem H
    have hd_dvd : d ∣ u := Nat.dvd_of_mem_divisors hd_mem
    have he_dvd : e ∣ v := Nat.dvd_of_mem_divisors he_mem
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hu
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hv
    let aH := Classical.choose (hH_exists_lift H)
    have haH : (⟨aH, ((v / e : ℕ) : ZMod v)⟩ : G) ∈ H := Classical.choose_spec (hH_exists_lift H)
    set u₀ := centralPart u v r e
    set u₁ := activePart u v r e
    have hu₀_pos : 0 < u₀ := centralPart_pos e
    have hu₁_pos : 0 < u₁ := activePart_pos e
    have hcop01 : Nat.Coprime u₀ u₁ := coprime_centralPart_activePart u v r e
    have hmul_u : u₀ * u₁ = u := centralPart_mul_activePart hu e
    have hd_eq : Nat.gcd d u₀ * Nat.gcd d u₁ = d := by
      rw [← Nat.Coprime.gcd_mul d hcop01, hmul_u, Nat.gcd_eq_left hd_dvd]
    have hq1_pos : 0 < u₁ / Nat.gcd d u₁ :=
      Nat.div_pos (Nat.le_of_dvd hu₁_pos (Nat.gcd_dvd_right d u₁)) (Nat.gcd_pos_of_pos_right d hu₁_pos)
    have : NeZero (u₁ / Nat.gcd d u₁) := ⟨hq1_pos.ne'⟩
    let c : ZMod (u₁ / Nat.gcd d u₁) := (aH.val : ZMod (u₁ / Nat.gcd d u₁))
    let x := conjElem d e hd_mem he_mem c
    let g_c : G := (MulAut.conj (⟨x, 0⟩ : G)) ⟨0, ((v / e : ℕ) : ZMod v)⟩
    have hg_c_eq : g_c = ⟨(1 - (metacyclicTwist u v r ((v / e : ℕ) : ZMod v) : ZMod u)) * x,
        ((v / e : ℕ) : ZMod v)⟩ := by
      change (⟨x, 0⟩ : G) * ⟨0, ((v / e : ℕ) : ZMod v)⟩ * ⟨x, 0⟩⁻¹ = _
      rw [coprimeMetacyclic_conj_fst, zero_add]
    have hg_c_mem : g_c ∈ H := by
      have hprop := hconjElem_prop d e hd_mem he_mem c
      set s := (1 - (metacyclicTwist u v r ((v / e : ℕ) : ZMod v) : ZMod u)) * x
      have hs0 : (u₀ / Nat.gcd d u₀) ∣ s.val :=
        (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d u₀)).trans hprop.1
      have ha0 : (u₀ / Nat.gcd d u₀) ∣ aH.val := hH_lift_central H aH haH
      have hdiff0 : (u₀ / Nat.gcd d u₀) ∣ (s - aH).val := by
        rw [sub_eq_add_neg]
        exact zmod_dvd_val_add hu ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d u₀)).trans (centralPart_dvd hu e))
          hs0 (zmod_dvd_val_neg hu ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d u₀)).trans (centralPart_dvd hu e)) ha0)
      have hdiff1 : (u₁ / Nat.gcd d u₁) ∣ (s - aH).val := by
        have hq1_dvd : u₁ / Nat.gcd d u₁ ∣ u :=
          (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d u₁)).trans (activePart_dvd hu e)
        have hcast : ((s - aH).val : ZMod (u₁ / Nat.gcd d u₁)) = 0 := by
          have h1 : ZMod.castHom hq1_dvd (ZMod (u₁ / Nat.gcd d u₁)) (s - aH) =
              ((s - aH).val : ZMod (u₁ / Nat.gcd d u₁)) := by
            have hv1 : s - aH = ((s - aH).val : ZMod u) := (ZMod.natCast_zmod_val _).symm
            conv_lhs => rw [hv1, map_natCast]
          rw [← h1, map_sub]
          have hs_cast : ZMod.castHom hq1_dvd (ZMod (u₁ / Nat.gcd d u₁)) s = c := by
            have hv1 : s = (s.val : ZMod u) := (ZMod.natCast_zmod_val s).symm
            rw [hv1, map_natCast]
            apply ZMod.val_injective
            rw [ZMod.val_natCast, hprop.2]
          have ha_cast : ZMod.castHom hq1_dvd (ZMod (u₁ / Nat.gcd d u₁)) aH = c := by
            have hv1 : aH = (aH.val : ZMod u) := (ZMod.natCast_zmod_val aH).symm
            rw [hv1, map_natCast]
          rw [hs_cast, ha_cast, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
      have hmul_q : (u₀ / Nat.gcd d u₀) * (u₁ / Nat.gcd d u₁) = u / d := by
        apply Nat.eq_of_mul_eq_mul_right hd_pos
        calc
          (u₀ / Nat.gcd d u₀) * (u₁ / Nat.gcd d u₁) * d
            = (u₀ / Nat.gcd d u₀) * (u₁ / Nat.gcd d u₁) * (Nat.gcd d u₀ * Nat.gcd d u₁) := by
              rw [hd_eq]
          _ = ((u₀ / Nat.gcd d u₀) * Nat.gcd d u₀) * ((u₁ / Nat.gcd d u₁) * Nat.gcd d u₁) := by ring
          _ = u₀ * u₁ := by
              rw [Nat.div_mul_cancel (Nat.gcd_dvd_right d u₀),
                Nat.div_mul_cancel (Nat.gcd_dvd_right d u₁)]
          _ = u := hmul_u
          _ = (u / d) * d := (Nat.div_mul_cancel hd_dvd).symm
      have hcop_q : Nat.Coprime (u₀ / Nat.gcd d u₀) (u₁ / Nat.gcd d u₁) :=
        (hcop01.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d u₀))).coprime_dvd_right
          (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d u₁))
      have hdvd_diff : (u / d) ∣ (s - aH).val := by
        rw [← hmul_q]
        exact hcop_q.mul_dvd_of_dvd_of_dvd hdiff0 hdiff1
      have hmem_diff : (⟨s - aH, 0⟩ : G) ∈ H := (hmem_U H (s - aH)).mpr hdvd_diff
      have hmul_eq : (⟨s - aH, 0⟩ : G) * ⟨aH, ((v / e : ℕ) : ZMod v)⟩ = g_c := by
        rw [hg_c_eq]
        apply CoprimeMetacyclic.ext
        · simp [metacyclicTwist_zero]
        · simp
      rw [← hmul_eq]
      exact H.mul_mem hmem_diff haH
    have hle : fromIdx (toIdx H) ≤ H := by
      intro y hy
      rw [Subgroup.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      have hz_eq : z = ⟨z.fst, 0⟩ * (⟨0, ((v / e : ℕ) : ZMod v)⟩ : G) ^ (z.snd.val / (v / e)) := by
        rw [coprimeMetacyclic_pow_snd_zero]
        apply CoprimeMetacyclic.ext
        · simp [metacyclicTwist_zero]
        · simp only [coprimeMetacyclic_mul_snd, zero_add, nsmul_eq_mul, ← Nat.cast_mul]
          rw [mul_comm (z.snd.val / (v / e)) (v / e), Nat.mul_div_cancel' hz.2, ZMod.natCast_zmod_val]
      rw [hz_eq, map_mul, map_pow]
      have hconj_fst : (MulAut.conj (⟨x, 0⟩ : G)).toMonoidHom ⟨z.fst, 0⟩ = ⟨z.fst, 0⟩ := by
        change (⟨x, 0⟩ : G) * ⟨z.fst, 0⟩ * ⟨x, 0⟩⁻¹ = ⟨z.fst, 0⟩
        rw [coprimeMetacyclic_conj_fst, metacyclicTwist_zero, Units.val_one, sub_self, zero_mul, add_zero]
      have hconj_snd : (MulAut.conj (⟨x, 0⟩ : G)).toMonoidHom ⟨0, ((v / e : ℕ) : ZMod v)⟩ = g_c := rfl
      change (MulAut.conj (⟨x, 0⟩ : G)).toMonoidHom ⟨z.fst, 0⟩ *
        ((MulAut.conj (⟨x, 0⟩ : G)).toMonoidHom ⟨0, ((v / e : ℕ) : ZMod v)⟩) ^ (z.snd.val / (v / e)) ∈ H
      rw [hconj_fst, hconj_snd]
      exact H.mul_mem ((hmem_U H z.fst).mpr hz.1) (H.pow_mem hg_c_mem _)
    have hcard_from : Nat.card (fromIdx (toIdx H)) = Nat.card H := by
      rw [hcard_H H]
      change Nat.card ((standardSubgroup (r := r) hu hv hd_dvd he_dvd).map
        (MulAut.conj (⟨x, 0⟩ : G)).toMonoidHom) = d * e
      rw [← Nat.card_congr (Subgroup.equivMapOfInjective _ _ (MulAut.conj _).injective).toEquiv,
        card_standardSubgroup hu hv hrv hd_dvd he_dvd]
    exact Subgroup.eq_of_le_of_card_ge hle hcard_from.ge
  have hto_from : ∀ p : Idx, toIdx (fromIdx p) = p := by
    rintro ⟨⟨⟨d, hd⟩, ⟨e, he⟩⟩, c⟩
    have hd_dvd : d ∣ u := Nat.dvd_of_mem_divisors hd
    have he_dvd : e ∣ v := Nat.dvd_of_mem_divisors he
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hu
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hv
    let x := conjElem d e hd he c
    let H := fromIdx ⟨⟨⟨d, hd⟩, ⟨e, he⟩⟩, c⟩
    have hHU_eq : (H ⊓ Usub : Subgroup G) = standardSubgroup (r := r) hu hv hd_dvd (one_dvd v) := by
      ext g
      simp only [Subgroup.mem_inf, H, fromIdx, Subgroup.mem_map, standardSubgroup,
        Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq, Usub,
        Nat.div_one]
      constructor
      · rintro ⟨⟨z, ⟨hz1, _⟩, hzg⟩, hgsnd⟩
        have hzsnd : z.snd = 0 := by
          have := congrArg CoprimeMetacyclic.snd hzg
          simpa [MulAut.conj_apply] using this.trans hgsnd
        have hzfst : z.fst = g.fst := by
          have h := congrArg CoprimeMetacyclic.fst hzg
          have hconj : ((MulAut.conj (⟨x, 0⟩ : G)).toMonoidHom z).fst = z.fst := by
            change ((⟨x, 0⟩ : G) * z * ⟨x, 0⟩⁻¹).fst = z.fst
            have hzmk : z = ⟨z.fst, 0⟩ := CoprimeMetacyclic.ext rfl hzsnd
            rw [hzmk, coprimeMetacyclic_conj_fst, metacyclicTwist_zero, Units.val_one, sub_self,
              zero_mul, add_zero]
          rwa [hconj] at h
        refine ⟨hzfst ▸ hz1, ?_⟩
        rw [hgsnd, ZMod.val_zero]
        exact dvd_zero v
      · rintro ⟨hg1, hgv⟩
        have hgsnd : g.snd = 0 := by
          have h0 : g.snd.val = 0 := Nat.eq_zero_of_dvd_of_lt hgv g.snd.val_lt
          exact (ZMod.val_eq_zero _).mp h0
        refine ⟨⟨g, ⟨hg1, by rw [hgsnd, ZMod.val_zero]; exact dvd_zero _⟩, ?_⟩, hgsnd⟩
        change (⟨x, 0⟩ : G) * g * ⟨x, 0⟩⁻¹ = g
        have hgmk : g = ⟨g.fst, 0⟩ := CoprimeMetacyclic.ext rfl hgsnd
        conv_lhs => rw [hgmk]
        rw [coprimeMetacyclic_conj_fst, metacyclicTwist_zero, Units.val_one, sub_self, zero_mul,
          add_zero, ← hgmk]
    have hd_eq' : Nat.card (H ⊓ Usub : Subgroup G) = d := by
      rw [hHU_eq, card_standardSubgroup hu hv hrv hd_dvd (one_dvd v), mul_one]
    have hHV_card : Nat.card (H.map projV : Subgroup (Multiplicative (ZMod v))) = e := by
      have hcardH : Nat.card H = d * e := by
        change Nat.card ((standardSubgroup (r := r) hu hv hd_dvd he_dvd).map
          (MulAut.conj (⟨x, 0⟩ : G)).toMonoidHom) = d * e
        rw [← Nat.card_congr (Subgroup.equivMapOfInjective _ _ (MulAut.conj _).injective).toEquiv,
          card_standardSubgroup hu hv hrv hd_dvd he_dvd]
      have hprod := hcard_H H
      rw [hcardH, hd_eq'] at hprod
      exact (Nat.mul_right_inj hd_pos.ne').mp hprod.symm
    have hde_eq : (⟨⟨Nat.card (H ⊓ Usub : Subgroup G), hH_d_mem H⟩,
        ⟨Nat.card (H.map projV : Subgroup (Multiplicative (ZMod v))), hH_e_mem H⟩⟩ :
        {d : ℕ // d ∈ u.divisors} × {e : ℕ // e ∈ v.divisors}) = ⟨⟨d, hd⟩, ⟨e, he⟩⟩ :=
      Prod.ext (Subtype.ext hd_eq') (Subtype.ext hHV_card)
    refine Sigma.ext hde_eq ?_
    -- Show the `c` components agree (using `heq_of_eqRec_eq` after rewriting `hd_eq'` and `hHV_card`)
    have hgc_mem : (⟨(1 - (metacyclicTwist u v r ((v / e : ℕ) : ZMod v) : ZMod u)) * x,
        ((v / e : ℕ) : ZMod v)⟩ : G) ∈ H := by
      refine ⟨⟨0, ((v / e : ℕ) : ZMod v)⟩, ⟨by simp, ?_⟩, ?_⟩
      · by_cases he1 : e = 1
        · simp [he1]
        · rw [ZMod.val_natCast_of_lt (Nat.div_lt_self hv (by omega))]
      · change (⟨x, 0⟩ : G) * ⟨0, ((v / e : ℕ) : ZMod v)⟩ * ⟨x, 0⟩⁻¹ = _
        rw [coprimeMetacyclic_conj_fst, zero_add]
    have haH := Classical.choose_spec (hH_exists_lift H)
    set aH := Classical.choose (hH_exists_lift H)
    have haH' : (⟨aH, ((v / e : ℕ) : ZMod v)⟩ : G) ∈ H := by
      rw [hHV_card] at haH
      exact haH
    set s := (1 - (metacyclicTwist u v r ((v / e : ℕ) : ZMod v) : ZMod u)) * x
    have hdiff_mem : (⟨aH - s, 0⟩ : G) ∈ H := by
      have hmul : (⟨aH, ((v / e : ℕ) : ZMod v)⟩ : G) * (⟨s, ((v / e : ℕ) : ZMod v)⟩ : G)⁻¹ =
          ⟨aH - s, 0⟩ := by
        apply CoprimeMetacyclic.ext
        · simp only [coprimeMetacyclic_mul_fst, coprimeMetacyclic_inv_fst, mul_neg]
          have h1 : (metacyclicTwist u v r ((v / e : ℕ) : ZMod v) : ZMod u) *
              (metacyclicTwist u v r (-((v / e : ℕ) : ZMod v)) : ZMod u) = 1 := by
            rw [← Units.val_mul, ← metacyclicTwist_add, add_neg_cancel, metacyclicTwist_zero,
              Units.val_one]
          rw [← mul_assoc, h1, one_mul, sub_eq_add_neg]
        · simp
      rw [← hmul]
      exact H.mul_mem haH' (H.inv_mem hgc_mem)
    have hdvd_diff : (u / d) ∣ (aH - s).val := by
      rw [← hd_eq']
      exact (hmem_U H (aH - s)).mp hdiff_mem
    have hq1_pos : 0 < activePart u v r e / Nat.gcd d (activePart u v r e) :=
      Nat.div_pos (Nat.le_of_dvd (activePart_pos e) (Nat.gcd_dvd_right d _))
        (Nat.gcd_pos_of_pos_right d (activePart_pos e))
    have : NeZero (activePart u v r e / Nat.gcd d (activePart u v r e)) := ⟨hq1_pos.ne'⟩
    have hq1_dvd_ud : (activePart u v r e / Nat.gcd d (activePart u v r e)) ∣ (u / d) := by
      have hcop01 := coprime_centralPart_activePart u v r e
      have hmul_u := centralPart_mul_activePart (v := v) hu (r := r) e
      have hd_eq_gcd : Nat.gcd d (centralPart u v r e) * Nat.gcd d (activePart u v r e) = d := by
        rw [← Nat.Coprime.gcd_mul d hcop01, hmul_u, Nat.gcd_eq_left hd_dvd]
      refine ⟨centralPart u v r e / Nat.gcd d (centralPart u v r e), ?_⟩
      apply Nat.eq_of_mul_eq_mul_right hd_pos
      calc
        u / d * d = u := Nat.div_mul_cancel hd_dvd
        _ = centralPart u v r e * activePart u v r e := hmul_u.symm
        _ = ((centralPart u v r e / Nat.gcd d (centralPart u v r e)) *
              Nat.gcd d (centralPart u v r e)) *
            ((activePart u v r e / Nat.gcd d (activePart u v r e)) *
              Nat.gcd d (activePart u v r e)) := by
            rw [Nat.div_mul_cancel (Nat.gcd_dvd_right d _),
              Nat.div_mul_cancel (Nat.gcd_dvd_right d _)]
        _ = (activePart u v r e / Nat.gcd d (activePart u v r e)) *
              (centralPart u v r e / Nat.gcd d (centralPart u v r e)) *
              (Nat.gcd d (centralPart u v r e) * Nat.gcd d (activePart u v r e)) := by ring
        _ = (activePart u v r e / Nat.gcd d (activePart u v r e)) *
              (centralPart u v r e / Nat.gcd d (centralPart u v r e)) * d := by rw [hd_eq_gcd]
    have hq1_dvd_diff : (activePart u v r e / Nat.gcd d (activePart u v r e)) ∣ (aH - s).val :=
      hq1_dvd_ud.trans hdvd_diff
    have haH_eq_c : (aH.val : ZMod (activePart u v r e / Nat.gcd d (activePart u v r e))) = c := by
      have hq1_dvd_u : activePart u v r e / Nat.gcd d (activePart u v r e) ∣ u :=
        hq1_dvd_ud.trans (Nat.div_dvd_of_dvd hd_dvd)
      have h0 : ZMod.castHom hq1_dvd_u (ZMod (activePart u v r e / Nat.gcd d (activePart u v r e)))
          (aH - s) = 0 := by
        have hv1 : aH - s = ((aH - s).val : ZMod u) := (ZMod.natCast_zmod_val _).symm
        rw [hv1, map_natCast, ZMod.natCast_eq_zero_iff]
        exact hq1_dvd_diff
      rw [map_sub, sub_eq_zero] at h0
      have ha_c : ZMod.castHom hq1_dvd_u (ZMod (activePart u v r e / Nat.gcd d (activePart u v r e))) aH =
          (aH.val : ZMod _) := by
        have hv1 : aH = (aH.val : ZMod u) := (ZMod.natCast_zmod_val _).symm
        conv_lhs => rw [hv1, map_natCast]
      have hs_c : ZMod.castHom hq1_dvd_u (ZMod (activePart u v r e / Nat.gcd d (activePart u v r e))) s = c := by
        have hv1 : s = (s.val : ZMod u) := (ZMod.natCast_zmod_val _).symm
        rw [hv1, map_natCast]
        apply ZMod.val_injective
        rw [ZMod.val_natCast, (hconjElem_prop d e hd he c).2]
      rw [ha_c, hs_c] at h0
      exact h0
    have hheq : HEq (aH.val : ZMod (activePart u v r (Nat.card (H.map projV)) /
          Nat.gcd (Nat.card (H ⊓ Usub : Subgroup G)) (activePart u v r (Nat.card (H.map projV)))))
        (aH.val : ZMod (activePart u v r e / Nat.gcd d (activePart u v r e))) := by
      have h1 : activePart u v r (Nat.card (H.map projV)) /
            Nat.gcd (Nat.card (H ⊓ Usub : Subgroup G)) (activePart u v r (Nat.card (H.map projV))) =
          activePart u v r e / Nat.gcd d (activePart u v r e) := by
        rw [hd_eq', hHV_card]
      generalize activePart u v r (Nat.card (H.map projV)) /
          Nat.gcd (Nat.card (H ⊓ Usub : Subgroup G)) (activePart u v r (Nat.card (H.map projV))) = m₁ at h1 ⊢
      subst h1
      rfl
    exact hheq.trans (heq_of_eq haH_eq_c)
  refine ⟨⟨toIdx, fromIdx, hfrom_to, hto_from⟩, fun H => ?_⟩
  have hH_eq : fromIdx (toIdx H) = H := hfrom_to H
  let p := toIdx H
  have hconj_eqv : standardSubgroup (r := r) hu hv
        (Nat.dvd_of_mem_divisors p.1.1.2) (Nat.dvd_of_mem_divisors p.1.2.2) ≃*
      fromIdx p :=
    Subgroup.equivMapOfInjective _ _ (MulAut.conj _).injective
  have hstd_eqv := standardSubgroupMulEquiv (r := r) hu hv hrv
    (Nat.dvd_of_mem_divisors p.1.1.2) (Nat.dvd_of_mem_divisors p.1.2.2)
  exact ⟨((MulEquiv.subgroupCongr hH_eq.symm).trans hconj_eqv.symm).trans hstd_eqv.symm⟩

/-! ### Exact closed-form formula for `gaussFun (CoprimeMetacyclic u v r)` -/

private theorem isCyclic_coprimeMetacyclic_iff {d e : ℕ} {r : (ZMod d)ˣ}
    (hd : 0 < d) (he : 0 < e) (hcop : Nat.Coprime d e) (hre : r ^ e = 1) :
    IsCyclic (CoprimeMetacyclic d e r) ↔ r = 1 := by
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero e := ⟨he.ne'⟩
  constructor
  · intro hcyc
    by_cases he1 : e = 1
    · subst he1
      simpa using hre
    · have hcomm : IsMulCommutative (CoprimeMetacyclic d e r) := inferInstance
      have h := congrArg CoprimeMetacyclic.fst
        (hcomm.is_comm.comm (⟨0, 1⟩ : CoprimeMetacyclic d e r) ⟨1, 0⟩)
      simp only [coprimeMetacyclic_mul_fst, zero_add, metacyclicTwist_one hre he, mul_one,
        metacyclicTwist_zero, Units.val_one, mul_zero, add_zero] at h
      exact Units.ext h
  · intro hr1
    subst hr1
    let eqv : CoprimeMetacyclic d e 1 ≃* Multiplicative (ZMod d) × Multiplicative (ZMod e) :=
      { toFun := fun g => (Multiplicative.ofAdd g.fst, Multiplicative.ofAdd g.snd)
        invFun := fun p => ⟨Multiplicative.toAdd p.1, Multiplicative.toAdd p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun g₁ g₂ => by
          apply Prod.ext
          · change Multiplicative.ofAdd
              (g₁.fst + (metacyclicTwist d e 1 g₁.snd : ZMod d) * g₂.fst) =
              Multiplicative.ofAdd (g₁.fst + g₂.fst)
            simp [metacyclicTwist]
          · rfl }
    rw [isCyclic_iff_of_mulEquiv eqv, Group.isCyclic_prod_iff]
    refine ⟨inferInstance, inferInstance, ?_⟩
    simpa [Nat.card_eq_fintype_card, ZMod.card] using hcop

private theorem sum_totient_filter_primes_dvd (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (a : ℕ → ℕ) (ha : ∀ p ∈ S, 1 ≤ a p) :
    ∀ (P T : Finset ℕ), P ⊆ S → T ⊆ P →
      ∑ d ∈ (∏ p ∈ S, p ^ a p).divisors.filter (fun d => P.filter (· ∣ d) = T), Nat.totient d =
        (∏ p ∈ S \ P, p ^ a p) * (∏ p ∈ T, (p ^ a p - 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro P T hP hT
    have hP0 : P = ∅ := Finset.subset_empty.mp hP
    have hT0 : T = ∅ := Finset.subset_empty.mp (hT.trans hP)
    subst hP0 hT0
    simp
  | insert q s hq ih =>
    intro P T hP hT
    have hq_prime : q.Prime := hS q (Finset.mem_insert_self q s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hqa : 1 ≤ a q := ha q (Finset.mem_insert_self q s)
    have hsa : ∀ p ∈ s, 1 ≤ a p := fun p hp => ha p (Finset.mem_insert_of_mem hp)
    set m := q ^ a q
    set n := ∏ p ∈ s, p ^ a p
    have hm_pos : 0 < m := pow_pos hq_prime.pos (a q)
    have hn_pos : 0 < n := Finset.prod_pos fun p hp => pow_pos (hs_prime p hp).pos (a p)
    have hcop_mn : Nat.Coprime m n := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hqp : q ≠ p := fun h => hq (h ▸ hp)
      exact ((Nat.coprime_primes hq_prime (hs_prime p hp)).mpr hqp).pow _ _
    have hq_ndvd_n : ¬ q ∣ n := fun h =>
      hq_prime.not_dvd_one (hcop_mn.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self q (by omega)) h)
    have hprod_eq : ∏ p ∈ insert q s, p ^ a p = m * n := Finset.prod_insert hq
    rw [hprod_eq]
    -- Bijection between `(m * n).divisors` and `m.divisors ×ˢ n.divisors`
    have hdiv_bij : ∀ (Q : ℕ → Prop) [DecidablePred Q],
        ∑ d ∈ (m * n).divisors.filter Q, Nat.totient d =
          ∑ xy ∈ (m.divisors ×ˢ n.divisors).filter (fun xy => Q (xy.1 * xy.2)),
            Nat.totient xy.1 * Nat.totient xy.2 := by
      intro Q _
      symm
      refine Finset.sum_bij (fun xy _ => xy.1 * xy.2) ?_ ?_ ?_ ?_
      · intro ⟨x, y⟩ hxy
        rw [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hxy
        rw [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨mul_dvd_mul hxy.1.1.1 hxy.1.2.1, (Nat.mul_pos hm_pos hn_pos).ne'⟩, hxy.2⟩
      · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
        rw [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at h₁ h₂
        have hx : x₁ = x₂ := by
          have h1 : Nat.gcd (x₁ * y₁) m = x₁ := by
            have hcop_y : Nat.Coprime y₁ m := hcop_mn.symm.coprime_dvd_left h₁.1.2.1
            rw [Nat.Coprime.gcd_mul_right_cancel x₁ hcop_y, Nat.gcd_eq_left h₁.1.1.1]
          have h2 : Nat.gcd (x₂ * y₂) m = x₂ := by
            have hcop_y : Nat.Coprime y₂ m := hcop_mn.symm.coprime_dvd_left h₂.1.2.1
            rw [Nat.Coprime.gcd_mul_right_cancel x₂ hcop_y, Nat.gcd_eq_left h₂.1.1.1]
          rw [← h1, ← h2, heq]
        have hx_pos : 0 < x₁ := Nat.pos_of_dvd_of_pos h₁.1.1.1 hm_pos
        have hy : y₁ = y₂ := Nat.eq_of_mul_eq_mul_left hx_pos (hx ▸ heq)
        exact Prod.ext hx hy
      · intro d hd
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        refine ⟨(Nat.gcd d m, Nat.gcd d n), ?_, ?_⟩
        · have hmul : Nat.gcd d m * Nat.gcd d n = d := by
            rw [← Nat.Coprime.gcd_mul d hcop_mn, Nat.gcd_eq_left hd.1.1]
          rw [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
          exact ⟨⟨⟨Nat.gcd_dvd_right d m, hm_pos.ne'⟩, ⟨Nat.gcd_dvd_right d n, hn_pos.ne'⟩⟩,
            hmul.symm ▸ hd.2⟩
        · rw [← Nat.Coprime.gcd_mul d hcop_mn, Nat.gcd_eq_left hd.1.1]
      · intro ⟨x, y⟩ hxy
        rw [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hxy
        exact (Nat.totient_mul ((hcop_mn.coprime_dvd_left hxy.1.1.1).coprime_dvd_right hxy.1.2.1)).symm
    rw [hdiv_bij]
    have hprime_dvd_mul : ∀ {x y p : ℕ}, x ∈ m.divisors → y ∈ n.divisors → p ∈ s →
        (p ∣ x * y ↔ p ∣ y) := by
      intro x y p hx hy hp
      have hp_prime := hs_prime p hp
      have hpx : ¬ p ∣ x := fun h => by
        have hpm : p ∣ m := h.trans (Nat.dvd_of_mem_divisors hx)
        have hpn : p ∣ n := dvd_trans (dvd_pow_self p (by have := hsa p hp; omega))
          (Finset.dvd_prod_of_mem _ hp)
        exact hp_prime.not_dvd_one (hcop_mn.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
      exact ⟨fun h => (hp_prime.dvd_mul.mp h).resolve_left hpx, fun h => h.mul_left x⟩
    have hq_dvd_mul : ∀ {x y : ℕ}, x ∈ m.divisors → y ∈ n.divisors →
        (q ∣ x * y ↔ x ≠ 1) := by
      intro x y hx hy
      have hqy : ¬ q ∣ y := fun h => hq_ndvd_n (h.trans (Nat.dvd_of_mem_divisors hy))
      constructor
      · intro h hx1
        rw [hx1, one_mul] at h
        exact hqy h
      · intro hx1
        have hxd : x ∣ q ^ a q := Nat.dvd_of_mem_divisors hx
        obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hq_prime).mp hxd
        have hk : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; exact hx1 rfl
        exact (dvd_pow_self q (by omega : k ≠ 0)).mul_right y
    by_cases hqP : q ∈ P
    · have hPs : P.erase q ⊆ s := by
        intro p hp
        have hp' := Finset.mem_erase.mp hp
        exact (Finset.mem_insert.mp (hP hp'.2)).resolve_left hp'.1
      have hsdiff : insert q s \ P = s \ P.erase q := by
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        by_cases hpq : p = q
        · subst hpq; simp [hqP, hq]
        · simp [hpq]
      by_cases hqT : q ∈ T
      · -- Branch `q ∈ P` and `q ∈ T`
        have hTs : T.erase q ⊆ P.erase q := Finset.erase_subset_erase q hT
        have hfilt : (m.divisors ×ˢ n.divisors).filter (fun xy => P.filter (· ∣ xy.1 * xy.2) = T) =
            (m.divisors.erase 1) ×ˢ (n.divisors.filter (fun y => (P.erase q).filter (· ∣ y) = T.erase q)) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hx, hy⟩, heq⟩
            have hq_in : q ∈ P.filter (· ∣ x * y) := heq.symm ▸ hqT
            have hx1 : x ≠ 1 := (hq_dvd_mul hx hy).mp (Finset.mem_filter.mp hq_in).2
            refine ⟨⟨hx1, hx⟩, hy, ?_⟩
            ext p
            simp only [Finset.mem_filter, Finset.mem_erase]
            by_cases hpq : p = q
            · subst hpq; simp
            · constructor
              · rintro ⟨⟨_, hpP⟩, hpy⟩
                refine ⟨hpq, ?_⟩
                rw [← heq, Finset.mem_filter]
                exact ⟨hpP, hpy.mul_left x⟩
              · rintro ⟨_, hpT⟩
                have hpP : p ∈ P := hT hpT
                have hp_mem_filt : p ∈ P.filter (· ∣ x * y) := heq.symm ▸ hpT
                have hpxy : p ∣ x * y := (Finset.mem_filter.mp hp_mem_filt).2
                have hps : p ∈ s := (Finset.mem_insert.mp (hP hpP)).resolve_left hpq
                exact ⟨⟨hpq, hpP⟩, (hprime_dvd_mul hx hy hps).mp hpxy⟩
          · rintro ⟨⟨hx1, hx⟩, hy, heq⟩
            refine ⟨⟨hx, hy⟩, ?_⟩
            ext p
            simp only [Finset.mem_filter]
            by_cases hpq : p = q
            · subst hpq
              simp [hqP, hqT, (hq_dvd_mul hx hy).mpr hx1]
            · constructor
              · rintro ⟨hpP, hpxy⟩
                have hps : p ∈ s := (Finset.mem_insert.mp (hP hpP)).resolve_left hpq
                have hpy : p ∣ y := (hprime_dvd_mul hx hy hps).mp hpxy
                have hmem : p ∈ T.erase q := by
                  rw [← heq, Finset.mem_filter, Finset.mem_erase]
                  exact ⟨⟨hpq, hpP⟩, hpy⟩
                exact (Finset.mem_erase.mp hmem).2
              · intro hpT
                have hmem : p ∈ (P.erase q).filter (· ∣ y) := by
                  rw [heq, Finset.mem_erase]
                  exact ⟨hpq, hpT⟩
                rw [Finset.mem_filter, Finset.mem_erase] at hmem
                exact ⟨hmem.1.2, hmem.2.mul_left x⟩
        rw [hfilt, Finset.sum_product, ← Finset.sum_mul_sum, ih hs_prime hsa (P.erase q) (T.erase q) hPs hTs]
        have hsum_m : ∑ x ∈ m.divisors.erase 1, Nat.totient x = m - 1 := by
          have htot := Nat.sum_totient m
          have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr hm_pos.ne'
          rw [← Finset.add_sum_erase _ _ h1, Nat.totient_one] at htot
          omega
        rw [hsum_m, hsdiff, ← Finset.mul_prod_erase T (fun p => p ^ a p - 1) hqT]
        ring
      · -- Branch `q ∈ P` and `q ∉ T`
        have hTs : T ⊆ P.erase q := fun p hp =>
          Finset.mem_erase.mpr ⟨fun h => hqT (h ▸ hp), hT hp⟩
        have hfilt : (m.divisors ×ˢ n.divisors).filter (fun xy => P.filter (· ∣ xy.1 * xy.2) = T) =
            ({1} : Finset ℕ) ×ˢ (n.divisors.filter (fun y => (P.erase q).filter (· ∣ y) = T)) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hx, hy⟩, heq⟩
            have hx1 : x = 1 := by
              by_contra hne
              have hq_in : q ∈ P.filter (· ∣ x * y) :=
                Finset.mem_filter.mpr ⟨hqP, (hq_dvd_mul hx hy).mpr hne⟩
              rw [heq] at hq_in
              exact hqT hq_in
            refine ⟨hx1, hy, ?_⟩
            subst hx1
            have heq' : P.filter (· ∣ y) = T := by simpa [one_mul] using heq
            ext p
            simp only [Finset.mem_filter, Finset.mem_erase]
            by_cases hpq : p = q
            · subst hpq
              exact ⟨fun h => absurd rfl h.1.1, fun h => absurd h hqT⟩
            · exact ⟨fun ⟨⟨_, hpP⟩, hpy⟩ => heq' ▸ Finset.mem_filter.mpr ⟨hpP, hpy⟩,
                fun hpT =>
                  let hmem := Finset.mem_filter.mp (heq'.symm ▸ hpT : p ∈ P.filter (· ∣ y))
                  ⟨⟨hpq, hmem.1⟩, hmem.2⟩⟩
          · rintro ⟨rfl, hy, heq⟩
            refine ⟨⟨Nat.one_mem_divisors.mpr hm_pos.ne', hy⟩, ?_⟩
            ext p
            simp only [Finset.mem_filter, one_mul]
            by_cases hpq : p = q
            · subst hpq
              have hqy : ¬ p ∣ y := fun h => hq_ndvd_n (h.trans (Nat.dvd_of_mem_divisors hy))
              exact ⟨fun ⟨_, hd⟩ => absurd hd hqy, fun ht => absurd ht hqT⟩
            · rw [← heq, Finset.mem_filter, Finset.mem_erase]
              simp [hpq]
        rw [hfilt, Finset.sum_product, Finset.sum_singleton]
        simp only [Nat.totient_one, one_mul]
        rw [ih hs_prime hsa (P.erase q) T hPs hTs, hsdiff]
    · -- Branch `q ∉ P`
      have hPs : P ⊆ s := fun p hp =>
        (Finset.mem_insert.mp (hP hp)).resolve_left (fun h => hqP (h ▸ hp))
      have hsdiff : insert q s \ P = insert q (s \ P) := by
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases hpq : p = q
        · subst hpq; simp [hqP]
        · simp [hpq]
      have hfilt : (m.divisors ×ˢ n.divisors).filter (fun xy => P.filter (· ∣ xy.1 * xy.2) = T) =
          m.divisors ×ˢ (n.divisors.filter (fun y => P.filter (· ∣ y) = T)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨hx, hy⟩, heq⟩
          refine ⟨hx, hy, ?_⟩
          rw [← heq]
          ext p
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨hpP, hpy⟩ => ⟨hpP, hpy.mul_left x⟩,
            fun ⟨hpP, hpxy⟩ => ⟨hpP, (hprime_dvd_mul hx hy (hPs hpP)).mp hpxy⟩⟩
        · rintro ⟨hx, hy, heq⟩
          refine ⟨⟨hx, hy⟩, ?_⟩
          rw [← heq]
          ext p
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨hpP, hpxy⟩ => ⟨hpP, (hprime_dvd_mul hx hy (hPs hpP)).mp hpxy⟩,
            fun ⟨hpP, hpy⟩ => ⟨hpP, hpy.mul_left x⟩⟩
      rw [hfilt, Finset.sum_product, ← Finset.sum_mul_sum, Nat.sum_totient m,
        ih hs_prime hsa P T hPs hT, hsdiff, Finset.prod_insert (by simp [hq])]
      ring

private theorem sum_totient_filter_activePrimes {u v e : ℕ} (hu : 0 < u) {r : (ZMod u)ˣ}
    {T : Finset ℕ} (hT : T ⊆ activePrimes u v r e) :
    ∑ d ∈ u.divisors.filter (fun d => (activePrimes u v r e).filter (· ∣ d) = T), Nat.totient d =
      centralPart u v r e * ∏ p ∈ T, (p ^ u.factorization p - 1) := by
  have hS : ∀ p ∈ u.primeFactors, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have ha : ∀ p ∈ u.primeFactors, 1 ≤ u.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization hu.ne' |>.mp
      (Nat.dvd_of_mem_primeFactors hp)
  have h := sum_totient_filter_primes_dvd u.primeFactors hS (fun p => u.factorization p) ha
    (activePrimes u v r e) T (activePrimes_subset u v r e) hT
  have hdiv_eq : (∏ p ∈ u.primeFactors, p ^ u.factorization p).divisors = u.divisors :=
    congrArg Nat.divisors (Nat.prod_primeFactors_pow_factorization hu.ne').symm
  rw [hdiv_eq] at h
  exact h

private theorem orderOf_unitsMap_pow_eq_lcm {u v d e : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hcop : Nat.Coprime u v) {r : (ZMod u)ˣ} (hrv : r ^ v = 1) (hd : d ∣ u) (he : e ∣ v) :
    orderOf ((ZMod.unitsMap hd r) ^ (v / e)) =
      ((activePrimes u v r e).filter (· ∣ d)).lcm (fun p => activeOrder u v r e p) := by
  classical
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hu
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he hv
  let r' : (ZMod d)ˣ := (ZMod.unitsMap hd r) ^ (v / e)
  have hr'_e : r' ^ e = 1 := by
    change ((ZMod.unitsMap hd r) ^ (v / e)) ^ e = 1
    rw [← pow_mul, Nat.div_mul_cancel he, ← map_pow, hrv, map_one]
  have hord := orderOf_eq_lcm_primeActionOrder hd_pos (hcop.coprime_dvd_left hd |>.coprime_dvd_right he) hr'_e
  rw [hord]
  have hpoint : ∀ p ∈ d.primeFactors, primeActionOrder d r' p = activeOrder u v r e p := by
    intro p hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hpu : p ∣ u := hpd.trans hd
    rw [primeActionOrder_of_dvd hpd, activeOrder, primeActionOrder_of_dvd hpu]
    have hmap : ZMod.unitsMap hpd r' = (ZMod.unitsMap hpu r) ^ (v / e) := by
      change ZMod.unitsMap hpd ((ZMod.unitsMap hd r) ^ (v / e)) = _
      rw [map_pow, zmod_unitsMap_apply_comp]
    rw [hmap, orderOf_pow]
  have hsub : (activePrimes u v r e).filter (· ∣ d) ⊆ d.primeFactors := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors (activePrimes_subset u v r e hp'.1), hp'.2, hd_pos.ne'⟩
  refine Nat.dvd_antisymm ?_ ?_
  · refine Finset.lcm_dvd fun p hp => ?_
    rw [hpoint p hp]
    by_cases hp_act : p ∈ activePrimes u v r e
    · exact Finset.dvd_lcm (Finset.mem_filter.mpr ⟨hp_act, Nat.dvd_of_mem_primeFactors hp⟩)
    · have hp_u : p ∈ u.primeFactors := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hd, hu.ne'⟩
      have hdvd : primeActionOrder u r p ∣ v / e := by
        by_contra hndvd
        exact hp_act (Finset.mem_filter.mpr ⟨hp_u, hndvd⟩)
      have h1 : activeOrder u v r e p = 1 := by
        unfold activeOrder
        rw [Nat.gcd_eq_left hdvd, Nat.div_self (primeActionOrder_pos r p (Nat.prime_of_mem_primeFactors hp).ne_zero)]
      rw [h1]
      exact one_dvd _
  · refine Finset.lcm_dvd fun p hp => ?_
    have hpd : p ∈ d.primeFactors := hsub hp
    rw [← hpoint p hpd]
    exact Finset.dvd_lcm hpd

/-- Exact closed-form formula for the group-theoretical Gauss function on `CoprimeMetacyclic u v r`. -/
theorem gaussFun_coprimeMetacyclic_eq {u v : ℕ} [NeZero u] [NeZero v] {r : (ZMod u)ˣ}
    (hcop : Nat.Coprime u v) (hrv : r ^ v = 1) :
    gaussFun (CoprimeMetacyclic u v r) =
      1 + (1 / (v : ℚ)) *
        ∑ e ∈ v.divisors, (Nat.totient e : ℚ) *
          ∑ T ∈ (activePrimes u v r e).powerset.filter Finset.Nonempty,
            (∏ p ∈ T, ((p ^ (u.factorization p) - 1 : ℕ) : ℚ)) /
              (Nat.totient (T.lcm (fun p => activeOrder u v r e p)) : ℚ) := by
  classical
  have hu : 0 < u := Nat.pos_of_ne_zero (NeZero.ne u)
  have hv : 0 < v := Nat.pos_of_ne_zero (NeZero.ne v)
  obtain ⟨eqv, heqv⟩ := exists_subgroup_equiv_coprimeMetacyclic hu hv hcop hrv
  rw [gaussFun_eq_one_add, card_coprimeMetacyclic]
  congr 1
  unfold noncyclicGaussSum
  rw [Finset.sum_filter]
  -- Reindex sum over `Subgroup (CoprimeMetacyclic u v r)` via `eqv`
  have hsum_eqv : (∑ H : Subgroup (CoprimeMetacyclic u v r),
      if ¬ IsCyclic H then Nat.card (MulAut H) else 0) =
      ∑ e ∈ v.divisors, ∑ d ∈ u.divisors,
        if ((activePrimes u v r e).filter (· ∣ d)).Nonempty then
          activePart u v r e * Nat.totient d *
            (Nat.totient e / Nat.totient (((activePrimes u v r e).filter (· ∣ d)).lcm
              (fun p => activeOrder u v r e p)))
        else 0 := by
    let Idx := Σ de : {d : ℕ // d ∈ u.divisors} × {e : ℕ // e ∈ v.divisors},
      ZMod (activePart u v r de.2.1 / Nat.gcd de.1.1 (activePart u v r de.2.1))
    have hq_ne : ∀ de : {d : ℕ // d ∈ u.divisors} × {e : ℕ // e ∈ v.divisors},
        NeZero (activePart u v r de.2.1 / Nat.gcd de.1.1 (activePart u v r de.2.1)) := by
      intro ⟨⟨d, _⟩, ⟨e, _⟩⟩
      have hpos : 0 < activePart u v r e / Nat.gcd d (activePart u v r e) :=
        Nat.div_pos (Nat.le_of_dvd (activePart_pos e) (Nat.gcd_dvd_right d _))
          (Nat.gcd_pos_of_pos_right d (activePart_pos e))
      exact ⟨hpos.ne'⟩
    let : ∀ de : {d : ℕ // d ∈ u.divisors} × {e : ℕ // e ∈ v.divisors},
        Fintype (ZMod (activePart u v r de.2.1 / Nat.gcd de.1.1 (activePart u v r de.2.1))) :=
      fun de => @ZMod.fintype _ (hq_ne de)
    let : Fintype Idx := Sigma.instFintype
    have hrew := Fintype.sum_equiv eqv
      (fun H => if ¬ IsCyclic H then Nat.card (MulAut H) else 0)
      (fun p : Idx =>
        let hd := Nat.dvd_of_mem_divisors p.1.1.2
        let he := Nat.dvd_of_mem_divisors p.1.2.2
        let r' := (ZMod.unitsMap hd r) ^ (v / p.1.2.1)
        if ¬ IsCyclic (CoprimeMetacyclic p.1.1.1 p.1.2.1 r') then
          Nat.card (MulAut (CoprimeMetacyclic p.1.1.1 p.1.2.1 r'))
        else 0)
      (fun H => by
        obtain ⟨φ⟩ := heqv H
        have hcyc := isCyclic_iff_of_mulEquiv φ
        have hcard := card_mulAut_congr φ
        simp only [hcyc, hcard])
    rw [hrew, Fintype.sum_sigma]
    have hfib : ∀ de : {d : ℕ // d ∈ u.divisors} × {e : ℕ // e ∈ v.divisors},
        ∑ _c : ZMod (activePart u v r de.2.1 / Nat.gcd de.1.1 (activePart u v r de.2.1)),
          (if ¬ IsCyclic (CoprimeMetacyclic de.1.1 de.2.1
              ((ZMod.unitsMap (Nat.dvd_of_mem_divisors de.1.2) r) ^ (v / de.2.1))) then
            Nat.card (MulAut (CoprimeMetacyclic de.1.1 de.2.1
              ((ZMod.unitsMap (Nat.dvd_of_mem_divisors de.1.2) r) ^ (v / de.2.1))))
          else 0) =
        if ((activePrimes u v r de.2.1).filter (· ∣ de.1.1)).Nonempty then
          activePart u v r de.2.1 * Nat.totient de.1.1 *
            (Nat.totient de.2.1 / Nat.totient
              (((activePrimes u v r de.2.1).filter (· ∣ de.1.1)).lcm
                (fun p => activeOrder u v r de.2.1 p)))
        else 0 := by
      rintro ⟨⟨d, hd_mem⟩, ⟨e, he_mem⟩⟩
      have hd := Nat.dvd_of_mem_divisors hd_mem
      have he := Nat.dvd_of_mem_divisors he_mem
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hu
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he hv
      have hcop_de : Nat.Coprime d e := (hcop.coprime_dvd_left hd).coprime_dvd_right he
      let r' : (ZMod d)ˣ := (ZMod.unitsMap hd r) ^ (v / e)
      have hr'_e : r' ^ e = 1 := by
        change ((ZMod.unitsMap hd r) ^ (v / e)) ^ e = 1
        rw [← pow_mul, Nat.div_mul_cancel he, ← map_pow, hrv, map_one]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      have hfilt_eq : d.primeFactors.filter (fun p => (r' : ZMod d).val % p ≠ 1) =
          (activePrimes u v r e).filter (· ∣ d) := by
        ext p
        simp only [Finset.mem_filter, activePrimes]
        constructor
        · rintro ⟨hp_d, hmod⟩
          have hp_prime := Nat.prime_of_mem_primeFactors hp_d
          have hpd := Nat.dvd_of_mem_primeFactors hp_d
          have hpu := hpd.trans hd
          have hp_u : p ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpu, hu.ne'⟩
          refine ⟨⟨hp_u, fun hdvd => hmod ?_⟩, hpd⟩
          rw [← zmod_unitsMap_eq_one_iff_mod hd_pos hp_prime hpd]
          change ZMod.unitsMap hpd ((ZMod.unitsMap hd r) ^ (v / e)) = 1
          rw [map_pow, zmod_unitsMap_apply_comp]
          rw [primeActionOrder_of_dvd hpu] at hdvd
          exact orderOf_dvd_iff_pow_eq_one.mp hdvd
        · rintro ⟨⟨hp_u, hndvd⟩, hpd⟩
          have hp_prime := Nat.prime_of_mem_primeFactors hp_u
          have hpu := Nat.dvd_of_mem_primeFactors hp_u
          refine ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hpd, hd_pos.ne'⟩, fun hmod => hndvd ?_⟩
          have h1 := (zmod_unitsMap_eq_one_iff_mod hd_pos hp_prime hpd).mpr hmod
          change ZMod.unitsMap hpd ((ZMod.unitsMap hd r) ^ (v / e)) = 1 at h1
          rw [map_pow, zmod_unitsMap_apply_comp] at h1
          rw [primeActionOrder_of_dvd hpu]
          exact orderOf_dvd_of_pow_eq_one h1
      have hnc_iff : ¬ IsCyclic (CoprimeMetacyclic d e r') ↔
          ((activePrimes u v r e).filter (· ∣ d)).Nonempty := by
        rw [isCyclic_coprimeMetacyclic_iff hd_pos he_pos hcop_de hr'_e]
        constructor
        · intro hne
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          apply hne
          refine zmod_eq_one_of_forall_prime hd_pos hcop_de hr'_e fun p hp => ?_
          have hp_prime := Nat.prime_of_mem_primeFactors hp
          have hpd := Nat.dvd_of_mem_primeFactors hp
          rw [zmod_unitsMap_eq_one_iff_mod hd_pos hp_prime hpd]
          by_contra hmod
          have hmem : p ∈ (activePrimes u v r e).filter (· ∣ d) := by
            rw [← hfilt_eq]
            exact Finset.mem_filter.mpr ⟨hp, hmod⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty p hmem
        · rintro ⟨p, hp⟩ hr1
          rw [← hfilt_eq, Finset.mem_filter] at hp
          have hp_prime := Nat.prime_of_mem_primeFactors hp.1
          have hpd := Nat.dvd_of_mem_primeFactors hp.1
          have h1 : ZMod.unitsMap hpd r' = 1 := by rw [hr1, map_one]
          exact hp.2 ((zmod_unitsMap_eq_one_iff_mod hd_pos hp_prime hpd).mp h1)
      by_cases hne : ((activePrimes u v r e).filter (· ∣ d)).Nonempty
      · have hnc : ¬ IsCyclic (CoprimeMetacyclic d e r') := hnc_iff.mpr hne
        change (activePart u v r e / Nat.gcd d (activePart u v r e)) *
            (if ¬ IsCyclic (CoprimeMetacyclic d e r') then Nat.card (MulAut (CoprimeMetacyclic d e r')) else 0) =
          if ((activePrimes u v r e).filter (· ∣ d)).Nonempty then
            activePart u v r e * Nat.totient d *
              (Nat.totient e / Nat.totient (((activePrimes u v r e).filter (· ∣ d)).lcm
                (fun p => activeOrder u v r e p)))
          else 0
        simp only [hnc, hne, ↓reduceIte]
        rw [card_mulAut_coprimeMetacyclic hd_pos he_pos hcop_de hr'_e,
          hfilt_eq, ← gcd_activePart_eq_prod hu e hd, orderOf_unitsMap_pow_eq_lcm hu hv hcop hrv hd he]
        have hcancel : (activePart u v r e / Nat.gcd d (activePart u v r e)) *
            Nat.gcd d (activePart u v r e) = activePart u v r e :=
          Nat.div_mul_cancel (Nat.gcd_dvd_right d _)
        calc
          (activePart u v r e / Nat.gcd d (activePart u v r e)) *
              (Nat.gcd d (activePart u v r e) * Nat.totient d *
                (Nat.totient e / Nat.totient (((activePrimes u v r e).filter (· ∣ d)).lcm
                  (fun p => activeOrder u v r e p))))
            = ((activePart u v r e / Nat.gcd d (activePart u v r e)) *
                Nat.gcd d (activePart u v r e)) * Nat.totient d *
                (Nat.totient e / Nat.totient (((activePrimes u v r e).filter (· ∣ d)).lcm
                  (fun p => activeOrder u v r e p))) := by ring
          _ = activePart u v r e * Nat.totient d *
                (Nat.totient e / Nat.totient (((activePrimes u v r e).filter (· ∣ d)).lcm
                  (fun p => activeOrder u v r e p))) := by rw [hcancel]
      · have hcyc : ¬ ¬ IsCyclic (CoprimeMetacyclic d e r') := fun h => hne (hnc_iff.mp h)
        change (activePart u v r e / Nat.gcd d (activePart u v r e)) *
            (if ¬ IsCyclic (CoprimeMetacyclic d e r') then Nat.card (MulAut (CoprimeMetacyclic d e r')) else 0) =
          if ((activePrimes u v r e).filter (· ∣ d)).Nonempty then
            activePart u v r e * Nat.totient d *
              (Nat.totient e / Nat.totient (((activePrimes u v r e).filter (· ∣ d)).lcm
                (fun p => activeOrder u v r e p)))
          else 0
        simp only [hcyc, hne, ↓reduceIte, mul_zero]
    simp_rw [hfib]
    rw [Fintype.sum_prod_type_right]
    dsimp only
    have hinner_coe : ∀ y : v.divisors,
        (∑ x : u.divisors,
          if ((activePrimes u v r y.1).filter (· ∣ x.1)).Nonempty then
            activePart u v r y.1 * Nat.totient x.1 *
              (Nat.totient y.1 / Nat.totient (((activePrimes u v r y.1).filter (· ∣ x.1)).lcm
                (fun p => activeOrder u v r y.1 p)))
          else 0) =
        ∑ d ∈ u.divisors,
          if ((activePrimes u v r y.1).filter (· ∣ d)).Nonempty then
            activePart u v r y.1 * Nat.totient d *
              (Nat.totient y.1 / Nat.totient (((activePrimes u v r y.1).filter (· ∣ d)).lcm
                (fun p => activeOrder u v r y.1 p)))
          else 0 := fun y =>
      Finset.sum_coe_sort u.divisors (fun d =>
        if ((activePrimes u v r y.1).filter (· ∣ d)).Nonempty then
          activePart u v r y.1 * Nat.totient d *
            (Nat.totient y.1 / Nat.totient (((activePrimes u v r y.1).filter (· ∣ d)).lcm
              (fun p => activeOrder u v r y.1 p)))
        else 0)
    simp_rw [hinner_coe]
    exact Finset.sum_coe_sort v.divisors (fun e =>
      ∑ d ∈ u.divisors,
        if ((activePrimes u v r e).filter (· ∣ d)).Nonempty then
          activePart u v r e * Nat.totient d *
            (Nat.totient e / Nat.totient (((activePrimes u v r e).filter (· ∣ d)).lcm
              (fun p => activeOrder u v r e p)))
        else 0)
  rw [hsum_eqv]
  -- Now group inner sum over `d ∈ u.divisors` by `T = (activePrimes u v r e).filter (· ∣ d)`
  have hinner : ∀ e ∈ v.divisors,
      ((∑ d ∈ u.divisors,
        if ((activePrimes u v r e).filter (· ∣ d)).Nonempty then
          activePart u v r e * Nat.totient d *
            (Nat.totient e / Nat.totient (((activePrimes u v r e).filter (· ∣ d)).lcm
              (fun p => activeOrder u v r e p)))
        else 0 : ℕ) : ℚ) =
      (u : ℚ) * ((Nat.totient e : ℚ) *
        ∑ T ∈ (activePrimes u v r e).powerset.filter Finset.Nonempty,
          (∏ p ∈ T, ((p ^ (u.factorization p) - 1 : ℕ) : ℚ)) /
            (Nat.totient (T.lcm (fun p => activeOrder u v r e p)) : ℚ)) := by
    intro e he_mem
    have he := Nat.dvd_of_mem_divisors he_mem
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he hv
    -- Perform the grouping in `ℕ` first
    have hnat : (∑ d ∈ u.divisors,
        if ((activePrimes u v r e).filter (· ∣ d)).Nonempty then
          activePart u v r e * Nat.totient d *
            (Nat.totient e / Nat.totient (((activePrimes u v r e).filter (· ∣ d)).lcm
              (fun p => activeOrder u v r e p)))
        else 0) =
      u * ∑ T ∈ (activePrimes u v r e).powerset.filter Finset.Nonempty,
        (∏ p ∈ T, (p ^ u.factorization p - 1)) *
          (Nat.totient e / Nat.totient (T.lcm (fun p => activeOrder u v r e p))) := by
      rw [← Finset.sum_filter]
      have hmap : ∀ d ∈ u.divisors.filter (fun d => ((activePrimes u v r e).filter (· ∣ d)).Nonempty),
          (activePrimes u v r e).filter (· ∣ d) ∈ (activePrimes u v r e).powerset.filter Finset.Nonempty := by
        intro d hd
        rw [Finset.mem_filter] at hd ⊢
        exact ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hd.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      have hfilt_eq : (u.divisors.filter (fun d => ((activePrimes u v r e).filter (· ∣ d)).Nonempty)).filter
          (fun d => (activePrimes u v r e).filter (· ∣ d) = T) =
          u.divisors.filter (fun d => (activePrimes u v r e).filter (· ∣ d) = T) := by
        ext d
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hd, _⟩, heq⟩ => ⟨hd, heq⟩, fun ⟨hd, heq⟩ => ⟨⟨hd, heq.symm ▸ hT.2⟩, heq⟩⟩
      rw [hfilt_eq]
      have hcongr : ∑ d ∈ u.divisors.filter (fun d => (activePrimes u v r e).filter (· ∣ d) = T),
          activePart u v r e * Nat.totient d *
            (Nat.totient e / Nat.totient (((activePrimes u v r e).filter (· ∣ d)).lcm
              (fun p => activeOrder u v r e p))) =
          activePart u v r e *
            (∑ d ∈ u.divisors.filter (fun d => (activePrimes u v r e).filter (· ∣ d) = T), Nat.totient d) *
            (Nat.totient e / Nat.totient (T.lcm (fun p => activeOrder u v r e p))) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [(Finset.mem_filter.mp hd).2]
      rw [hcongr, sum_totient_filter_activePrimes hu hT.1]
      have hcu : activePart u v r e * centralPart u v r e = u := by
        rw [mul_comm]; exact centralPart_mul_activePart hu e
      calc
        activePart u v r e * (centralPart u v r e * ∏ p ∈ T, (p ^ u.factorization p - 1)) *
            (Nat.totient e / Nat.totient (T.lcm (fun p => activeOrder u v r e p)))
          = (activePart u v r e * centralPart u v r e) *
              ((∏ p ∈ T, (p ^ u.factorization p - 1)) *
                (Nat.totient e / Nat.totient (T.lcm (fun p => activeOrder u v r e p)))) := by ring
        _ = u * ((∏ p ∈ T, (p ^ u.factorization p - 1)) *
              (Nat.totient e / Nat.totient (T.lcm (fun p => activeOrder u v r e p)))) := by rw [hcu]
    rw [hnat]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    have hM_dvd : T.lcm (fun p => activeOrder u v r e p) ∣ e := by
      refine Finset.lcm_dvd fun p hp => ?_
      have hp_u := activePrimes_subset u v r e (hT.1 hp)
      have hmp_dvd : primeActionOrder u r p ∣ v := primeActionOrder_dvd_of_pow_eq_one hrv
      unfold activeOrder
      have hgcd_pos : 0 < Nat.gcd (primeActionOrder u r p) (v / e) :=
        Nat.gcd_pos_of_pos_left _ (primeActionOrder_pos r p (Nat.prime_of_mem_primeFactors hp_u).ne_zero)
      have hve : (v / e) * e = v := Nat.div_mul_cancel he
      have hdvd_mul : primeActionOrder u r p ∣ (v / e) * e := hve.symm ▸ hmp_dvd
      have hmul_dvd : (primeActionOrder u r p / Nat.gcd (primeActionOrder u r p) (v / e)) *
          Nat.gcd (primeActionOrder u r p) (v / e) ∣
          ((v / e) / Nat.gcd (primeActionOrder u r p) (v / e) * e) *
            Nat.gcd (primeActionOrder u r p) (v / e) := by
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), mul_right_comm,
          Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
        exact hdvd_mul
      have hdvd' := (Nat.mul_dvd_mul_iff_right hgcd_pos).mp hmul_dvd
      have hcop' : Nat.Coprime (primeActionOrder u r p / Nat.gcd (primeActionOrder u r p) (v / e))
          ((v / e) / Nat.gcd (primeActionOrder u r p) (v / e)) :=
        Nat.coprime_div_gcd_div_gcd hgcd_pos
      exact hcop'.dvd_of_dvd_mul_left hdvd'
    have htot_dvd : Nat.totient (T.lcm (fun p => activeOrder u v r e p)) ∣ Nat.totient e :=
      totient_dvd_totient_of_dvd he_pos hM_dvd
    rw [Nat.cast_div htot_dvd (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos hM_dvd he_pos)).ne')]
    ring
  rw [Nat.cast_sum, Finset.sum_congr rfl hinner, ← Finset.mul_sum, Nat.cast_mul]
  have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  field_simp [hu0, hv0]

/-! ### Singleton evaluation, lower bound, and prime-power exactness -/

private theorem orderOf_ofAdd_one_zmod {m : ℕ} (hm : 0 < m) :
    orderOf (Multiplicative.ofAdd (1 : ZMod m)) = m := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [orderOf_eq_iff hm]
  refine ⟨?_, fun k hk hkpos hpow => ?_⟩
  · have h := pow_card_eq_one (x := Multiplicative.ofAdd (1 : ZMod m))
    simpa [Fintype.card_multiplicative, ZMod.card] using h
  · have h0 : (k : ZMod m) = 0 := by
      have h := congrArg Multiplicative.toAdd hpow
      simpa [nsmul_eq_mul] using h
    have hdvd : m ∣ k := (ZMod.natCast_eq_zero_iff k m).mp h0
    have := Nat.le_of_dvd hkpos hdvd
    omega

/-- Double-counting fiber sum: `∑_{e ∣ v, m / gcd(m, v/e) = k} φ(e) = (v / m) * φ(k)`. -/
private theorem sum_totient_activeOrder_eq {v m k : ℕ} (hv : 0 < v) (hmv : m ∣ v) (hkm : k ∣ m) :
    ∑ e ∈ v.divisors.filter (fun e => m / Nat.gcd m (v / e) = k), Nat.totient e =
      (v / m) * Nat.totient k := by
  classical
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmv hv
  have : NeZero v := ⟨hv.ne'⟩
  have : NeZero m := ⟨hm_pos.ne'⟩
  let proj : Multiplicative (ZMod v) →* Multiplicative (ZMod m) :=
    AddMonoidHom.toMultiplicative (ZMod.castHom hmv (ZMod m))
  have hproj_surj : Function.Surjective proj := ZMod.castHom_surjective hmv
  have hproj_ord : ∀ x : Multiplicative (ZMod v),
      orderOf (proj x) = m / Nat.gcd m (v / orderOf x) := by
    intro x
    set e := orderOf x
    have he_dvd : e ∣ v := by
      have h := orderOf_dvd_card (x := x)
      simpa [Fintype.card_multiplicative, ZMod.card] using h
    have he_pos : 0 < e := orderOf_pos x
    have hcard_zp : Nat.card (Subgroup.zpowers x) = e := Nat.card_zpowers x
    have hgen_eq : Subgroup.zpowers x = Subgroup.zpowers (Multiplicative.ofAdd ((v / e : ℕ) : ZMod v)) := by
      let y : Multiplicative (ZMod v) := Multiplicative.ofAdd ((v / e : ℕ) : ZMod v)
      have hy_ord : orderOf y = e := by
        have hy_pow : y = (Multiplicative.ofAdd (1 : ZMod v)) ^ (v / e) := by
          apply Multiplicative.toAdd.injective
          simp [y, nsmul_eq_mul]
        rw [hy_pow, orderOf_pow, orderOf_ofAdd_one_zmod hv,
          Nat.gcd_eq_right (Nat.div_dvd_of_dvd he_dvd), Nat.div_div_self he_dvd hv.ne']
      have hy_mem : y ∈ Subgroup.zpowers x := by
        rw [mem_subgroup_zmod_iff_dvd_val hv (Subgroup.zpowers x), hcard_zp, toAdd_ofAdd]
        by_cases he1 : e = 1
        · simp [he1]
        · rw [ZMod.val_natCast_of_lt (Nat.div_lt_self hv (by omega))]
      have hle : Subgroup.zpowers y ≤ Subgroup.zpowers x := Subgroup.zpowers_le.mpr hy_mem
      have hcard_y : Nat.card (Subgroup.zpowers y) = Nat.card (Subgroup.zpowers x) := by
        rw [Nat.card_zpowers, hy_ord, hcard_zp]
      exact (Subgroup.eq_of_le_of_card_ge hle hcard_y.ge).symm
    have hmap_eq : (Subgroup.zpowers x).map proj =
        (Subgroup.zpowers (Multiplicative.ofAdd ((v / e : ℕ) : ZMod v))).map proj := by
      rw [hgen_eq]
    rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers] at hmap_eq
    have hcard_map := congrArg (fun K : Subgroup (Multiplicative (ZMod m)) => Nat.card K) hmap_eq
    rw [Nat.card_zpowers, Nat.card_zpowers] at hcard_map
    rw [hcard_map]
    have hproj_y : proj (Multiplicative.ofAdd ((v / e : ℕ) : ZMod v)) =
        (Multiplicative.ofAdd (1 : ZMod m)) ^ (v / e) := by
      apply Multiplicative.toAdd.injective
      change ZMod.castHom hmv (ZMod m) ((v / e : ℕ) : ZMod v) = (v / e : ℕ) • (1 : ZMod m)
      rw [map_natCast, nsmul_eq_mul, mul_one]
    rw [hproj_y, orderOf_pow, orderOf_ofAdd_one_zmod hm_pos]
  let S : Finset (Multiplicative (ZMod v)) :=
    Finset.univ.filter (fun x => orderOf (proj x) = k)
  -- Count `S` by grouping by `orderOf x`
  have hway1 : S.card =
      ∑ e ∈ v.divisors.filter (fun e => m / Nat.gcd m (v / e) = k), Nat.totient e := by
    have hmap : ∀ x ∈ S, orderOf x ∈ v.divisors.filter (fun e => m / Nat.gcd m (v / e) = k) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Nat.mem_divisors.mpr ⟨?_, hv.ne'⟩, ?_⟩
      · have h := orderOf_dvd_card (x := x)
        simpa [Fintype.card_multiplicative, ZMod.card] using h
      · rw [← hproj_ord x, hx.2]
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.mem_filter, Nat.mem_divisors] at he
    have hfilt : S.filter (fun x => orderOf x = e) =
        Finset.univ.filter (fun x : Multiplicative (ZMod v) => orderOf x = e) := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by rw [hproj_ord x, h, he.2], h⟩⟩
    rw [hfilt]
    have hdvd_card : e ∣ Fintype.card (Multiplicative (ZMod v)) := by
      simpa [Fintype.card_multiplicative, ZMod.card] using he.1.1
    exact IsCyclic.card_orderOf_eq_totient (α := Multiplicative (ZMod v)) hdvd_card
  -- Count `S` by grouping by `proj x`
  have hway2 : S.card = (v / m) * Nat.totient k := by
    let T : Finset (Multiplicative (ZMod m)) :=
      Finset.univ.filter (fun y => orderOf y = k)
    have hmap : ∀ x ∈ S, proj x ∈ T := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hx.2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    have hker_card : Nat.card proj.ker = v / m := by
      have hlag := Subgroup.card_mul_index proj.ker
      rw [Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective proj hproj_surj).toEquiv,
        Nat.card_eq_fintype_card (α := Multiplicative (ZMod v)),
        Nat.card_eq_fintype_card (α := Multiplicative (ZMod m)),
        Fintype.card_multiplicative, Fintype.card_multiplicative, ZMod.card, ZMod.card] at hlag
      exact (Nat.div_eq_of_eq_mul_left hm_pos hlag.symm).symm
    have hfib_card : ∀ y ∈ T, (S.filter (fun x => proj x = y)).card = v / m := by
      intro y hy
      obtain ⟨x₀, rfl⟩ := hproj_surj y
      have hbij : (S.filter (fun x => proj x = proj x₀)).card = Nat.card proj.ker := by
        let : Fintype proj.ker := Fintype.ofFinite proj.ker
        rw [Nat.card_eq_fintype_card]
        refine Finset.card_bij (fun x hx => ⟨x * x₀⁻¹, ?_⟩) ?_ ?_ ?_
        · rw [Finset.mem_filter] at hx
          rw [MonoidHom.mem_ker, map_mul, map_inv, hx.2, mul_inv_cancel]
        · intro _ _
          exact Finset.mem_univ _
        · intro x₁ _ x₂ _ heq
          have h1 := congrArg Subtype.val heq
          exact mul_right_cancel h1
        · intro ⟨z, hz⟩ _
          refine ⟨z * x₀, ?_, Subtype.ext (by group)⟩
          rw [Finset.mem_filter, Finset.mem_filter]
          have hpx : proj (z * x₀) = proj x₀ := by
            rw [map_mul, MonoidHom.mem_ker.mp hz, one_mul]
          exact ⟨⟨Finset.mem_univ _, hpx.symm ▸ (Finset.mem_filter.mp hy).2⟩, hpx⟩
      rw [hbij, hker_card]
    rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    have hdvd_card : k ∣ Fintype.card (Multiplicative (ZMod m)) := by
      simpa [Fintype.card_multiplicative, ZMod.card] using hkm
    exact IsCyclic.card_orderOf_eq_totient (α := Multiplicative (ZMod m)) hdvd_card
  rw [← hway1, hway2]

/-- Exact singleton contribution of each prime `p ∈ u.primeFactors` to `gaussFun (CoprimeMetacyclic u v r)`. -/
private theorem sum_singleton_prime_eq {u v p : ℕ} (hv : 0 < v) {r : (ZMod u)ˣ}
    (hrv : r ^ v = 1) (hp : p ∈ u.primeFactors) :
    (1 / (v : ℚ)) * ∑ e ∈ v.divisors.filter (fun e => p ∈ activePrimes u v r e),
      (Nat.totient e : ℚ) * (((p ^ u.factorization p - 1 : ℕ) : ℚ) /
        (Nat.totient (activeOrder u v r e p) : ℚ)) =
      (((primeActionOrder u r p).divisors.card - 1 : ℕ) : ℚ) *
        ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (primeActionOrder u r p : ℚ) := by
  classical
  set m := primeActionOrder u r p
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hm_pos : 0 < m := primeActionOrder_pos r p hp_prime.ne_zero
  have hm_dvd : m ∣ v := primeActionOrder_dvd_of_pow_eq_one hrv
  have hmem_iff : ∀ e ∈ v.divisors, p ∈ activePrimes u v r e ↔ 1 < activeOrder u v r e p := by
    intro e _
    simp only [activePrimes, activeOrder, Finset.mem_filter, hp, true_and]
    change ¬ m ∣ v / e ↔ 1 < m / Nat.gcd m (v / e)
    have hgcd_le : Nat.gcd m (v / e) ≤ m := Nat.gcd_le_left _ hm_pos
    constructor
    · intro hndvd
      have hlt : Nat.gcd m (v / e) < m := lt_of_le_of_ne hgcd_le fun h =>
        hndvd (h ▸ Nat.gcd_dvd_right m (v / e))
      have hmul : (m / Nat.gcd m (v / e)) * Nat.gcd m (v / e) = m :=
        Nat.div_mul_cancel (Nat.gcd_dvd_left m (v / e))
      by_contra hle1
      have h1 : m / Nat.gcd m (v / e) ≤ 1 := by omega
      have : m ≤ Nat.gcd m (v / e) := by nlinarith
      omega
    · intro hgt hdvd
      rw [Nat.gcd_eq_left hdvd, Nat.div_self hm_pos] at hgt
      omega
  have hmaps : ∀ e ∈ v.divisors.filter (fun e => p ∈ activePrimes u v r e),
      activeOrder u v r e p ∈ m.divisors.erase 1 := by
    intro e he
    rw [Finset.mem_filter] at he
    have hgt := (hmem_iff e he.1).mp he.2
    rw [Finset.mem_erase, Nat.mem_divisors]
    exact ⟨by omega, Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m (v / e)), hm_pos.ne'⟩
  -- Pull out `(p ^ u.factorization p - 1 : ℚ)`
  have hpull : ∑ e ∈ v.divisors.filter (fun e => p ∈ activePrimes u v r e),
      (Nat.totient e : ℚ) * (((p ^ u.factorization p - 1 : ℕ) : ℚ) /
        (Nat.totient (activeOrder u v r e p) : ℚ)) =
      ((p ^ u.factorization p - 1 : ℕ) : ℚ) *
        ∑ e ∈ v.divisors.filter (fun e => p ∈ activePrimes u v r e),
          (Nat.totient e : ℚ) / (Nat.totient (activeOrder u v r e p) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [hpull, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ k ∈ m.divisors.erase 1,
      ∑ e ∈ (v.divisors.filter (fun e => p ∈ activePrimes u v r e)).filter
        (fun e => activeOrder u v r e p = k),
        (Nat.totient e : ℚ) / (Nat.totient (activeOrder u v r e p) : ℚ) =
      (v : ℚ) / (m : ℚ) := by
    intro k hk
    rw [Finset.mem_erase, Nat.mem_divisors] at hk
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk.2.1 hm_pos
    have hfilt : (v.divisors.filter (fun e => p ∈ activePrimes u v r e)).filter
        (fun e => activeOrder u v r e p = k) =
        v.divisors.filter (fun e => m / Nat.gcd m (v / e) = k) := by
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨he, _⟩, heq⟩
        exact ⟨he, heq⟩
      · rintro ⟨he, heq⟩
        refine ⟨⟨he, (hmem_iff e he).mpr ?_⟩, heq⟩
        change 1 < m / Nat.gcd m (v / e)
        rw [heq]
        omega
    rw [hfilt]
    have hcongr : ∑ e ∈ v.divisors.filter (fun e => m / Nat.gcd m (v / e) = k),
        (Nat.totient e : ℚ) / (Nat.totient (activeOrder u v r e p) : ℚ) =
        (∑ e ∈ v.divisors.filter (fun e => m / Nat.gcd m (v / e) = k), (Nat.totient e : ℚ)) /
          (Nat.totient k : ℚ) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he => ?_
      have heq : activeOrder u v r e p = k := (Finset.mem_filter.mp he).2
      rw [heq, div_eq_mul_inv]
    rw [hcongr, ← Nat.cast_sum, sum_totient_activeOrder_eq hv hm_dvd hk.2.1, Nat.cast_mul]
    have htot_ne : (Nat.totient k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hk_pos).ne'
    have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    rw [mul_div_cancel_right₀ _ htot_ne, Nat.cast_div hm_dvd hm_ne]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, nsmul_eq_mul]
  have hcard_erase : (m.divisors.erase 1).card = m.divisors.card - 1 :=
    Finset.card_erase_of_mem (Nat.one_mem_divisors.mpr hm_pos.ne')
  rw [hcard_erase]
  have hv_ne : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  field_simp [hv_ne, hm_ne]

/-- Singleton lower bound for `gaussFun (CoprimeMetacyclic u v r)`, with strict inequality
whenever `u` has at least two distinct prime factors. -/
theorem gaussFun_coprimeMetacyclic_ge_singleton {u v : ℕ} [NeZero u] [NeZero v] {r : (ZMod u)ˣ}
    (hcop : Nat.Coprime u v) (hrv : r ^ v = 1) :
    1 + ∑ p ∈ u.primeFactors,
        (((primeActionOrder u r p).divisors.card - 1 : ℕ) : ℚ) *
          ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (primeActionOrder u r p : ℚ) ≤
      gaussFun (CoprimeMetacyclic u v r) := by
  classical
  have hu : 0 < u := Nat.pos_of_ne_zero (NeZero.ne u)
  have hv : 0 < v := Nat.pos_of_ne_zero (NeZero.ne v)
  rw [gaussFun_coprimeMetacyclic_eq hcop hrv]
  gcongr
  have hsingle_le : ∀ e ∈ v.divisors,
      ∑ p ∈ activePrimes u v r e,
        ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (Nat.totient (activeOrder u v r e p) : ℚ) ≤
      ∑ T ∈ (activePrimes u v r e).powerset.filter Finset.Nonempty,
        (∏ p ∈ T, ((p ^ (u.factorization p) - 1 : ℕ) : ℚ)) /
          (Nat.totient (T.lcm (fun p => activeOrder u v r e p)) : ℚ) := by
    intro e _
    have hbij : ∑ p ∈ activePrimes u v r e,
        ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (Nat.totient (activeOrder u v r e p) : ℚ) =
        ∑ T ∈ (activePrimes u v r e).image (fun p => ({p} : Finset ℕ)),
          (∏ p ∈ T, ((p ^ (u.factorization p) - 1 : ℕ) : ℚ)) /
            (Nat.totient (T.lcm (fun p => activeOrder u v r e p)) : ℚ) := by
      rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
      refine Finset.sum_congr rfl fun p _ => by simp
    rw [hbij]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => div_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
    intro T hT
    rw [Finset.mem_image] at hT
    obtain ⟨p, hp, rfl⟩ := hT
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.singleton_subset_iff.mpr hp, Finset.singleton_nonempty p⟩
  have hsum_ge : (1 / (v : ℚ)) * ∑ e ∈ v.divisors, (Nat.totient e : ℚ) *
      ∑ p ∈ activePrimes u v r e,
        ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (Nat.totient (activeOrder u v r e p) : ℚ) ≤
      (1 / (v : ℚ)) * ∑ e ∈ v.divisors, (Nat.totient e : ℚ) *
        ∑ T ∈ (activePrimes u v r e).powerset.filter Finset.Nonempty,
          (∏ p ∈ T, ((p ^ (u.factorization p) - 1 : ℕ) : ℚ)) /
            (Nat.totient (T.lcm (fun p => activeOrder u v r e p)) : ℚ) := by
    gcongr with e he
    exact hsingle_le e he
  refine le_trans ?_ hsum_ge
  have hswap : (1 / (v : ℚ)) * ∑ e ∈ v.divisors, (Nat.totient e : ℚ) *
      ∑ p ∈ activePrimes u v r e,
        ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (Nat.totient (activeOrder u v r e p) : ℚ) =
      ∑ p ∈ u.primeFactors,
        (1 / (v : ℚ)) * ∑ e ∈ v.divisors.filter (fun e => p ∈ activePrimes u v r e),
          (Nat.totient e : ℚ) * (((p ^ u.factorization p - 1 : ℕ) : ℚ) /
            (Nat.totient (activeOrder u v r e p) : ℚ)) := by
    have h1 : ∀ e ∈ v.divisors, (Nat.totient e : ℚ) *
        ∑ p ∈ activePrimes u v r e,
          ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (Nat.totient (activeOrder u v r e p) : ℚ) =
        ∑ p ∈ u.primeFactors,
          if p ∈ activePrimes u v r e then
            (Nat.totient e : ℚ) * (((p ^ u.factorization p - 1 : ℕ) : ℚ) /
              (Nat.totient (activeOrder u v r e p) : ℚ))
          else 0 := by
      intro e _
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun hp => ⟨activePrimes_subset u v r e hp, hp⟩, fun ⟨_, hp⟩ => hp⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter]
  rw [hswap]
  refine le_of_eq (Finset.sum_congr rfl fun p hp => (sum_singleton_prime_eq hv hrv hp).symm)

/-- Strict inequality over the singleton lower bound whenever `u` has at least two distinct
prime factors and the action is nontrivial modulo every prime divisor of `u`. -/
theorem gaussFun_coprimeMetacyclic_gt_singleton_of_two_le_primeFactors
    {u v : ℕ} [NeZero u] [NeZero v] {r : (ZMod u)ˣ}
    (hcop : Nat.Coprime u v) (hrv : r ^ v = 1)
    (hact : ∀ p, p.Prime → p ∣ u → (r : ZMod u).val % p ≠ 1)
    (h2 : 2 ≤ u.primeFactors.card) :
    1 + ∑ p ∈ u.primeFactors,
        (((primeActionOrder u r p).divisors.card - 1 : ℕ) : ℚ) *
          ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (primeActionOrder u r p : ℚ) <
      gaussFun (CoprimeMetacyclic u v r) := by
  classical
  have hu : 0 < u := Nat.pos_of_ne_zero (NeZero.ne u)
  have hv : 0 < v := Nat.pos_of_ne_zero (NeZero.ne v)
  rw [gaussFun_coprimeMetacyclic_eq hcop hrv]
  have hlt : ∑ p ∈ u.primeFactors,
      (((primeActionOrder u r p).divisors.card - 1 : ℕ) : ℚ) *
        ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (primeActionOrder u r p : ℚ) <
      (1 / (v : ℚ)) * ∑ e ∈ v.divisors, (Nat.totient e : ℚ) *
        ∑ T ∈ (activePrimes u v r e).powerset.filter Finset.Nonempty,
          (∏ p ∈ T, ((p ^ (u.factorization p) - 1 : ℕ) : ℚ)) /
            (Nat.totient (T.lcm (fun p => activeOrder u v r e p)) : ℚ) := by
    have hswap : ∑ p ∈ u.primeFactors,
        (((primeActionOrder u r p).divisors.card - 1 : ℕ) : ℚ) *
          ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (primeActionOrder u r p : ℚ) =
        (1 / (v : ℚ)) * ∑ e ∈ v.divisors, (Nat.totient e : ℚ) *
          ∑ p ∈ activePrimes u v r e,
            ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (Nat.totient (activeOrder u v r e p) : ℚ) := by
      have h1 : ∀ e ∈ v.divisors, (Nat.totient e : ℚ) *
          ∑ p ∈ activePrimes u v r e,
            ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (Nat.totient (activeOrder u v r e p) : ℚ) =
          ∑ p ∈ u.primeFactors,
            if p ∈ activePrimes u v r e then
              (Nat.totient e : ℚ) * (((p ^ u.factorization p - 1 : ℕ) : ℚ) /
                (Nat.totient (activeOrder u v r e p) : ℚ))
            else 0 := by
        intro e _
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p
        simp only [Finset.mem_filter]
        exact ⟨fun hp => ⟨activePrimes_subset u v r e hp, hp⟩, fun ⟨_, hp⟩ => hp⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.sum_filter, sum_singleton_prime_eq hv hrv hp]
    rw [hswap]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    refine Finset.sum_lt_sum ?_ ?_
    · intro e _
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hbij : ∑ p ∈ activePrimes u v r e,
          ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (Nat.totient (activeOrder u v r e p) : ℚ) =
          ∑ T ∈ (activePrimes u v r e).image (fun p => ({p} : Finset ℕ)),
            (∏ p ∈ T, ((p ^ (u.factorization p) - 1 : ℕ) : ℚ)) /
              (Nat.totient (T.lcm (fun p => activeOrder u v r e p)) : ℚ) := by
        rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
        refine Finset.sum_congr rfl fun p _ => by simp
      rw [hbij]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ => div_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
      intro T hT
      rw [Finset.mem_image] at hT
      obtain ⟨p, hp, rfl⟩ := hT
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.singleton_subset_iff.mpr hp, Finset.singleton_nonempty p⟩
    · -- Witness strict inequality at `e = v` using `T = {p₁, p₂}`
      refine ⟨v, Nat.mem_divisors.mpr ⟨dvd_rfl, hv.ne'⟩, ?_⟩
      refine mul_lt_mul_of_pos_left ?_ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hv))
      have hPv : activePrimes u v r v = u.primeFactors := by
        ext p
        simp only [activePrimes, Finset.mem_filter, Nat.div_self hv, and_iff_left_iff_imp]
        intro hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hpu := Nat.dvd_of_mem_primeFactors hp
        have h2m := two_le_primeActionOrder hu hp_prime hpu (hact p hp_prime hpu)
        intro hdvd
        have := Nat.le_of_dvd Nat.one_pos hdvd
        omega
      obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp (by omega : 1 < u.primeFactors.card)
      let T₀ : Finset ℕ := {p₁, p₂}
      have hT₀_mem : T₀ ∈ (activePrimes u v r v).powerset.filter Finset.Nonempty := by
        rw [Finset.mem_filter, Finset.mem_powerset, hPv]
        refine ⟨?_, ⟨p₁, Finset.mem_insert_self p₁ {p₂}⟩⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq2
        · exact hp₁
        · rw [Finset.mem_singleton.mp hq2]; exact hp₂
      have hT₀_not_single : T₀ ∉ (activePrimes u v r v).image (fun p => ({p} : Finset ℕ)) := by
        intro hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨q, _, hqeq⟩ := hmem
        have hcard := congrArg Finset.card hqeq
        rw [Finset.card_singleton, Finset.card_pair hpne] at hcard
        omega
      have hT₀_pos : (0 : ℚ) <
          (∏ p ∈ T₀, ((p ^ (u.factorization p) - 1 : ℕ) : ℚ)) /
            (Nat.totient (T₀.lcm (fun p => activeOrder u v r v p)) : ℚ) := by
        have hnum : (0 : ℚ) < ∏ p ∈ T₀, ((p ^ (u.factorization p) - 1 : ℕ) : ℚ) := by
          refine Finset.prod_pos fun p hp => ?_
          have hpu : p ∈ u.primeFactors := by
            rcases Finset.mem_insert.mp hp with rfl | hp2
            · exact hp₁
            · rw [Finset.mem_singleton.mp hp2]; exact hp₂
          have hp_prime := Nat.prime_of_mem_primeFactors hpu
          have ha_pos : 1 ≤ u.factorization p :=
            (hp_prime.dvd_iff_one_le_factorization hu.ne').mp (Nat.dvd_of_mem_primeFactors hpu)
          have hpow : 2 ≤ p ^ u.factorization p :=
            le_trans hp_prime.two_le (Nat.le_self_pow (by omega) p)
          exact Nat.cast_pos.mpr (by omega)
        have hlcm_pos : 0 < T₀.lcm (fun p => activeOrder u v r v p) := by
          refine Nat.pos_of_ne_zero ?_
          intro h0
          rw [Finset.lcm_eq_zero_iff] at h0
          obtain ⟨p, hp, hp0⟩ := h0
          have hpu : p ∈ u.primeFactors := by
            rcases Finset.mem_insert.mp hp with rfl | hp2
            · exact hp₁
            · rw [Finset.mem_singleton.mp hp2]; exact hp₂
          have hp_prime := Nat.prime_of_mem_primeFactors hpu
          have ha_pos : 0 < activeOrder u v r v p := by
            unfold activeOrder
            rw [Nat.div_self hv, Nat.gcd_one_right, Nat.div_one]
            exact primeActionOrder_pos r p hp_prime.ne_zero
          omega
        exact div_pos hnum (Nat.cast_pos.mpr (Nat.totient_pos.mpr hlcm_pos))
      have hbij : ∑ p ∈ activePrimes u v r v,
          ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (Nat.totient (activeOrder u v r v p) : ℚ) =
          ∑ T ∈ (activePrimes u v r v).image (fun p => ({p} : Finset ℕ)),
            (∏ p ∈ T, ((p ^ (u.factorization p) - 1 : ℕ) : ℚ)) /
              (Nat.totient (T.lcm (fun p => activeOrder u v r v p)) : ℚ) := by
        rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
        refine Finset.sum_congr rfl fun p _ => by simp
      rw [hbij]
      have hsub : (activePrimes u v r v).image (fun p => ({p} : Finset ℕ)) ⊆
          (activePrimes u v r v).powerset.filter Finset.Nonempty := by
        intro T hT
        rw [Finset.mem_image] at hT
        obtain ⟨p, hp, rfl⟩ := hT
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.singleton_subset_iff.mpr hp, Finset.singleton_nonempty p⟩
      have hle_ins : ∑ T ∈ insert T₀ ((activePrimes u v r v).image (fun p => ({p} : Finset ℕ))),
          (∏ p ∈ T, ((p ^ (u.factorization p) - 1 : ℕ) : ℚ)) /
            (Nat.totient (T.lcm (fun p => activeOrder u v r v p)) : ℚ) ≤
          ∑ T ∈ (activePrimes u v r v).powerset.filter Finset.Nonempty,
            (∏ p ∈ T, ((p ^ (u.factorization p) - 1 : ℕ) : ℚ)) /
              (Nat.totient (T.lcm (fun p => activeOrder u v r v p)) : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hT₀_mem hsub)
          (fun _ _ _ => div_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
      rw [Finset.sum_insert hT₀_not_single] at hle_ins
      linarith
  linarith

/-- Exact closed-form evaluation when `u = p ^ a` is a prime power: all subsets of `P(e)` are
singletons, so `gaussFun` equals the exact singleton formula. -/
theorem gaussFun_coprimeMetacyclic_prime_pow_eq {p a v : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    [NeZero v] {r : (ZMod (p ^ a))ˣ} (hcop : Nat.Coprime (p ^ a) v) (hrv : r ^ v = 1) :
    haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
    gaussFun (CoprimeMetacyclic (p ^ a) v r) =
      1 + (((primeActionOrder (p ^ a) r p).divisors.card - 1 : ℕ) : ℚ) *
        ((p ^ a - 1 : ℕ) : ℚ) / (primeActionOrder (p ^ a) r p : ℚ) := by
  classical
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have hu : 0 < p ^ a := pow_pos hp.pos a
  have hv : 0 < v := Nat.pos_of_ne_zero (NeZero.ne v)
  have hpf : (p ^ a).primeFactors = {p} := by
    rw [Nat.primeFactors_pow p (by omega : a ≠ 0), hp.primeFactors]
  have hfac : (p ^ a).factorization p = a := by simp [hp.factorization_pow]
  rw [gaussFun_coprimeMetacyclic_eq hcop hrv]
  congr 1
  have hinner : ∀ e ∈ v.divisors,
      ∑ T ∈ (activePrimes (p ^ a) v r e).powerset.filter Finset.Nonempty,
        (∏ q ∈ T, ((q ^ ((p ^ a).factorization q) - 1 : ℕ) : ℚ)) /
          (Nat.totient (T.lcm (fun q => activeOrder (p ^ a) v r e q)) : ℚ) =
      if p ∈ activePrimes (p ^ a) v r e then
        ((p ^ a - 1 : ℕ) : ℚ) / (Nat.totient (activeOrder (p ^ a) v r e p) : ℚ)
      else 0 := by
    intro e _
    by_cases hpe : p ∈ activePrimes (p ^ a) v r e
    · have hPe : activePrimes (p ^ a) v r e = {p} := by
        ext q
        constructor
        · intro hq
          have := activePrimes_subset (p ^ a) v r e hq
          rwa [hpf] at this
        · intro hq
          rw [Finset.mem_singleton.mp hq]
          exact hpe
      have hpow_ne : ({p} : Finset ℕ).powerset.filter Finset.Nonempty = {{p}} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        constructor
        · rintro ⟨hsub, ⟨x, hx⟩⟩
          have hxp : x = p := Finset.mem_singleton.mp (hsub hx)
          subst hxp
          exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hx)
        · rintro rfl
          exact ⟨Finset.Subset.refl _, Finset.singleton_nonempty p⟩
      simp only [hpe, ↓reduceIte]
      rw [hPe, hpow_ne, Finset.sum_singleton]
      simp [hp.factorization_self]
    · have hPe : activePrimes (p ^ a) v r e = ∅ := by
        ext q
        simp only [Finset.notMem_empty, iff_false]
        intro hq
        have hqp : q = p := Finset.mem_singleton.mp (hpf ▸ activePrimes_subset (p ^ a) v r e hq)
        exact hpe (hqp ▸ hq)
      simp only [hpe, ↓reduceIte]
      rw [hPe]
      have hemp : (∅ : Finset ℕ).powerset.filter Finset.Nonempty = ∅ := by
        ext T
        simp
      rw [hemp, Finset.sum_empty]
  have hsum : (1 / (v : ℚ)) * ∑ e ∈ v.divisors, (Nat.totient e : ℚ) *
      ∑ T ∈ (activePrimes (p ^ a) v r e).powerset.filter Finset.Nonempty,
        (∏ q ∈ T, ((q ^ ((p ^ a).factorization q) - 1 : ℕ) : ℚ)) /
          (Nat.totient (T.lcm (fun q => activeOrder (p ^ a) v r e q)) : ℚ) =
      (1 / (v : ℚ)) * ∑ e ∈ v.divisors.filter (fun e => p ∈ activePrimes (p ^ a) v r e),
        (Nat.totient e : ℚ) *
          (((p ^ (p ^ a).factorization p - 1 : ℕ) : ℚ) /
            (Nat.totient (activeOrder (p ^ a) v r e p) : ℚ)) := by
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [hinner e he, hfac]
    split_ifs <;> simp
  rw [hsum, sum_singleton_prime_eq hv hrv (by rw [hpf]; exact Finset.mem_singleton_self p), hfac]

/-! ### Concrete witnesses -/

/-- Exact formula specialized to a prime `u = p`. -/
theorem gaussFun_coprimeMetacyclic_prime_eq {p v : ℕ} (hp : p.Prime) [NeZero v]
    {r : (ZMod p)ˣ} (hcop : Nat.Coprime p v) (hrv : r ^ v = 1) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    gaussFun (CoprimeMetacyclic p v r) =
      1 + (((orderOf r).divisors.card - 1 : ℕ) : ℚ) * ((p - 1 : ℕ) : ℚ) / (orderOf r : ℚ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have haux : ∀ {m : ℕ} [NeZero m] (hm : m = p ^ 1) (r' : (ZMod m)ˣ),
      Nat.Coprime m v → r' ^ v = 1 →
      gaussFun (CoprimeMetacyclic m v r') =
        1 + (((primeActionOrder m r' p).divisors.card - 1 : ℕ) : ℚ) *
          ((p ^ 1 - 1 : ℕ) : ℚ) / (primeActionOrder m r' p : ℚ) := by
    rintro _ _ rfl r' hcop' hrv'
    exact gaussFun_coprimeMetacyclic_prime_pow_eq hp le_rfl hcop' hrv'
  have h := haux (pow_one p).symm r hcop hrv
  have hord : primeActionOrder p r p = orderOf r := by
    rw [primeActionOrder_of_dvd dvd_rfl, ZMod.unitsMap_self, MonoidHom.id_apply]
  rw [h, hord, pow_one]

/-- Exact value for `ℤ/pℤ ⋊ ℤ/q^kℤ` where `p, q` are primes with `q ∣ p - 1`, `k ≥ 1`,
and `r : (ZMod p)ˣ` has order `q`. -/
theorem gaussFun_prime_semidirect_prime_pow {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q ∣ p - 1) (hk : 1 ≤ k) {r : (ZMod p)ˣ} (hr : orderOf r = q) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    haveI : NeZero (q ^ k) := ⟨pow_ne_zero k hq.ne_zero⟩
    gaussFun (CoprimeMetacyclic p (q ^ k) r) = 1 + ((p : ℚ) - 1) / (q : ℚ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (q ^ k) := ⟨pow_ne_zero k hq.ne_zero⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hq_lt_p : q < p := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hqp) (by omega)
  have hcop : Nat.Coprime p (q ^ k) :=
    ((Nat.coprime_primes hp hq).mpr hq_lt_p.ne').pow_right k
  have hrv : r ^ (q ^ k) = 1 := by
    have hmul : q * q ^ (k - 1) = q ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [← hmul, pow_mul, ← hr, pow_orderOf_eq_one, one_pow]
  have hdiv : q.divisors.card = 2 := by
    rw [hq.divisors, Finset.card_pair hq.ne_one.symm]
  rw [gaussFun_coprimeMetacyclic_prime_eq hp hcop hrv, hr, hdiv]
  have hp1_le : 1 ≤ p := hp.one_le
  rw [Nat.cast_sub hp1_le]
  norm_num

/-- Exact witness `gaussFun (CoprimeMetacyclic 3 (2 ^ k) (-1)) = 2` for every `k ≥ 1`. -/
theorem gaussFun_three_semidirect_two_pow {k : ℕ} (hk : 1 ≤ k) :
    gaussFun (CoprimeMetacyclic 3 (2 ^ k) (-1)) = 2 := by
  have hord : orderOf (-1 : (ZMod 3)ˣ) = 2 := by
    rw [orderOf_eq_iff (by decide : 0 < 2)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m
    decide
  have h := gaussFun_prime_semidirect_prime_pow Nat.prime_three Nat.prime_two
    (by decide : 2 ∣ 3 - 1) hk hord
  norm_num at h
  exact h

/-- Exact witness `gaussFun (CoprimeMetacyclic 5 (2 ^ k) r) = 3` for `k ≥ 2` and `r ≡ 2 (mod 5)`. -/
theorem gaussFun_five_semidirect_order_four {k : ℕ} (hk : 2 ≤ k) {r : (ZMod 5)ˣ}
    (hr : (r : ZMod 5) = 2) :
    gaussFun (CoprimeMetacyclic 5 (2 ^ k) r) = 3 := by
  have hr_eq : r = zmodFiveUnitTwo := Units.ext hr
  subst hr_eq
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hcop : Nat.Coprime 5 (2 ^ k) := (by decide : Nat.Coprime 5 2).pow_right k
  have hrv : zmodFiveUnitTwo ^ (2 ^ k) = 1 := by
    have h4 : 4 ∣ 2 ^ k := by
      have : 2 ^ 2 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk
      simpa using this
    obtain ⟨m, hm⟩ := h4
    rw [hm, pow_mul, ← orderOf_zmodFiveUnitTwo, pow_orderOf_eq_one, one_pow]
  have hdiv : (4 : ℕ).divisors.card = 3 := by decide
  rw [gaussFun_coprimeMetacyclic_prime_eq (by decide : Nat.Prime 5) hcop hrv,
    orderOf_zmodFiveUnitTwo, hdiv]
  norm_num

/-! ### Burnside normal `p`-complement and Hölder Z-group structure theorem -/

/-- **Burnside's normal `p`-complement theorem:** if a Sylow `p`-subgroup `P` of a finite group
`G` lies in the center of its normalizer (`N_G(P) ≤ C_G(P)`), then `P` has a normal complement
`K ⊴ G` whose order is coprime to `p`. -/
theorem exists_normal_complement_of_sylow_le_center_normalizer
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hP : Subgroup.normalizer (P : Subgroup G) ≤ Subgroup.centralizer (P : Set G)) :
    ∃ K : Subgroup G, K.Normal ∧ K.IsComplement' (P : Subgroup G) ∧ ¬ p ∣ Nat.card K :=
  ⟨(MonoidHom.transferSylow P hP).ker, inferInstance,
    MonoidHom.ker_transferSylow_isComplement' P hP,
    MonoidHom.not_dvd_card_ker_transferSylow P hP⟩

private theorem isZGroup_of_allSylowCyclic {G : Type*} [Group G]
    (hG : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) : IsZGroup G :=
  ⟨fun p hp P => haveI : Fact p.Prime := ⟨hp⟩; hG p P⟩

private theorem exists_pow_eq_of_isCyclic {H : Type*} [Group H] [Finite H] [IsCyclic H]
    (a : H) (ha : Subgroup.zpowers a = ⊤) (x : H) : ∃ k : ℕ, a ^ k = x := by
  have hx : x ∈ Subgroup.zpowers a := ha.symm ▸ Subgroup.mem_top x
  obtain ⟨m, rfl⟩ := hx
  have hord_pos : 0 < orderOf a := orderOf_pos a
  have h1 : 0 ≤ m % (orderOf a : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hord_pos.ne')
  refine ⟨(m % (orderOf a : ℤ)).toNat, ?_⟩
  change a ^ (m % (orderOf a : ℤ)).toNat = a ^ m
  have hdiv : m = (orderOf a : ℤ) * (m / (orderOf a : ℤ)) + m % (orderOf a : ℤ) :=
    (Int.mul_ediv_add_emod m (orderOf a : ℤ)).symm
  conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
  rw [← zpow_natCast, Int.toNat_of_nonneg h1]

private theorem exists_generator_orderOf_eq_card {H : Type*} [Group H] [Finite H] [IsCyclic H] :
    ∃ a : H, Subgroup.zpowers a = ⊤ ∧ orderOf a = Nat.card H := by
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := H)
  have hzp : Subgroup.zpowers a = ⊤ := by
    ext x
    simp [ha x]
  refine ⟨a, hzp, ?_⟩
  rw [← Nat.card_zpowers, hzp, Subgroup.card_top]

/-- **Burnside–Hölder Z-group structure theorem:** every finite group `G` all of whose Sylow
subgroups are cyclic is isomorphic to an explicit split coprime metacyclic group
`CoprimeMetacyclic u v r` with `Nat.Coprime u v`, `Odd u`, `r ^ v = 1`, and active commutator
action `(r : ZMod u).val % p ≠ 1` modulo every prime divisor `p ∣ u`. -/
theorem allSylowCyclic_equiv_coprimeMetacyclic {G : Type*} [Group G] [Fintype G]
    (hG : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) :
    ∃ (u v : ℕ) (_ : NeZero u) (_ : NeZero v) (r : (ZMod u)ˣ),
      Nat.Coprime u v ∧ Odd u ∧ r ^ v = 1 ∧
      (∀ p, p.Prime → p ∣ u → (r : ZMod u).val % p ≠ 1) ∧
      Nonempty (G ≃* CoprimeMetacyclic u v r) := by
  have : IsZGroup G := isZGroup_of_allSylowCyclic hG
  let U : Subgroup G := commutator G
  have hU_cyc : IsCyclic U := IsZGroup.isCyclic_commutator G
  have hcop_U : Nat.Coprime (Nat.card U) U.index := IsZGroup.coprime_commutator_index G
  obtain ⟨V, hUV⟩ := Subgroup.exists_right_complement'_of_coprime hcop_U
  have hV_eqv : Abelianization G ≃* V := hUV.symm.QuotientMulEquiv
  have hV_cyc : IsCyclic V := isCyclic_of_surjective _ hV_eqv.surjective
  let u := Nat.card U
  let v := Nat.card V
  have hu : 0 < u := Nat.card_pos
  have hv : 0 < v := Nat.card_pos
  have : NeZero u := ⟨hu.ne'⟩
  have : NeZero v := ⟨hv.ne'⟩
  have hv_idx : v = U.index := hUV.card_right
  have hcop : Nat.Coprime u v := by rwa [hv_idx]
  obtain ⟨a, ha_gen, ha_ord⟩ := exists_generator_orderOf_eq_card (H := U)
  obtain ⟨b, hb_gen, hb_ord⟩ := exists_generator_orderOf_eq_card (H := V)
  have ha_val_ord : orderOf (a : G) = u := by
    rw [Subgroup.orderOf_coe, ha_ord]
  have hb_val_ord : orderOf (b : G) = v := by
    rw [Subgroup.orderOf_coe, hb_ord]
  have ha_pow_u : (a : G) ^ u = 1 := by rw [← ha_val_ord]; exact pow_orderOf_eq_one _
  have hb_pow_v : (b : G) ^ v = 1 := by rw [← hb_val_ord]; exact pow_orderOf_eq_one _
  -- Conjugation by `b` and `b⁻¹` on `a`
  have hconj_mem : (b : G) * (a : G) * (b : G)⁻¹ ∈ U := by
    simpa [mul_assoc] using (inferInstance : U.Normal).conj_mem (a : G) a.2 (b : G)
  have hconj_inv_mem : (b : G)⁻¹ * (a : G) * (b : G) ∈ U := by
    simpa [mul_assoc] using (inferInstance : U.Normal).conj_mem (a : G) a.2 (b : G)⁻¹
  obtain ⟨k₁, hk₁⟩ := exists_pow_eq_of_isCyclic a ha_gen ⟨_, hconj_mem⟩
  obtain ⟨k₂, hk₂⟩ := exists_pow_eq_of_isCyclic a ha_gen ⟨_, hconj_inv_mem⟩
  have hk₁_val : (b : G) * (a : G) * (b : G)⁻¹ = (a : G) ^ k₁ := by
    have := congrArg Subtype.val hk₁
    simpa using this.symm
  have hk₂_val : (b : G)⁻¹ * (a : G) * (b : G) = (a : G) ^ k₂ := by
    have := congrArg Subtype.val hk₂
    simpa using this.symm
  have hinv_k : ((k₁ : ZMod u) * (k₂ : ZMod u)) = 1 := by
    have h1 : (a : G) ^ (k₁ * k₂) = (a : G) := by
      calc
        (a : G) ^ (k₁ * k₂) = ((a : G) ^ k₁) ^ k₂ := pow_mul _ _ _
        _ = ((b : G) * (a : G) * (b : G)⁻¹) ^ k₂ := by rw [hk₁_val]
        _ = (b : G) * (a : G) ^ k₂ * (b : G)⁻¹ := by rw [conj_pow]
        _ = (b : G) * ((b : G)⁻¹ * (a : G) * (b : G)) * (b : G)⁻¹ := by rw [hk₂_val]
        _ = (a : G) := by group
    have hpow_eq : (a : G) ^ (k₁ * k₂) = (a : G) ^ 1 := by simpa using h1
    have hmod : k₁ * k₂ ≡ 1 [MOD u] := by
      rw [← ha_val_ord]
      exact pow_eq_pow_iff_modEq.mp hpow_eq
    have hcast : ((k₁ * k₂ : ℕ) : ZMod u) = (1 : ZMod u) := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      exact hmod
    simpa [Nat.cast_mul] using hcast
  let r : (ZMod u)ˣ := Units.mkOfMulEqOne (k₁ : ZMod u) (k₂ : ZMod u) hinv_k
  have hconj_pow_r : ∀ n : ℕ, (b : G) ^ n * (a : G) * ((b : G) ^ n)⁻¹ = (a : G) ^ ((r ^ n : (ZMod u)ˣ) : ZMod u).val := by
    intro n
    have h1 : ∀ m : ℕ, (b : G) ^ m * (a : G) * ((b : G) ^ m)⁻¹ = (a : G) ^ (k₁ ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        calc
          (b : G) ^ (m + 1) * (a : G) * ((b : G) ^ (m + 1))⁻¹
            = (b : G) * ((b : G) ^ m * (a : G) * ((b : G) ^ m)⁻¹) * (b : G)⁻¹ := by
              rw [pow_succ', mul_inv_rev]; group
          _ = (b : G) * (a : G) ^ (k₁ ^ m) * (b : G)⁻¹ := by rw [ih]
          _ = ((b : G) * (a : G) * (b : G)⁻¹) ^ (k₁ ^ m) := conj_pow.symm
          _ = ((a : G) ^ k₁) ^ (k₁ ^ m) := by rw [hk₁_val]
          _ = (a : G) ^ (k₁ ^ (m + 1)) := by rw [← pow_mul, ← pow_succ']
    rw [h1 n]
    have hrn : ((r ^ n : (ZMod u)ˣ) : ZMod u).val = k₁ ^ n % u := by
      have hcast : ((r ^ n : (ZMod u)ˣ) : ZMod u) = ((k₁ ^ n : ℕ) : ZMod u) := by
        rw [Units.val_pow_eq_pow_val, Nat.cast_pow]
        rfl
      rw [hcast, ZMod.val_natCast]
    rw [hrn, pow_mod_of_pow_eq_one ha_pow_u]
  have hrv : r ^ v = 1 := by
    have hv_eq := hconj_pow_r v
    rw [hb_pow_v, inv_one, one_mul, mul_one] at hv_eq
    have hpow1 : (a : G) ^ ((r ^ v : (ZMod u)ˣ) : ZMod u).val = (a : G) ^ 1 := by
      simpa using hv_eq.symm
    have hmod : ((r ^ v : (ZMod u)ˣ) : ZMod u).val ≡ 1 [MOD u] := by
      have hm := pow_eq_pow_iff_modEq.mp hpow1
      rwa [ha_val_ord] at hm
    apply Units.ext
    rw [Units.val_one]
    have hcast : ((((r ^ v : (ZMod u)ˣ) : ZMod u).val : ℕ) : ZMod u) = (1 : ZMod u) := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      exact hmod
    simpa [ZMod.natCast_zmod_val] using hcast
  -- Construct the explicit isomorphism `Φ : CoprimeMetacyclic u v r ≃* G`
  let Φhom : CoprimeMetacyclic u v r →* G :=
    { toFun := fun g => (a : G) ^ g.fst.val * (b : G) ^ g.snd.val
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by
        have hcomm_ab : (b : G) ^ g₁.snd.val * (a : G) ^ g₂.fst.val =
            (a : G) ^ (((metacyclicTwist u v r g₁.snd : ZMod u).val) * g₂.fst.val) *
              (b : G) ^ g₁.snd.val := by
          have hconj_x : (b : G) ^ g₁.snd.val * (a : G) ^ g₂.fst.val * ((b : G) ^ g₁.snd.val)⁻¹ =
              (a : G) ^ (((metacyclicTwist u v r g₁.snd : ZMod u).val) * g₂.fst.val) := by
            rw [← conj_pow, hconj_pow_r g₁.snd.val, ← pow_mul, metacyclicTwist_eq hrv hv]
          calc
            (b : G) ^ g₁.snd.val * (a : G) ^ g₂.fst.val
              = ((b : G) ^ g₁.snd.val * (a : G) ^ g₂.fst.val * ((b : G) ^ g₁.snd.val)⁻¹) *
                  (b : G) ^ g₁.snd.val := by group
            _ = (a : G) ^ (((metacyclicTwist u v r g₁.snd : ZMod u).val) * g₂.fst.val) *
                  (b : G) ^ g₁.snd.val := by rw [hconj_x]
        have hfst_pow : (a : G) ^ (g₁ * g₂).fst.val =
            (a : G) ^ g₁.fst.val *
              (a : G) ^ (((metacyclicTwist u v r g₁.snd : ZMod u).val) * g₂.fst.val) := by
          rw [coprimeMetacyclic_mul_fst, ZMod.val_add, ZMod.val_mul,
            pow_mod_of_pow_eq_one ha_pow_u, pow_add, pow_mod_of_pow_eq_one ha_pow_u]
        have hsnd_pow : (b : G) ^ (g₁ * g₂).snd.val = (b : G) ^ g₁.snd.val * (b : G) ^ g₂.snd.val := by
          rw [coprimeMetacyclic_mul_snd, ZMod.val_add, pow_mod_of_pow_eq_one hb_pow_v, pow_add]
        change (a : G) ^ (g₁ * g₂).fst.val * (b : G) ^ (g₁ * g₂).snd.val = _
        rw [hfst_pow, hsnd_pow]
        calc
          (a : G) ^ g₁.fst.val *
                (a : G) ^ ((metacyclicTwist u v r g₁.snd : ZMod u).val * g₂.fst.val) *
              ((b : G) ^ g₁.snd.val * (b : G) ^ g₂.snd.val)
            = (a : G) ^ g₁.fst.val *
                ((a : G) ^ ((metacyclicTwist u v r g₁.snd : ZMod u).val * g₂.fst.val) *
                  (b : G) ^ g₁.snd.val) *
                (b : G) ^ g₂.snd.val := by group
          _ = (a : G) ^ g₁.fst.val *
                ((b : G) ^ g₁.snd.val * (a : G) ^ g₂.fst.val) *
                (b : G) ^ g₂.snd.val := by rw [← hcomm_ab]
          _ = ((a : G) ^ g₁.fst.val * (b : G) ^ g₁.snd.val) *
                ((a : G) ^ g₂.fst.val * (b : G) ^ g₂.snd.val) := by group }
  have hΦ_inj : Function.Injective Φhom := by
    rw [injective_iff_map_eq_one']
    intro g
    constructor
    · intro hfg
      change (a : G) ^ g.fst.val * (b : G) ^ g.snd.val = 1 at hfg
      have ha_eq : (a : G) ^ g.fst.val = ((b : G) ^ g.snd.val)⁻¹ := eq_inv_of_mul_eq_one_left hfg
      have hmemU : (a : G) ^ g.fst.val ∈ U := U.pow_mem a.2 _
      have hmemV : (a : G) ^ g.fst.val ∈ V := ha_eq ▸ V.inv_mem (V.pow_mem b.2 _)
      have hbot : (a : G) ^ g.fst.val = 1 :=
        Subgroup.mem_bot.mp (hUV.disjoint.le_bot ⟨hmemU, hmemV⟩)
      have hbotV : (b : G) ^ g.snd.val = 1 := by
        rw [hbot, one_mul] at hfg
        exact hfg
      have h1 : g.fst.val = 0 := by
        have hdvd : orderOf (a : G) ∣ g.fst.val := orderOf_dvd_of_pow_eq_one hbot
        rw [ha_val_ord] at hdvd
        exact Nat.eq_zero_of_dvd_of_lt hdvd g.fst.val_lt
      have h2 : g.snd.val = 0 := by
        have hdvd : orderOf (b : G) ∣ g.snd.val := orderOf_dvd_of_pow_eq_one hbotV
        rw [hb_val_ord] at hdvd
        exact Nat.eq_zero_of_dvd_of_lt hdvd g.snd.val_lt
      exact CoprimeMetacyclic.ext ((ZMod.val_eq_zero _).mp h1) ((ZMod.val_eq_zero _).mp h2)
    · intro h; rw [h, map_one]
  have hcard_eq : Fintype.card (CoprimeMetacyclic u v r) = Fintype.card G := by
    rw [card_coprimeMetacyclic, ← Nat.card_eq_fintype_card (α := G)]
    exact hUV.card_mul_card
  let Φ : CoprimeMetacyclic u v r ≃* G :=
    MulEquiv.ofBijective Φhom ((Fintype.bijective_iff_injective_and_card Φhom).mpr ⟨hΦ_inj, hcard_eq⟩)
  -- Active commutator condition: if `(r : ZMod u).val % p = 1`, we get an abelian quotient of `U`
  have hact : ∀ p, p.Prime → p ∣ u → (r : ZMod u).val % p ≠ 1 := by
    intro p hp hpu hmod1
    have : NeZero p := ⟨hp.ne_zero⟩
    have hrp : ZMod.castHom hpu (ZMod p) (r : ZMod u) = 1 := by
      have h := congrArg Units.val ((zmod_unitsMap_eq_one_iff_mod hu hp hpu).mpr hmod1)
      simpa [ZMod.unitsMap_def] using h
    let ψ : CoprimeMetacyclic u v r →* Multiplicative (ZMod p) :=
      { toFun := fun g => Multiplicative.ofAdd (ZMod.castHom hpu (ZMod p) g.fst)
        map_one' := by simp
        map_mul' := fun g₁ g₂ => by
          change Multiplicative.ofAdd (ZMod.castHom hpu (ZMod p)
            (g₁.fst + (metacyclicTwist u v r g₁.snd : ZMod u) * g₂.fst)) =
            Multiplicative.ofAdd (ZMod.castHom hpu (ZMod p) g₁.fst +
              ZMod.castHom hpu (ZMod p) g₂.fst)
          rw [metacyclicTwist_eq hrv hv, Units.val_pow_eq_pow_val, map_add, map_mul, map_pow,
            hrp, one_pow, one_mul] }
    let projV : CoprimeMetacyclic u v r →* Multiplicative (ZMod v) :=
      { toFun := fun g => Multiplicative.ofAdd g.snd
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hcomm_le_ker1 : commutator (CoprimeMetacyclic u v r) ≤ ψ.ker :=
      Abelianization.commutator_subset_ker ψ
    have hcomm_le_ker2 : commutator (CoprimeMetacyclic u v r) ≤ projV.ker :=
      Abelianization.commutator_subset_ker projV
    have hcomm_lt : commutator (CoprimeMetacyclic u v r) < projV.ker := by
      refine lt_of_le_of_ne hcomm_le_ker2 fun heq => ?_
      have h1_mem : (⟨1, 0⟩ : CoprimeMetacyclic u v r) ∈ projV.ker := by
        show Multiplicative.ofAdd (0 : ZMod v) = 1
        rfl
      have h1_ker : (⟨1, 0⟩ : CoprimeMetacyclic u v r) ∈ ψ.ker :=
        hcomm_le_ker1 (heq.symm ▸ h1_mem)
      have h10 : (1 : ZMod p) = 0 := by
        have h : ZMod.castHom hpu (ZMod p) (1 : ZMod u) = 0 := congrArg Multiplicative.toAdd h1_ker
        rwa [map_one] at h
      have hval := congrArg ZMod.val h10
      rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt] at hval
      omega
    have hcard_comm : Nat.card (commutator (CoprimeMetacyclic u v r)) = u := by
      have hmap : (commutator (CoprimeMetacyclic u v r)).map Φ.toMonoidHom = commutator G := by
        rw [commutator_def, commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
          MonoidHom.range_eq_top.mpr Φ.surjective]
      have heqv_c := Subgroup.equivMapOfInjective (commutator (CoprimeMetacyclic u v r))
        Φ.toMonoidHom Φ.injective
      rw [Nat.card_congr heqv_c.toEquiv, hmap]
    have hcard_projV_ker : Nat.card projV.ker = u := by
      let eK : projV.ker ≃ ZMod u :=
        { toFun := fun g => g.1.fst
          invFun := fun x => ⟨⟨x, 0⟩, rfl⟩
          left_inv := fun ⟨⟨x, y⟩, hy⟩ => by
            have hy0 : y = 0 := Multiplicative.ofAdd.injective hy
            apply Subtype.ext; apply CoprimeMetacyclic.ext <;> simp [hy0]
          right_inv := fun _ => rfl }
      rw [Nat.card_congr eK, Nat.card_eq_fintype_card, ZMod.card]
    have hlt_card : Nat.card (commutator (CoprimeMetacyclic u v r)) < Nat.card projV.ker := by
      have hle : Nat.card (commutator (CoprimeMetacyclic u v r)) ≤ Nat.card projV.ker :=
        Subgroup.card_le_of_le hcomm_lt.le
      refine lt_of_le_of_ne hle fun heq => hcomm_lt.ne ?_
      exact Subgroup.eq_of_le_of_card_ge hcomm_lt.le heq.ge
    omega
  exact ⟨u, v, inferInstance, inferInstance, r, hcop, odd_of_active_metacyclic hu hact,
    hrv, hact, ⟨Φ.symm⟩⟩

/-! ### Complete classification of Z-groups below `4` -/

private theorem prime_sub_one_dvd_pow_sub_one (p a : ℕ) : p - 1 ∣ p ^ a - 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · have h1 : 1 ≤ p ^ a := Nat.one_le_pow a p hp
      have heq : p ^ (a + 1) - 1 = p * (p ^ a - 1) + (p - 1) := by
        zify [h1, hp, Nat.one_le_pow (a + 1) p hp]
        ring
      rw [heq]
      exact dvd_add (ih.mul_left p) dvd_rfl

private theorem card_divisors_eq_two_iff {n : ℕ} (hn : 1 ≤ n) :
    n.divisors.card = 2 ↔ n.Prime := by
  constructor
  · intro hcard
    have hne1 : n ≠ 1 := fun h => by subst h; simp at hcard
    have hl_prime : n.minFac.Prime := Nat.minFac_prime hne1
    have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact Nat.one_mem_divisors.mpr (by omega)
      · rw [Finset.mem_singleton.mp hx2]; exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have heq : ({1, n} : Finset ℕ) = n.divisors :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair (by omega)])
    have hmin_mem : n.minFac ∈ ({1, n} : Finset ℕ) := by
      rw [heq, Nat.mem_divisors]
      exact ⟨Nat.minFac_dvd n, by omega⟩
    rcases Finset.mem_insert.mp hmin_mem with h1 | h2
    · exact absurd h1 hl_prime.ne_one
    · rw [Finset.mem_singleton.mp h2] at hl_prime
      exact hl_prime
  · intro hp
    rw [hp.divisors, Finset.card_pair hp.ne_one.symm]

private theorem exists_prime_sq_of_card_divisors_eq_three {n : ℕ} (hn : 1 ≤ n)
    (hcard : n.divisors.card = 3) : ∃ l : ℕ, l.Prime ∧ n = l ^ 2 := by
  have hne1 : n ≠ 1 := fun h => by subst h; simp at hcard
  set l := n.minFac
  have hl : l.Prime := Nat.minFac_prime hne1
  have hln : l ∣ n := Nat.minFac_dvd n
  have hne_ln : l ≠ n := fun h => by
    have hn_prime : n.Prime := h ▸ hl
    have := (card_divisors_eq_two_iff hn).mpr hn_prime
    omega
  have hl_lt_n : l < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hln) hne_ln
  have hsub : ({1, l, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Nat.one_mem_divisors.mpr (by omega)
    · rcases Finset.mem_insert.mp hx' with rfl | hx''
      · exact Nat.mem_divisors.mpr ⟨hln, by omega⟩
      · rw [Finset.mem_singleton.mp hx'']; exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hcard3 : ({1, l, n} : Finset ℕ).card = 3 := by
    have h1l : (1 : ℕ) ∉ ({l, n} : Finset ℕ) := by
      simp [hl.ne_one.symm, hne1.symm]
    rw [Finset.card_insert_of_notMem h1l, Finset.card_pair hne_ln]
  have heq : ({1, l, n} : Finset ℕ) = n.divisors :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard3])
  have hdiv_mem : n / l ∈ ({1, l, n} : Finset ℕ) := by
    rw [heq, Nat.mem_divisors]
    exact ⟨Nat.div_dvd_of_dvd hln, by omega⟩
  have hmul : l * (n / l) = n := Nat.mul_div_cancel' hln
  rcases Finset.mem_insert.mp hdiv_mem with h1 | h'
  · rw [h1, mul_one] at hmul; exact absurd hmul hne_ln
  · rcases Finset.mem_insert.mp h' with h2 | h3
    · refine ⟨l, hl, ?_⟩
      rw [h2] at hmul
      rw [← hmul, sq]
    · have h3' : n / l = n := Finset.mem_singleton.mp h3
      rw [h3'] at hmul
      have := hl.two_le
      nlinarith

/-- Integer factorization of the single-prime contribution `C_p = (τ(m) - 1) * (p^a - 1) / m`. -/
private theorem single_prime_contrib_eq_nat {p a m : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (hm_dvd : m ∣ p - 1) (hm2 : 2 ≤ m) :
    (((m.divisors.card - 1 : ℕ) : ℚ) * ((p ^ a - 1 : ℕ) : ℚ) / (m : ℚ)) =
      (((m.divisors.card - 1) * ((p ^ a - 1) / m) : ℕ) : ℚ) ∧
      1 ≤ m.divisors.card - 1 ∧ 1 ≤ (p ^ a - 1) / m := by
  have hdvd : m ∣ p ^ a - 1 := hm_dvd.trans (prime_sub_one_dvd_pow_sub_one p a)
  have hm_pos : 0 < m := by omega
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hpa_pos : 0 < p ^ a - 1 := by
    have : 2 ≤ p ^ a := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  have hq_pos : 1 ≤ (p ^ a - 1) / m := Nat.div_pos (Nat.le_of_dvd hpa_pos hdvd) hm_pos
  have ht_pos : 1 ≤ m.divisors.card - 1 := by
    have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact Nat.one_mem_divisors.mpr hm_pos.ne'
      · rw [Finset.mem_singleton.mp hx2]; exact Nat.mem_divisors.mpr ⟨dvd_rfl, hm_pos.ne'⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (by omega)] at hcard
    omega
  refine ⟨?_, ht_pos, hq_pos⟩
  rw [Nat.cast_mul, Nat.cast_div hdvd hm_ne]
  ring

private theorem single_prime_contrib_eq_one_iff {p a m : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (hm_dvd : m ∣ p - 1) (hm2 : 2 ≤ m) :
    (m.divisors.card - 1) * ((p ^ a - 1) / m) = 1 ↔ p = 3 ∧ a = 1 ∧ m = 2 := by
  have hdvd : m ∣ p ^ a - 1 := hm_dvd.trans (prime_sub_one_dvd_pow_sub_one p a)
  have hmul : m * ((p ^ a - 1) / m) = p ^ a - 1 := Nat.mul_div_cancel' hdvd
  constructor
  · intro h1
    have ht1 : m.divisors.card - 1 = 1 := (mul_eq_one.mp h1).1
    have hq1 : (p ^ a - 1) / m = 1 := (mul_eq_one.mp h1).2
    have hcard2 : m.divisors.card = 2 := by
      have : 1 ≤ m.divisors.card := by
        have := (single_prime_contrib_eq_nat hp ha hm_dvd hm2).2.1
        omega
      omega
    have hm_prime : m.Prime := (card_divisors_eq_two_iff (by omega)).mp hcard2
    have hpa_eq_m : p ^ a - 1 = m := by rw [← hmul, hq1, mul_one]
    have hp_gt2 : 2 < p := by
      have hle := Nat.le_of_dvd (by have := hp.two_le; omega) hm_dvd
      omega
    have hpa_le : p ^ a ≤ p := by
      have hle := Nat.le_of_dvd (by omega : 0 < p - 1) hm_dvd
      omega
    have ha1 : a = 1 := by
      by_contra hne
      have ha2 : 2 ≤ a := by omega
      have hpow : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha2
      nlinarith [hp.two_le]
    have hm_eq : m = p - 1 := by rw [← hpa_eq_m, ha1, pow_one]
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have h2m : 2 ∣ m := by
      rw [hm_eq]
      obtain ⟨k, hk⟩ := hp_odd
      exact ⟨k, by omega⟩
    have hm2_eq : m = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hm_prime).mp h2m).symm
    exact ⟨by omega, ha1, hm2_eq⟩
  · rintro ⟨rfl, rfl, rfl⟩
    decide

private theorem single_prime_contrib_eq_two_iff {p a m : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (hm_dvd : m ∣ p - 1) (hm2 : 2 ≤ m) :
    (m.divisors.card - 1) * ((p ^ a - 1) / m) = 2 ↔
      (a = 1 ∧ m.Prime ∧ p = 2 * m + 1) ∨ (p = 5 ∧ a = 1 ∧ m = 4) := by
  have hdvd : m ∣ p ^ a - 1 := hm_dvd.trans (prime_sub_one_dvd_pow_sub_one p a)
  have hmul : m * ((p ^ a - 1) / m) = p ^ a - 1 := Nat.mul_div_cancel' hdvd
  have hle_pm : m ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hm_dvd
  have hp_gt2 : 2 < p := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  constructor
  · intro h2
    have hpos := single_prime_contrib_eq_nat hp ha hm_dvd hm2
    have ht_le : m.divisors.card - 1 ≤ 2 := by nlinarith [hpos.2.1, hpos.2.2]
    have hq_le : (p ^ a - 1) / m ≤ 2 := by nlinarith [hpos.2.1, hpos.2.2]
    have hcases : (m.divisors.card - 1 = 1 ∧ (p ^ a - 1) / m = 2) ∨
        (m.divisors.card - 1 = 2 ∧ (p ^ a - 1) / m = 1) := by
      have ht := hpos.2.1
      have hq := hpos.2.2
      interval_cases (m.divisors.card - 1) <;> interval_cases ((p ^ a - 1) / m) <;> omega
    rcases hcases with ⟨ht1, hq2⟩ | ⟨ht2, hq1⟩
    · left
      have hcard2 : m.divisors.card = 2 := by omega
      have hm_prime : m.Prime := (card_divisors_eq_two_iff (by omega)).mp hcard2
      have hpa : p ^ a - 1 = 2 * m := by rw [← hmul, hq2]; ring
      have hpa_eq : p ^ a = 2 * m + 1 := by
        have h1 : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
        omega
      have hmp : m + 1 ≤ p := by omega
      have ha1 : a = 1 := by
        by_contra hne
        have ha2 : 2 ≤ a := by omega
        have hpow : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha2
        nlinarith [hp_gt2]
      rw [ha1, pow_one] at hpa
      exact ⟨ha1, hm_prime, by omega⟩
    · right
      have hcard3 : m.divisors.card = 3 := by omega
      obtain ⟨l, hl_prime, rfl⟩ := exists_prime_sq_of_card_divisors_eq_three (by omega) hcard3
      have hpa : p ^ a - 1 = l ^ 2 := by rw [← hmul, hq1, mul_one]
      have hpa_eq : p ^ a = l ^ 2 + 1 := by
        have h1 : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
        omega
      have hlp : l ^ 2 + 1 ≤ p := by omega
      have ha1 : a = 1 := by
        by_contra hne
        have ha2 : 2 ≤ a := by omega
        have hpow : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha2
        nlinarith [hp_gt2]
      rw [ha1, pow_one] at hpa
      have h2l2 : 2 ∣ l ^ 2 := by
        rw [← hpa]
        obtain ⟨k, hk⟩ := hp_odd
        exact ⟨k, by omega⟩
      have h2l : 2 ∣ l := Nat.prime_two.dvd_of_dvd_pow h2l2
      have hl2 : l = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl_prime).mp h2l).symm
      subst hl2
      exact ⟨by omega, ha1, by norm_num⟩
  · rintro (⟨rfl, hm_prime, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · have hcard2 : m.divisors.card = 2 := (card_divisors_eq_two_iff (by omega)).mpr hm_prime
      have hdiv2 : (2 * m + 1 - 1) / m = 2 := by
        have : 2 * m + 1 - 1 = m * 2 := by omega
        rw [this, Nat.mul_div_cancel_left 2 (by omega)]
      rw [pow_one, hcard2, hdiv2]
    · decide

/-- **No-Gap Theorem Below `4` on Z-Groups:** no finite group all of whose Sylow
subgroups are cyclic has `gaussFun G ∈ (2, 3) ∪ (3, 4)`. -/
theorem allSylowCyclic_gaussFun_no_gap_below_four {G : Type*} [Group G] [Fintype G]
    (hG : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) :
    gaussFun G = 1 ∨ gaussFun G = 2 ∨ gaussFun G = 3 ∨ (4 : ℚ) ≤ gaussFun G := by
  obtain ⟨u, v, _, _, r, hcop, hodd, hrv, hact, ⟨e⟩⟩ := allSylowCyclic_equiv_coprimeMetacyclic hG
  rw [gaussFun_congr e]
  have hu : 0 < u := Nat.pos_of_ne_zero (NeZero.ne u)
  have hv : 0 < v := Nat.pos_of_ne_zero (NeZero.ne v)
  by_cases hu1 : u = 1
  · left
    subst hu1
    rw [gaussFun_eq_one_iff_isCyclic]
    exact (isCyclic_iff_of_mulEquiv (coprimeMetacyclicOneLeftMulEquiv v r)).mpr inferInstance
  · have hpf_ne : u.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [Nat.primeFactors_eq_empty] at h
      omega
    by_cases hpf1 : u.primeFactors.card = 1
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hpf1
      have hp_mem : p ∈ u.primeFactors := hp_eq ▸ Finset.mem_singleton_self p
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpu : p ∣ u := Nat.dvd_of_mem_primeFactors hp_mem
      set a := u.factorization p
      have ha : 1 ≤ a := (hp.dvd_iff_one_le_factorization hu.ne').mp hpu
      have hu_eq : u = p ^ a := by
        have h := Nat.prod_primeFactors_pow_factorization hu.ne'
        rw [hp_eq, Finset.prod_singleton] at h
        exact h
      have hval_eq : gaussFun (CoprimeMetacyclic u v r) =
          1 + (((primeActionOrder u r p).divisors.card - 1 : ℕ) : ℚ) *
            ((p ^ a - 1 : ℕ) : ℚ) / (primeActionOrder u r p : ℚ) := by
        have haux : ∀ {m : ℕ} [NeZero m] (hm : m = p ^ a) (r' : (ZMod m)ˣ),
            Nat.Coprime m v → r' ^ v = 1 →
            gaussFun (CoprimeMetacyclic m v r') =
              1 + (((primeActionOrder m r' p).divisors.card - 1 : ℕ) : ℚ) *
                ((p ^ a - 1 : ℕ) : ℚ) / (primeActionOrder m r' p : ℚ) := by
          rintro _ _ rfl r' hcop' hrv'
          exact gaussFun_coprimeMetacyclic_prime_pow_eq hp ha hcop' hrv'
        exact haux hu_eq r hcop hrv
      have hm_dvd : primeActionOrder u r p ∣ p - 1 := primeActionOrder_dvd_sub_one hp hpu
      have hm2 : 2 ≤ primeActionOrder u r p := two_le_primeActionOrder hu hp hpu (hact p hp hpu)
      obtain ⟨hnat, ht_pos, hq_pos⟩ := single_prime_contrib_eq_nat hp ha hm_dvd hm2
      rw [hval_eq, hnat]
      set c := ((primeActionOrder u r p).divisors.card - 1) * ((p ^ a - 1) / primeActionOrder u r p)
      have hc1 : 1 ≤ c := Nat.mul_pos ht_pos hq_pos
      rcases (by omega : c = 1 ∨ c = 2 ∨ 3 ≤ c) with hc | hc | hc
      · right; left; rw [hc]; norm_num
      · right; right; left; rw [hc]; norm_num
      · right; right; right
        have h3 : (3 : ℚ) ≤ (c : ℚ) := Nat.ofNat_le_cast.mpr hc
        linarith
    · -- `u` has at least two distinct prime factors: `gaussFun > 4`
      right; right; right
      have hcard2 : 2 ≤ u.primeFactors.card := by
        have h1 : 1 ≤ u.primeFactors.card := Finset.one_le_card.mpr hpf_ne
        omega
      have hgt := gaussFun_coprimeMetacyclic_gt_singleton_of_two_le_primeFactors hcop hrv hact hcard2
      obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp (by omega : 1 < u.primeFactors.card)
      have hterm_ge : ∀ p ∈ u.primeFactors,
          (if p = 3 then (1 : ℚ) else 2) ≤
            (((primeActionOrder u r p).divisors.card - 1 : ℕ) : ℚ) *
              ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (primeActionOrder u r p : ℚ) := by
        intro p hp_mem
        have hp := Nat.prime_of_mem_primeFactors hp_mem
        have hpu := Nat.dvd_of_mem_primeFactors hp_mem
        have ha : 1 ≤ u.factorization p := (hp.dvd_iff_one_le_factorization hu.ne').mp hpu
        have hm_dvd := primeActionOrder_dvd_sub_one (r := r) hp hpu
        have hm2 := two_le_primeActionOrder hu hp hpu (hact p hp hpu)
        obtain ⟨hnat, ht_pos, hq_pos⟩ := single_prime_contrib_eq_nat hp ha hm_dvd hm2
        rw [hnat]
        set c := ((primeActionOrder u r p).divisors.card - 1) *
          ((p ^ u.factorization p - 1) / primeActionOrder u r p)
        have hc1 : 1 ≤ c := Nat.mul_pos ht_pos hq_pos
        split_ifs with hp3
        · exact Nat.one_le_cast.mpr hc1
        · have hc_ne1 : c ≠ 1 := fun h1 =>
            hp3 ((single_prime_contrib_eq_one_iff hp ha hm_dvd hm2).mp h1).1
          exact Nat.ofNat_le_cast.mpr (by omega)
      have hsub_pair : ({p₁, p₂} : Finset ℕ) ⊆ u.primeFactors := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact hp₁
        · rw [Finset.mem_singleton.mp hx2]; exact hp₂
      have hsum_ge_pair :
          (∑ p ∈ ({p₁, p₂} : Finset ℕ),
            (((primeActionOrder u r p).divisors.card - 1 : ℕ) : ℚ) *
              ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (primeActionOrder u r p : ℚ)) ≤
          ∑ p ∈ u.primeFactors,
            (((primeActionOrder u r p).divisors.card - 1 : ℕ) : ℚ) *
              ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (primeActionOrder u r p : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_pair (fun _ _ _ => by positivity)
      rw [Finset.sum_pair hpne] at hsum_ge_pair
      have h1 := hterm_ge p₁ hp₁
      have h2 := hterm_ge p₂ hp₂
      have h3 : (3 : ℚ) ≤ (if p₁ = 3 then (1 : ℚ) else 2) + (if p₂ = 3 then (1 : ℚ) else 2) := by
        by_cases h13 : p₁ = 3 <;> by_cases h23 : p₂ = 3
        · exact absurd (h13.trans h23.symm) hpne
        · simp [h13, h23]; norm_num
        · simp [h13, h23]; norm_num
        · simp [h13, h23]; norm_num
      linarith

/-- Helper splitting `CoprimeMetacyclic p v r` at a prime divisor `q ∣ v` when `orderOf r ∣ q ^ k`. -/
private theorem split_coprimeMetacyclic_at_prime {p v q : ℕ} (hq : q.Prime)
    (hv : 0 < v) {r : (ZMod p)ˣ} (hcop : Nat.Coprime p v)
    (hq_dvd : q ∣ v) (hord_dvd : orderOf r ∣ q ^ v.factorization q) :
    let k := v.factorization q
    let m := v / q ^ k
    1 ≤ k ∧ 1 ≤ m ∧ Nat.Coprime m (p * q) ∧
      Nonempty (CoprimeMetacyclic p v r ≃*
        CoprimeMetacyclic p (q ^ k) r × Multiplicative (ZMod m)) := by
  set k := v.factorization q
  set m := v / q ^ k
  have hk : 1 ≤ k := (hq.dvd_iff_one_le_factorization hv.ne').mp hq_dvd
  have hqk_dvd : q ^ k ∣ v := Nat.ordProj_dvd v q
  have hqk_pos : 0 < q ^ k := pow_pos hq.pos k
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hv hqk_dvd) hqk_pos
  have hmul : q ^ k * m = v := Nat.mul_div_cancel' hqk_dvd
  have hcop_qkm : Nat.Coprime (q ^ k) m := by
    have hndvd : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hv.ne'
    exact ((hq.coprime_iff_not_dvd).mpr hndvd).pow_left k
  have hcop_mp : Nat.Coprime m p :=
    (hcop.symm.coprime_dvd_left (Nat.div_dvd_of_dvd hqk_dvd))
  have hcop_mq : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq hv.ne')).symm
  have hcop_mpq : Nat.Coprime m (p * q) := hcop_mp.mul_right hcop_mq
  have hrqk : r ^ (q ^ k) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd
  have heqv_base : CoprimeMetacyclic p v r ≃* CoprimeMetacyclic p (q ^ k * m) r := by
    have : ∀ {w : ℕ} (hw : w = v), CoprimeMetacyclic p v r ≃* CoprimeMetacyclic p w r := by
      rintro _ rfl; exact MulEquiv.refl _
    exact this hmul
  exact ⟨hk, hm_pos, hcop_mpq,
    ⟨heqv_base.trans (coprimeMetacyclicSplitMulEquiv hqk_pos hm_pos hcop_qkm hrqk)⟩⟩

/-- **Exact characterization of `gaussFun G = 2` on Z-groups.** -/
theorem allSylowCyclic_gaussFun_eq_two_iff {G : Type*} [Group G] [Fintype G]
    (hG : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) :
    gaussFun G = 2 ↔
      ∃ k ≥ 1, ∃ m ≥ 1, Nat.Coprime m 6 ∧
        Nonempty (G ≃* CoprimeMetacyclic 3 (2 ^ k) (-1) × Multiplicative (ZMod m)) := by
  constructor
  · intro h2
    obtain ⟨u, v, _, _, r, hcop, _, hrv, hact, ⟨e⟩⟩ := allSylowCyclic_equiv_coprimeMetacyclic hG
    rw [gaussFun_congr e] at h2
    have hu : 0 < u := Nat.pos_of_ne_zero (NeZero.ne u)
    have hv : 0 < v := Nat.pos_of_ne_zero (NeZero.ne v)
    have hu1 : u ≠ 1 := by
      rintro rfl
      have hcyc : IsCyclic (CoprimeMetacyclic 1 v r) :=
        (isCyclic_iff_of_mulEquiv (coprimeMetacyclicOneLeftMulEquiv v r)).mpr inferInstance
      have h1 := (gaussFun_eq_one_iff_isCyclic _).mpr hcyc
      linarith
    have hpf_ne : u.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [Nat.primeFactors_eq_empty] at h
      omega
    have hpf1 : u.primeFactors.card = 1 := by
      by_contra hne
      have hcard2 : 2 ≤ u.primeFactors.card := by
        have := Finset.one_le_card.mpr hpf_ne; omega
      have hgt := gaussFun_coprimeMetacyclic_gt_singleton_of_two_le_primeFactors hcop hrv hact hcard2
      obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp (by omega : 1 < u.primeFactors.card)
      have hge1 : ∀ p ∈ u.primeFactors,
          (1 : ℚ) ≤ (((primeActionOrder u r p).divisors.card - 1 : ℕ) : ℚ) *
            ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (primeActionOrder u r p : ℚ) := by
        intro p hp_mem
        have hp := Nat.prime_of_mem_primeFactors hp_mem
        have hpu := Nat.dvd_of_mem_primeFactors hp_mem
        have ha := (hp.dvd_iff_one_le_factorization hu.ne').mp hpu
        obtain ⟨hnat, ht, hq⟩ := single_prime_contrib_eq_nat hp ha
          (primeActionOrder_dvd_sub_one hp hpu) (two_le_primeActionOrder hu hp hpu (hact p hp hpu))
        rw [hnat]
        exact Nat.one_le_cast.mpr (Nat.mul_pos ht hq)
      have hsum : (2 : ℚ) ≤ ∑ p ∈ u.primeFactors,
          (((primeActionOrder u r p).divisors.card - 1 : ℕ) : ℚ) *
            ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (primeActionOrder u r p : ℚ) := by
        have hsub : ({p₁, p₂} : Finset ℕ) ⊆ u.primeFactors := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hp₁
          · rw [Finset.mem_singleton.mp hx2]; exact hp₂
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (f := fun p => (((primeActionOrder u r p).divisors.card - 1 : ℕ) : ℚ) *
            ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (primeActionOrder u r p : ℚ))
          (fun _ _ _ => by positivity)
        rw [Finset.sum_pair hpne] at hle
        linarith [hge1 p₁ hp₁, hge1 p₂ hp₂]
      linarith
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hpf1
    have hp_mem : p ∈ u.primeFactors := hp_eq ▸ Finset.mem_singleton_self p
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpu : p ∣ u := Nat.dvd_of_mem_primeFactors hp_mem
    set a := u.factorization p
    have ha : 1 ≤ a := (hp.dvd_iff_one_le_factorization hu.ne').mp hpu
    have hu_eq : u = p ^ a := by
      have h := Nat.prod_primeFactors_pow_factorization hu.ne'
      rw [hp_eq, Finset.prod_singleton] at h
      exact h
    have hval_eq : gaussFun (CoprimeMetacyclic u v r) =
        1 + (((primeActionOrder u r p).divisors.card - 1 : ℕ) : ℚ) *
          ((p ^ a - 1 : ℕ) : ℚ) / (primeActionOrder u r p : ℚ) := by
      have haux : ∀ {m : ℕ} [NeZero m] (hm : m = p ^ a) (r' : (ZMod m)ˣ),
          Nat.Coprime m v → r' ^ v = 1 →
          gaussFun (CoprimeMetacyclic m v r') =
            1 + (((primeActionOrder m r' p).divisors.card - 1 : ℕ) : ℚ) *
              ((p ^ a - 1 : ℕ) : ℚ) / (primeActionOrder m r' p : ℚ) := by
        rintro _ _ rfl r' hcop' hrv'
        exact gaussFun_coprimeMetacyclic_prime_pow_eq hp ha hcop' hrv'
      exact haux hu_eq r hcop hrv
    have hm_dvd := primeActionOrder_dvd_sub_one (r := r) hp hpu
    have hm2 := two_le_primeActionOrder hu hp hpu (hact p hp hpu)
    obtain ⟨hnat, _, _⟩ := single_prime_contrib_eq_nat hp ha hm_dvd hm2
    rw [hval_eq, hnat] at h2
    have hc1 : ((primeActionOrder u r p).divisors.card - 1) *
        ((p ^ a - 1) / primeActionOrder u r p) = 1 := by
      have hq : (((((primeActionOrder u r p).divisors.card - 1) *
          ((p ^ a - 1) / primeActionOrder u r p) : ℕ) : ℚ)) = 1 := by linarith
      exact_mod_cast hq
    obtain ⟨hp3, ha1, hm_eq2⟩ := (single_prime_contrib_eq_one_iff hp ha hm_dvd hm2).mp hc1
    have hu3 : u = 3 := by rw [hu_eq, hp3, ha1, pow_one]
    subst hu3
    have hord_r : orderOf r = 2 := by
      have h := primeActionOrder_of_dvd (u := 3) (p := 3) (r := r) dvd_rfl
      rw [ZMod.unitsMap_self, MonoidHom.id_apply] at h
      rw [hp3] at hm_eq2
      rw [← h, hm_eq2]
    have hr_neg1 : r = -1 := by
      have hne1 : r ≠ 1 := fun h => by rw [h, orderOf_one] at hord_r; omega
      have hcases : ∀ x : (ZMod 3)ˣ, x = 1 ∨ x = -1 := by decide
      exact (hcases r).resolve_left hne1
    subst hr_neg1
    have h2v : 2 ∣ v := hord_r ▸ orderOf_dvd_of_pow_eq_one hrv
    have hord_dvd : orderOf (-1 : (ZMod 3)ˣ) ∣ 2 ^ v.factorization 2 := by
      rw [hord_r]
      exact dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp ((Nat.prime_two.dvd_iff_one_le_factorization hv.ne').mp h2v))
    obtain ⟨hk, hm, hcop_m6, ⟨esplit⟩⟩ :=
      split_coprimeMetacyclic_at_prime Nat.prime_two hv hcop h2v hord_dvd
    exact ⟨v.factorization 2, hk, v / 2 ^ v.factorization 2, hm, hcop_m6, ⟨e.trans esplit⟩⟩
  · rintro ⟨k, hk, m, hm, hcop_m6, ⟨e⟩⟩
    have : NeZero m := ⟨by omega⟩
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    have hcop_card : Nat.Coprime (Fintype.card (CoprimeMetacyclic 3 (2 ^ k) (-1)))
        (Fintype.card (Multiplicative (ZMod m))) := by
      rw [card_coprimeMetacyclic, Fintype.card_multiplicative, ZMod.card]
      have h3 : Nat.Coprime 3 m := (hcop_m6.coprime_dvd_right (by decide : 3 ∣ 6)).symm
      have h2 : Nat.Coprime 2 m := (hcop_m6.coprime_dvd_right (by decide : 2 ∣ 6)).symm
      exact h3.mul_left (h2.pow_left k)
    rw [gaussFun_congr e, gaussFun_prod_of_coprime hcop_card,
      gaussFun_three_semidirect_two_pow hk,
      (gaussFun_eq_one_iff_isCyclic (Multiplicative (ZMod m))).mpr inferInstance, mul_one]

/-- **Complete Classification of Z-Groups Below `3`:** a finite all-Sylow-cyclic
group `G` satisfies `gaussFun G < 3` if and only if `G` is cyclic (`gaussFun G = 1`) or
`G ≃* CoprimeMetacyclic 3 (2 ^ k) (-1) × Multiplicative (ZMod m)` (`k ≥ 1`, `m ≥ 1`,
`Nat.Coprime m 6`, `gaussFun G = 2`). -/
theorem allSylowCyclic_gaussFun_lt_three_iff {G : Type*} [Group G] [Fintype G]
    (hG : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) :
    gaussFun G < 3 ↔
      IsCyclic G ∨
        ∃ k ≥ 1, ∃ m ≥ 1, Nat.Coprime m 6 ∧
          Nonempty (G ≃* CoprimeMetacyclic 3 (2 ^ k) (-1) × Multiplicative (ZMod m)) := by
  constructor
  · intro hlt
    rcases allSylowCyclic_gaussFun_no_gap_below_four hG with h1 | h2 | h3 | h4
    · exact Or.inl ((gaussFun_eq_one_iff_isCyclic G).mp h1)
    · exact Or.inr ((allSylowCyclic_gaussFun_eq_two_iff hG).mp h2)
    · linarith
    · linarith
  · rintro (hcyc | h2)
    · rw [(gaussFun_eq_one_iff_isCyclic G).mpr hcyc]; norm_num
    · rw [(allSylowCyclic_gaussFun_eq_two_iff hG).mpr h2]; norm_num

/-- **Exact Characterization of `gaussFun G = 3` on Z-Groups:** a finite
all-Sylow-cyclic group `G` satisfies `gaussFun G = 3` iff either
`G ≃* CoprimeMetacyclic p (q ^ k) r × Multiplicative (ZMod m)` with `p, q` primes,
`p = 2 * q + 1`, `orderOf r = q`, `k ≥ 1`, `Nat.Coprime m (p * q)`, or
`G ≃* CoprimeMetacyclic 5 (2 ^ k) zmodFiveUnitTwo × Multiplicative (ZMod m)` with `k ≥ 2`,
`Nat.Coprime m 10`. -/
theorem allSylowCyclic_gaussFun_eq_three_iff {G : Type*} [Group G] [Fintype G]
    (hG : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) :
    gaussFun G = 3 ↔
      (∃ p q k m : ℕ, p.Prime ∧ q.Prime ∧ p = 2 * q + 1 ∧ 1 ≤ k ∧ 1 ≤ m ∧
        Nat.Coprime m (p * q) ∧
        ∃ r : (ZMod p)ˣ, orderOf r = q ∧
          Nonempty (G ≃* CoprimeMetacyclic p (q ^ k) r × Multiplicative (ZMod m))) ∨
      (∃ k m : ℕ, 2 ≤ k ∧ 1 ≤ m ∧ Nat.Coprime m 10 ∧
        Nonempty (G ≃* CoprimeMetacyclic 5 (2 ^ k) zmodFiveUnitTwo × Multiplicative (ZMod m))) := by
  constructor
  · intro h3
    obtain ⟨u, v, _, _, r, hcop, _, hrv, hact, ⟨e⟩⟩ := allSylowCyclic_equiv_coprimeMetacyclic hG
    rw [gaussFun_congr e] at h3
    have hu : 0 < u := Nat.pos_of_ne_zero (NeZero.ne u)
    have hv : 0 < v := Nat.pos_of_ne_zero (NeZero.ne v)
    have hu1 : u ≠ 1 := by
      rintro rfl
      have hcyc : IsCyclic (CoprimeMetacyclic 1 v r) :=
        (isCyclic_iff_of_mulEquiv (coprimeMetacyclicOneLeftMulEquiv v r)).mpr inferInstance
      have h1 := (gaussFun_eq_one_iff_isCyclic _).mpr hcyc
      linarith
    have hpf_ne : u.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [Nat.primeFactors_eq_empty] at h
      omega
    have hpf1 : u.primeFactors.card = 1 := by
      by_contra hne
      have hcard2 : 2 ≤ u.primeFactors.card := by
        have := Finset.one_le_card.mpr hpf_ne; omega
      have hgt := gaussFun_coprimeMetacyclic_gt_singleton_of_two_le_primeFactors hcop hrv hact hcard2
      obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp (by omega : 1 < u.primeFactors.card)
      have hge1 : ∀ p ∈ u.primeFactors,
          (1 : ℚ) ≤ (((primeActionOrder u r p).divisors.card - 1 : ℕ) : ℚ) *
            ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (primeActionOrder u r p : ℚ) := by
        intro p hp_mem
        have hp := Nat.prime_of_mem_primeFactors hp_mem
        have hpu := Nat.dvd_of_mem_primeFactors hp_mem
        have ha := (hp.dvd_iff_one_le_factorization hu.ne').mp hpu
        obtain ⟨hnat, ht, hq⟩ := single_prime_contrib_eq_nat hp ha
          (primeActionOrder_dvd_sub_one hp hpu) (two_le_primeActionOrder hu hp hpu (hact p hp hpu))
        rw [hnat]
        exact Nat.one_le_cast.mpr (Nat.mul_pos ht hq)
      have hsum : (2 : ℚ) ≤ ∑ p ∈ u.primeFactors,
          (((primeActionOrder u r p).divisors.card - 1 : ℕ) : ℚ) *
            ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (primeActionOrder u r p : ℚ) := by
        have hsub : ({p₁, p₂} : Finset ℕ) ⊆ u.primeFactors := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact hp₁
          · rw [Finset.mem_singleton.mp hx2]; exact hp₂
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (f := fun p => (((primeActionOrder u r p).divisors.card - 1 : ℕ) : ℚ) *
            ((p ^ u.factorization p - 1 : ℕ) : ℚ) / (primeActionOrder u r p : ℚ))
          (fun _ _ _ => by positivity)
        rw [Finset.sum_pair hpne] at hle
        linarith [hge1 p₁ hp₁, hge1 p₂ hp₂]
      linarith
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hpf1
    have hp_mem : p ∈ u.primeFactors := hp_eq ▸ Finset.mem_singleton_self p
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpu : p ∣ u := Nat.dvd_of_mem_primeFactors hp_mem
    set a := u.factorization p
    have ha : 1 ≤ a := (hp.dvd_iff_one_le_factorization hu.ne').mp hpu
    have hu_eq : u = p ^ a := by
      have h := Nat.prod_primeFactors_pow_factorization hu.ne'
      rw [hp_eq, Finset.prod_singleton] at h
      exact h
    have hval_eq : gaussFun (CoprimeMetacyclic u v r) =
        1 + (((primeActionOrder u r p).divisors.card - 1 : ℕ) : ℚ) *
          ((p ^ a - 1 : ℕ) : ℚ) / (primeActionOrder u r p : ℚ) := by
      have haux : ∀ {m : ℕ} [NeZero m] (hm : m = p ^ a) (r' : (ZMod m)ˣ),
          Nat.Coprime m v → r' ^ v = 1 →
          gaussFun (CoprimeMetacyclic m v r') =
            1 + (((primeActionOrder m r' p).divisors.card - 1 : ℕ) : ℚ) *
              ((p ^ a - 1 : ℕ) : ℚ) / (primeActionOrder m r' p : ℚ) := by
        rintro _ _ rfl r' hcop' hrv'
        exact gaussFun_coprimeMetacyclic_prime_pow_eq hp ha hcop' hrv'
      exact haux hu_eq r hcop hrv
    have hm_dvd := primeActionOrder_dvd_sub_one (r := r) hp hpu
    have hm2 := two_le_primeActionOrder hu hp hpu (hact p hp hpu)
    obtain ⟨hnat, _, _⟩ := single_prime_contrib_eq_nat hp ha hm_dvd hm2
    rw [hval_eq, hnat] at h3
    have hc2 : ((primeActionOrder u r p).divisors.card - 1) *
        ((p ^ a - 1) / primeActionOrder u r p) = 2 := by
      have hq : (((((primeActionOrder u r p).divisors.card - 1) *
          ((p ^ a - 1) / primeActionOrder u r p) : ℕ) : ℚ)) = 2 := by linarith
      exact_mod_cast hq
    rcases (single_prime_contrib_eq_two_iff hp ha hm_dvd hm2).mp hc2 with
      ⟨ha1, hq_prime, hp_eq_2q1⟩ | ⟨hp5, ha1, hm4⟩
    · left
      have hu_p : u = p := by rw [hu_eq, ha1, pow_one]
      subst hu_p
      set q := primeActionOrder u r u
      have hord_r : orderOf r = q := by
        rw [show q = primeActionOrder u r u from rfl, primeActionOrder_of_dvd dvd_rfl,
          ZMod.unitsMap_self, MonoidHom.id_apply]
      have hqv : q ∣ v := hord_r ▸ orderOf_dvd_of_pow_eq_one hrv
      have hord_dvd : orderOf r ∣ q ^ v.factorization q := by
        rw [hord_r]
        exact dvd_pow_self q (Nat.pos_iff_ne_zero.mp ((hq_prime.dvd_iff_one_le_factorization hv.ne').mp hqv))
      obtain ⟨hk, hm, hcop_mpq, ⟨esplit⟩⟩ :=
        split_coprimeMetacyclic_at_prime hq_prime hv hcop hqv hord_dvd
      exact ⟨u, q, v.factorization q, v / q ^ v.factorization q, hp, hq_prime, hp_eq_2q1,
        hk, hm, hcop_mpq, r, hord_r, ⟨e.trans esplit⟩⟩
    · right
      have hu5 : u = 5 := by rw [hu_eq, hp5, ha1, pow_one]
      subst hu5
      have hord_r : orderOf r = 4 := by
        have h := primeActionOrder_of_dvd (u := 5) (p := 5) (r := r) dvd_rfl
        rw [ZMod.unitsMap_self, MonoidHom.id_apply] at h
        rw [hp5] at hm4
        rw [← h, hm4]
      have h4v : 4 ∣ v := hord_r ▸ orderOf_dvd_of_pow_eq_one hrv
      have h2v : 2 ∣ v := (by decide : 2 ∣ 4).trans h4v
      have hk2 : 2 ≤ v.factorization 2 := by
        have h22 : 2 ^ 2 ∣ v := by simpa using h4v
        exact (Nat.prime_two.pow_dvd_iff_le_factorization hv.ne').mp h22
      have hord_dvd : orderOf r ∣ 2 ^ v.factorization 2 := by
        rw [hord_r]
        simpa using Nat.pow_dvd_pow 2 hk2
      obtain ⟨_, hm, hcop_m10, ⟨esplit⟩⟩ :=
        split_coprimeMetacyclic_at_prime Nat.prime_two hv hcop h2v hord_dvd
      have hr_cases : r = zmodFiveUnitTwo ∨ r = zmodFiveUnitTwo⁻¹ := by
        have hr_ne2 : r ^ 2 ≠ 1 := fun h2 => by
          have hdvd := orderOf_dvd_of_pow_eq_one h2
          rw [hord_r] at hdvd
          omega
        have hv_ne : ((r : ZMod 5)) ^ 2 ≠ 1 := fun h => hr_ne2 (Units.ext (by simpa using h))
        have hv_ne0 : (r : ZMod 5) ≠ 0 := by
          intro h0
          have h1 := r.mul_inv
          rw [h0, zero_mul] at h1
          exact absurd h1 (by decide)
        have hlt : (r : ZMod 5).val < 5 := (r : ZMod 5).val_lt
        have hval_cases : (r : ZMod 5) = 2 ∨ (r : ZMod 5) = 3 := by
          have hcast : ((r : ZMod 5).val : ZMod 5) = (r : ZMod 5) := ZMod.natCast_zmod_val _
          interval_cases h : (r : ZMod 5).val
          · rw [Nat.cast_zero] at hcast; exact absurd hcast.symm hv_ne0
          · rw [Nat.cast_one] at hcast; exfalso; apply hv_ne; rw [← hcast]; decide
          · exact Or.inl hcast.symm
          · exact Or.inr hcast.symm
          · exfalso; apply hv_ne; rw [← hcast]; decide
        rcases hval_cases with hv2 | hv3
        · exact Or.inl (Units.ext hv2)
        · exact Or.inr (Units.ext hv3)
      rcases hr_cases with rfl | rfl
      · exact ⟨v.factorization 2, v / 2 ^ v.factorization 2, hk2, hm, hcop_m10, ⟨e.trans esplit⟩⟩
      · have hpow_2k : zmodFiveUnitTwo ^ (2 ^ v.factorization 2) = 1 := by
          have h4 : 4 ∣ 2 ^ v.factorization 2 := by simpa using Nat.pow_dvd_pow 2 hk2
          obtain ⟨t, ht⟩ := h4
          rw [ht, pow_mul, ← orderOf_zmodFiveUnitTwo, pow_orderOf_eq_one, one_pow]
        have hinv_eqv := coprimeMetacyclicInvActionMulEquiv (u := 5) (v := 2 ^ v.factorization 2)
          (r := zmodFiveUnitTwo) (pow_pos (by decide) _) hpow_2k
        exact ⟨v.factorization 2, v / 2 ^ v.factorization 2, hk2, hm, hcop_m10,
          ⟨(e.trans esplit).trans (MulEquiv.prodCongr hinv_eqv (MulEquiv.refl _))⟩⟩
  · rintro (⟨p, q, k, m, hp, hq, hp_eq, hk, hm, hcop_mpq, r, hr, ⟨e⟩⟩ |
      ⟨k, m, hk, hm, hcop_m10, ⟨e⟩⟩)
    · have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero (q ^ k) := ⟨pow_ne_zero k hq.ne_zero⟩
      have : NeZero m := ⟨by omega⟩
      have hcop_card : Nat.Coprime (Fintype.card (CoprimeMetacyclic p (q ^ k) r))
          (Fintype.card (Multiplicative (ZMod m))) := by
        rw [card_coprimeMetacyclic, Fintype.card_multiplicative, ZMod.card]
        have hp_m : Nat.Coprime p m := (hcop_mpq.coprime_dvd_right (dvd_mul_right p q)).symm
        have hq_m : Nat.Coprime q m := (hcop_mpq.coprime_dvd_right (dvd_mul_left q p)).symm
        exact hp_m.mul_left (hq_m.pow_left k)
      have hqp : q ∣ p - 1 := ⟨2, by omega⟩
      rw [gaussFun_congr e, gaussFun_prod_of_coprime hcop_card,
        gaussFun_prime_semidirect_prime_pow hp hq hqp hk hr,
        (gaussFun_eq_one_iff_isCyclic (Multiplicative (ZMod m))).mpr inferInstance, mul_one, hp_eq]
      have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
      push_cast
      field_simp [hq0]
      ring
    · have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
      have : NeZero m := ⟨by omega⟩
      have hcop_card : Nat.Coprime (Fintype.card (CoprimeMetacyclic 5 (2 ^ k) zmodFiveUnitTwo))
          (Fintype.card (Multiplicative (ZMod m))) := by
        rw [card_coprimeMetacyclic, Fintype.card_multiplicative, ZMod.card]
        have h5 : Nat.Coprime 5 m := (hcop_m10.coprime_dvd_right (by decide : 5 ∣ 10)).symm
        have h2 : Nat.Coprime 2 m := (hcop_m10.coprime_dvd_right (by decide : 2 ∣ 10)).symm
        exact h5.mul_left (h2.pow_left k)
      rw [gaussFun_congr e, gaussFun_prod_of_coprime hcop_card,
        gaussFun_five_semidirect_order_four hk rfl,
        (gaussFun_eq_one_iff_isCyclic (Multiplicative (ZMod m))).mpr inferInstance, mul_one]

end GaussGroupFunction
