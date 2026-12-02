module

public import GaussGroupFunction.ChallengeDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Group-Theoretical Gauss Function: Core Definitions and Elementary Properties

Defines the subgroup-automorphism sum `S(G) = ∑ H ≤ G, |Aut(H)|`, the noncyclic part
`S_nc(G) = ∑ H ≤ G (noncyclic), |Aut(H)|`, and the group-theoretical Gauss function
`f(G) = S(G) / |G|`, together with isomorphism invariance, the generalized Gauss identity
for cyclic subgroups, coprime multiplicativity, and elementary lower bounds on `|Aut(G)|`.
-/

set_option autoImplicit false

@[expose] public section

namespace GaussGroupFunction

open scoped BigOperators

/-- Noncyclic subgroup-automorphism sum `S_nc(G) = ∑_{H ≤ G, ¬ IsCyclic H} |Aut(H)|`. -/
noncomputable def noncyclicGaussSum (G : Type*) [Group G] [Fintype G] : ℕ :=
  open Classical in
  ∑ H ∈ Finset.univ.filter (fun H : Subgroup G => ¬ IsCyclic H), Nat.card (MulAut H)

/-! ### Basic congruence and invariance lemmas -/

theorem card_mulAut_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (MulAut G) = Nat.card (MulAut H) :=
  Nat.card_congr (MulAut.congr e).toEquiv

theorem isCyclic_iff_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsCyclic G ↔ IsCyclic H :=
  ⟨fun _ => isCyclic_of_surjective e e.surjective,
   fun _ => isCyclic_of_surjective e.symm e.symm.surjective⟩

/-- Isomorphism `Subgroup G ≃ Subgroup H` induced by a group isomorphism `G ≃* H`. -/
def subgroupEquivOfMulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Subgroup G ≃ Subgroup H where
  toFun K := K.map e.toMonoidHom
  invFun L := L.map e.symm.toMonoidHom
  left_inv K := by
    ext x
    simp
  right_inv L := by
    ext y
    simp

theorem gaussSum_congr {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (e : G ≃* H) : gaussSum G = gaussSum H := by
  unfold gaussSum
  refine Fintype.sum_equiv (subgroupEquivOfMulEquiv e) _ _ ?_
  intro K
  exact card_mulAut_congr (e.subgroupMap K)

theorem noncyclicGaussSum_congr {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (e : G ≃* H) : noncyclicGaussSum G = noncyclicGaussSum H := by
  classical
  unfold noncyclicGaussSum
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (subgroupEquivOfMulEquiv e) _ _ ?_
  intro K
  have hcyc : IsCyclic K ↔ IsCyclic (K.map e.toMonoidHom) :=
    isCyclic_iff_of_mulEquiv (e.subgroupMap K)
  have hcard : Nat.card (MulAut K) = Nat.card (MulAut (K.map e.toMonoidHom)) :=
    card_mulAut_congr (e.subgroupMap K)
  change (if ¬ IsCyclic K then Nat.card (MulAut K) else 0) =
    if ¬ IsCyclic (K.map e.toMonoidHom) then Nat.card (MulAut (K.map e.toMonoidHom)) else 0
  rw [hcyc, hcard]

theorem gaussFun_congr {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (e : G ≃* H) : gaussFun G = gaussFun H := by
  unfold gaussFun
  rw [gaussSum_congr e, Fintype.card_congr e.toEquiv]

/-! ### Generalized Gauss identity for cyclic subgroups -/

open Classical in
theorem cyclic_gaussSum_eq_card (G : Type*) [Group G] [Fintype G] :
    ∑ H ∈ Finset.univ.filter (fun H : Subgroup G => IsCyclic H), Nat.card (MulAut H) =
      Fintype.card G := by
  have hmap : ∀ g ∈ (Finset.univ : Finset G),
      Subgroup.zpowers g ∈ Finset.univ.filter (fun H : Subgroup G => IsCyclic H) := by
    intro g _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, inferInstance⟩
  have hfib := Finset.card_eq_sum_card_fiberwise hmap
  rw [Finset.card_univ] at hfib
  rw [hfib]
  refine Finset.sum_congr rfl ?_
  intro H hH
  rw [Finset.mem_filter] at hH
  have : IsCyclic H := hH.2
  rw [IsCyclic.card_mulAut H]
  let : Fintype H := Fintype.ofFinite H
  have hcardH : Nat.card H = Fintype.card H := Nat.card_eq_fintype_card
  rw [hcardH, ← IsCyclic.card_orderOf_eq_totient (α := H) dvd_rfl]
  refine Finset.card_bij (fun (x : H) _ => (x : G)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hle : Subgroup.zpowers (x : G) ≤ H := Subgroup.zpowers_le.mpr x.2
    have hcard_eq : Nat.card (Subgroup.zpowers (x : G)) = Nat.card H := by
      rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx.2, hcardH]
    exact Subgroup.eq_of_le_of_card_ge hle hcard_eq.ge
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro g hg
    rw [Finset.mem_filter] at hg
    have hgH : g ∈ H := by
      rw [← hg.2]
      exact Subgroup.mem_zpowers g
    refine ⟨⟨g, hgH⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← Subgroup.orderOf_coe, ← Nat.card_zpowers, hg.2, hcardH]

theorem gaussSum_eq_card_add_noncyclic (G : Type*) [Group G] [Fintype G] :
    gaussSum G = Fintype.card G + noncyclicGaussSum G := by
  classical
  unfold gaussSum noncyclicGaussSum
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Subgroup G)))
    (p := fun H : Subgroup G => IsCyclic H)]
  rw [cyclic_gaussSum_eq_card G]

theorem gaussFun_eq_one_add (G : Type*) [Group G] [Fintype G] :
    gaussFun G = 1 + (noncyclicGaussSum G : ℚ) / (Fintype.card G : ℚ) := by
  unfold gaussFun
  rw [gaussSum_eq_card_add_noncyclic, Nat.cast_add, add_div]
  have hne : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_self hne]

theorem one_le_gaussFun (G : Type*) [Group G] [Fintype G] : 1 ≤ gaussFun G := by
  rw [gaussFun_eq_one_add]
  have hnn : (0 : ℚ) ≤ (noncyclicGaussSum G : ℚ) / (Fintype.card G : ℚ) := by positivity
  linarith

theorem gaussFun_eq_one_iff_isCyclic (G : Type*) [Group G] [Fintype G] :
    gaussFun G = 1 ↔ IsCyclic G := by
  rw [gaussFun_eq_one_add]
  have hpos : (0 : ℚ) < (Fintype.card G : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hiff : 1 + (noncyclicGaussSum G : ℚ) / (Fintype.card G : ℚ) = 1 ↔
      noncyclicGaussSum G = 0 := by
    constructor
    · intro h
      have hdiv : (noncyclicGaussSum G : ℚ) / (Fintype.card G : ℚ) = 0 := by linarith
      have hcast : (noncyclicGaussSum G : ℚ) = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hpos.ne'
      exact Nat.cast_eq_zero.mp hcast
    · intro h
      simp [h]
  rw [hiff]
  classical
  unfold noncyclicGaussSum
  constructor
  · intro hsum
    by_contra hnc
    have htop_nc : ¬ IsCyclic (⊤ : Subgroup G) := fun h =>
      hnc ((isCyclic_iff_of_mulEquiv (Subgroup.topEquiv (G := G))).mp h)
    have hmem : (⊤ : Subgroup G) ∈ Finset.univ.filter (fun H : Subgroup G => ¬ IsCyclic H) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, htop_nc⟩
    have hle : Nat.card (MulAut (⊤ : Subgroup G)) ≤
        ∑ H ∈ Finset.univ.filter (fun H : Subgroup G => ¬ IsCyclic H), Nat.card (MulAut H) :=
      Finset.single_le_sum (f := fun H : Subgroup G => Nat.card (MulAut H))
        (fun _ _ => Nat.zero_le _) hmem
    have hcard_pos : 0 < Nat.card (MulAut (⊤ : Subgroup G)) := Nat.card_pos
    omega
  · intro hcyc
    refine Finset.sum_eq_zero ?_
    intro H hH
    rw [Finset.mem_filter] at hH
    exfalso
    exact hH.2 inferInstance

theorem gaussFun_lt_three_iff (G : Type*) [Group G] [Fintype G] :
    gaussFun G < 3 ↔ noncyclicGaussSum G < 2 * Fintype.card G := by
  rw [gaussFun_eq_one_add]
  have hpos : (0 : ℚ) < (Fintype.card G : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro h
    have h1 : (noncyclicGaussSum G : ℚ) / (Fintype.card G : ℚ) < 2 := by linarith
    have h2 : (noncyclicGaussSum G : ℚ) < 2 * (Fintype.card G : ℚ) := (div_lt_iff₀ hpos).mp h1
    exact_mod_cast h2
  · intro h
    have h2 : (noncyclicGaussSum G : ℚ) < 2 * (Fintype.card G : ℚ) := by exact_mod_cast h
    have h1 : (noncyclicGaussSum G : ℚ) / (Fintype.card G : ℚ) < 2 := (div_lt_iff₀ hpos).mpr h2
    linarith

/-! ### Coprime multiplicativity -/

theorem eq_one_of_pow_coprime {G : Type*} [Group G] {g : G} {m n : ℕ}
    (hm : g ^ m = 1) (hn : g ^ n = 1) (hcop : Nat.Coprime m n) : g = 1 := by
  have hd1 : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hm
  have hd2 : orderOf g ∣ n := orderOf_dvd_of_pow_eq_one hn
  have h1 : orderOf g = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
  exact orderOf_eq_one_iff.mp h1

/-- Automorphisms of a direct product of finite groups of coprime orders split as a product. -/
noncomputable def mulAutProdEquivOfCoprime {A B : Type*} [Group A] [Finite A] [Group B] [Finite B]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) :
    MulAut (A × B) ≃ MulAut A × MulAut B := by
  have hpowA : ∀ a : A, a ^ Nat.card A = 1 := by
    intro a
    have : Fintype A := Fintype.ofFinite A
    rw [Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have hpowB : ∀ b : B, b ^ Nat.card B = 1 := by
    intro b
    have : Fintype B := Fintype.ofFinite B
    rw [Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have hfst : ∀ (φ : MulAut (A × B)) (a : A), (φ (a, 1)).2 = 1 := by
    intro φ a
    refine eq_one_of_pow_coprime ?_ (hpowB _) hcop
    have h1 : (φ (a, 1)) ^ Nat.card A = 1 := by
      rw [← map_pow]
      have hp : (a, (1 : B)) ^ Nat.card A = 1 := Prod.ext (hpowA a) (one_pow _)
      rw [hp, map_one]
    exact congrArg Prod.snd h1
  have hsnd : ∀ (φ : MulAut (A × B)) (b : B), (φ (1, b)).1 = 1 := by
    intro φ b
    refine eq_one_of_pow_coprime (hpowA _) ?_ hcop
    have h1 : (φ (1, b)) ^ Nat.card B = 1 := by
      rw [← map_pow]
      have hp : ((1 : A), b) ^ Nat.card B = 1 := Prod.ext (one_pow _) (hpowB b)
      rw [hp, map_one]
    exact congrArg Prod.fst h1
  refine
    { toFun := fun φ =>
        ({ toFun := fun a => (φ (a, 1)).1
           invFun := fun a => (φ.symm (a, 1)).1
           left_inv := fun a => by
             have h1 : φ (a, 1) = ((φ (a, 1)).1, 1) := Prod.ext rfl (hfst φ a)
             have h2 := congrArg (fun p : A × B => (φ.symm p).1) h1
             simpa using h2.symm
           right_inv := fun a => by
             have h1 : φ.symm (a, 1) = ((φ.symm (a, 1)).1, 1) := Prod.ext rfl (hfst φ.symm a)
             have h2 := congrArg (fun p : A × B => (φ p).1) h1
             simpa using h2.symm
           map_mul' := fun x y => by
             have h : (x * y, (1 : B)) = (x, 1) * (y, 1) := by simp
             rw [h, map_mul, Prod.fst_mul] },
         { toFun := fun b => (φ (1, b)).2
           invFun := fun b => (φ.symm (1, b)).2
           left_inv := fun b => by
             have h1 : φ (1, b) = (1, (φ (1, b)).2) := Prod.ext (hsnd φ b) rfl
             have h2 := congrArg (fun p : A × B => (φ.symm p).2) h1
             simpa using h2.symm
           right_inv := fun b => by
             have h1 : φ.symm (1, b) = (1, (φ.symm (1, b)).2) := Prod.ext (hsnd φ.symm b) rfl
             have h2 := congrArg (fun p : A × B => (φ p).2) h1
             simpa using h2.symm
           map_mul' := fun x y => by
             have h : ((1 : A), x * y) = (1, x) * (1, y) := by simp
             rw [h, map_mul, Prod.snd_mul] })
      invFun := fun p => MulEquiv.prodCongr p.1 p.2
      left_inv := fun φ => by
        ext ⟨a, b⟩
        · change (φ (a, 1)).1 = (φ (a, b)).1
          have hab : (a, b) = (a, (1 : B)) * ((1 : A), b) := by simp
          rw [hab, map_mul, Prod.fst_mul, hsnd φ b, mul_one]
        · change (φ (1, b)).2 = (φ (a, b)).2
          have hab : (a, b) = (a, (1 : B)) * ((1 : A), b) := by simp
          rw [hab, map_mul, Prod.snd_mul, hfst φ a, one_mul]
      right_inv := fun ⟨φ₁, φ₂⟩ => by
        ext x
        · exact rfl
        · exact rfl }

theorem card_mulAut_prod_of_coprime {A B : Type*} [Group A] [Finite A] [Group B] [Finite B]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) :
    Nat.card (MulAut (A × B)) = Nat.card (MulAut A) * Nat.card (MulAut B) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (mulAutProdEquivOfCoprime hcop)

/-- Subgroups of a direct product of coprime-order finite groups decompose uniquely as products. -/
def subgroupProdEquivOfCoprime {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (hcop : Nat.Coprime (Fintype.card G) (Fintype.card H)) :
    Subgroup G × Subgroup H ≃ Subgroup (G × H) where
  toFun p := p.1.prod p.2
  invFun K := (K.map (MonoidHom.fst G H), K.map (MonoidHom.snd G H))
  left_inv := fun ⟨K₁, K₂⟩ => by
    ext x
    · simp only [Subgroup.mem_map, MonoidHom.coe_fst, Subgroup.mem_prod]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩
        exact ha
      · intro hx
        exact ⟨(x, 1), ⟨hx, K₂.one_mem⟩, rfl⟩
    · simp only [Subgroup.mem_map, MonoidHom.coe_snd, Subgroup.mem_prod]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨_, hb⟩, rfl⟩
        exact hb
      · intro hy
        exact ⟨(1, x), ⟨K₁.one_mem, hy⟩, rfl⟩
  right_inv K := by
    let m := Fintype.card G
    let n := Fintype.card H
    have hbez : (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n = 1 := by
      have hg := Nat.gcd_eq_gcd_ab m n
      rw [hcop.gcd_eq_one, Nat.cast_one] at hg
      exact hg.symm
    ext ⟨g, h⟩
    simp only [Subgroup.mem_prod, Subgroup.mem_map, MonoidHom.coe_fst, MonoidHom.coe_snd]
    constructor
    · rintro ⟨⟨⟨g₁, h₁⟩, hmem₁, rfl⟩, ⟨⟨g₂, h₂⟩, hmem₂, rfl⟩⟩
      have hg1 : (g₁, (1 : H)) ∈ K := by
        have hpow : (g₁, h₁) ^ ((n : ℤ) * Nat.gcdB m n) ∈ K := K.zpow_mem hmem₁ _
        have h1 : g₁ ^ ((n : ℤ) * Nat.gcdB m n) = g₁ := by
          have hexp : (n : ℤ) * Nat.gcdB m n = 1 - (m : ℤ) * Nat.gcdA m n := by linarith
          rw [hexp, zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow]
          simp
        have h2 : h₁ ^ ((n : ℤ) * Nat.gcdB m n) = 1 := by
          rw [zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow]
        have heq : (g₁, h₁) ^ ((n : ℤ) * Nat.gcdB m n) = (g₁, (1 : H)) :=
          Prod.ext (by simpa using h1) (by simpa using h2)
        rwa [heq] at hpow
      have h1h : ((1 : G), h₂) ∈ K := by
        have hpow : (g₂, h₂) ^ ((m : ℤ) * Nat.gcdA m n) ∈ K := K.zpow_mem hmem₂ _
        have h1 : g₂ ^ ((m : ℤ) * Nat.gcdA m n) = 1 := by
          rw [zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow]
        have h2 : h₂ ^ ((m : ℤ) * Nat.gcdA m n) = h₂ := by
          have hexp : (m : ℤ) * Nat.gcdA m n = 1 - (n : ℤ) * Nat.gcdB m n := by linarith
          rw [hexp, zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow]
          simp
        have heq : (g₂, h₂) ^ ((m : ℤ) * Nat.gcdA m n) = ((1 : G), h₂) :=
          Prod.ext (by simpa using h1) (by simpa using h2)
        rwa [heq] at hpow
      have hmul := K.mul_mem hg1 h1h
      simpa using hmul
    · intro hmem
      exact ⟨⟨(g, h), hmem, rfl⟩, ⟨(g, h), hmem, rfl⟩⟩

theorem gaussSum_prod_of_coprime {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (hcop : Nat.Coprime (Fintype.card G) (Fintype.card H)) :
    gaussSum (G × H) = gaussSum G * gaussSum H := by
  unfold gaussSum
  rw [← Fintype.sum_equiv (subgroupProdEquivOfCoprime hcop)
    (fun p : Subgroup G × Subgroup H => Nat.card (MulAut (p.1.prod p.2)))
    (fun K : Subgroup (G × H) => Nat.card (MulAut K))
    (fun _ => rfl)]
  have hterm : ∀ p : Subgroup G × Subgroup H,
      Nat.card (MulAut (p.1.prod p.2)) = Nat.card (MulAut p.1) * Nat.card (MulAut p.2) := by
    intro ⟨K₁, K₂⟩
    have hcopK : Nat.Coprime (Nat.card K₁) (Nat.card K₂) := by
      have hd1 : Nat.card K₁ ∣ Fintype.card G := by
        rw [← Nat.card_eq_fintype_card]
        exact Subgroup.card_subgroup_dvd_card K₁
      have hd2 : Nat.card K₂ ∣ Fintype.card H := by
        rw [← Nat.card_eq_fintype_card]
        exact Subgroup.card_subgroup_dvd_card K₂
      exact hcop.coprime_dvd_left hd1 |>.coprime_dvd_right hd2
    rw [card_mulAut_congr (Subgroup.prodEquiv K₁ K₂), card_mulAut_prod_of_coprime hcopK]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

theorem gaussFun_prod_of_coprime {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (hcop : Nat.Coprime (Fintype.card G) (Fintype.card H)) :
    gaussFun (G × H) = gaussFun G * gaussFun H := by
  unfold gaussFun
  rw [gaussSum_prod_of_coprime hcop, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]

/-! ### Elementary lower bounds on `|Aut(G)|` -/

theorem card_mulAut_ge_card_inn (G : Type*) [Group G] [Fintype G] :
    Fintype.card G / Nat.card (Subgroup.center G) ≤ Nat.card (MulAut G) := by
  let φ : G →* MulAut G := MulAut.conj
  have hker : φ.ker = Subgroup.center G := by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_center_iff, φ]
    constructor
    · intro hg x
      have hx := congrArg (fun f : MulAut G => f x) hg
      simp only [MulAut.conj_apply, MulAut.one_apply] at hx
      calc
        x * g = (g * x * g⁻¹) * g := by rw [hx]
        _ = g * x := by simp
    · intro hg
      ext x
      simp only [MulAut.conj_apply, MulAut.one_apply]
      rw [← hg x]
      simp
  have hquot_card : Nat.card (G ⧸ φ.ker) = Fintype.card G / Nat.card (Subgroup.center G) := by
    rw [hker, ← Subgroup.index_eq_card]
    have hlag : Nat.card (Subgroup.center G) * (Subgroup.center G).index = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card (α := G)]
      exact Subgroup.card_mul_index (Subgroup.center G)
    have hpos : 0 < Nat.card (Subgroup.center G) := Nat.card_pos
    exact (Nat.div_eq_of_eq_mul_right hpos hlag.symm).symm
  rw [← hquot_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
  exact Subgroup.card_le_of_le (le_top : φ.range ≤ ⊤) |>.trans_eq Subgroup.card_top

private theorem isMulCommutative_of_isCyclic_quotient_center {G : Type*} [Group G]
    (hcyc : IsCyclic (G ⧸ Subgroup.center G)) : IsMulCommutative G := by
  obtain ⟨q, hq⟩ := hcyc.exists_generator
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨⟨fun x y => ?_⟩⟩
  obtain ⟨m, hm⟩ := hq (QuotientGroup.mk x)
  obtain ⟨n, hn⟩ := hq (QuotientGroup.mk y)
  have hxm : (g ^ m)⁻¹ * x ∈ Subgroup.center G := by
    rw [← QuotientGroup.eq]
    simpa [QuotientGroup.mk_zpow] using hm
  have hyn : (g ^ n)⁻¹ * y ∈ Subgroup.center G := by
    rw [← QuotientGroup.eq]
    simpa [QuotientGroup.mk_zpow] using hn
  set z₁ := (g ^ m)⁻¹ * x
  set z₂ := (g ^ n)⁻¹ * y
  have hx_eq : x = g ^ m * z₁ := by simp [z₁]
  have hy_eq : y = g ^ n * z₂ := by simp [z₂]
  have hz₁ : ∀ a, a * z₁ = z₁ * a := Subgroup.mem_center_iff.mp hxm
  have hz₂ : ∀ a, a * z₂ = z₂ * a := Subgroup.mem_center_iff.mp hyn
  rw [hx_eq, hy_eq]
  calc
    g ^ m * z₁ * (g ^ n * z₂) = g ^ m * (z₁ * g ^ n) * z₂ := by group
    _ = g ^ m * (g ^ n * z₁) * z₂ := by rw [← hz₁ (g ^ n)]
    _ = (g ^ m * g ^ n) * (z₁ * z₂) := by group
    _ = (g ^ n * g ^ m) * (z₂ * z₁) := by rw [← zpow_add, add_comm m n, zpow_add, hz₁ z₂]
    _ = g ^ n * (g ^ m * z₂) * z₁ := by group
    _ = g ^ n * (z₂ * g ^ m) * z₁ := by rw [hz₂ (g ^ m)]
    _ = g ^ n * z₂ * (g ^ m * z₁) := by group

private theorem four_le_card_of_not_isCyclic {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsCyclic G) : 4 ≤ Nat.card G := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < Nat.card G := Nat.card_pos
  interval_cases h : Nat.card G
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
    exact hnc inferInstance
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact hnc (isCyclic_of_prime_card h)
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact hnc (isCyclic_of_prime_card h)

theorem four_le_card_mulAut_of_not_comm {G : Type*} [Group G] [Fintype G]
    (hG : ¬ IsMulCommutative G) : 4 ≤ Nat.card (MulAut G) := by
  have hq_nc : ¬ IsCyclic (G ⧸ Subgroup.center G) := fun hc =>
    hG (isMulCommutative_of_isCyclic_quotient_center hc)
  have h4 : 4 ≤ Nat.card (G ⧸ Subgroup.center G) := four_le_card_of_not_isCyclic hq_nc
  have hdiv : Nat.card (G ⧸ Subgroup.center G) =
      Fintype.card G / Nat.card (Subgroup.center G) := by
    rw [← Subgroup.index_eq_card]
    have hlag : Nat.card (Subgroup.center G) * (Subgroup.center G).index = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card (α := G)]
      exact Subgroup.card_mul_index (Subgroup.center G)
    exact (Nat.div_eq_of_eq_mul_right Nat.card_pos hlag.symm).symm
  rw [hdiv] at h4
  exact h4.trans (card_mulAut_ge_card_inn G)

private theorem isCyclic_pi_of_pairwise_coprime {ι : Type*} [Fintype ι] {n : ι → ℕ}
    (hpos : ∀ i, 0 < n i) (hcop : ∀ i j, i ≠ j → Nat.Coprime (n i) (n j)) :
    IsCyclic ((i : ι) → Multiplicative (ZMod (n i))) := by
  classical
  have hfin : ∀ (s : Finset ι),
      IsCyclic ((i : s) → Multiplicative (ZMod (n i.1))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : Subsingleton ((i : (∅ : Finset ι)) → Multiplicative (ZMod (n i.1))) :=
        ⟨fun f g => funext fun i => absurd i.2 (Finset.notMem_empty _)⟩
      exact inferInstance
    | insert a s ha ih =>
      have : NeZero (n a) := ⟨(hpos a).ne'⟩
      have : ∀ i : s, NeZero (n i.1) := fun i => ⟨(hpos i.1).ne'⟩
      let e : ((i : (insert a s : Finset ι)) → Multiplicative (ZMod (n i.1))) ≃*
          Multiplicative (ZMod (n a)) × ((i : s) → Multiplicative (ZMod (n i.1))) :=
        { toFun := fun f => (f ⟨a, Finset.mem_insert_self a s⟩,
            fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          invFun := fun p i =>
            if h : i.1 = a then cast (congrArg (fun j => Multiplicative (ZMod (n j))) h.symm) p.1
            else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
          left_inv := fun f => by
            funext ⟨i, hi⟩
            by_cases hia : i = a
            · subst hia; simp
            · simp [hia]
          right_inv := fun ⟨x, g⟩ => by
            apply Prod.ext
            · simp
            · funext i
              have hia : i.1 ≠ a := fun h => ha (h ▸ i.2)
              simp [hia]
          map_mul' := fun _ _ => rfl }
      rw [isCyclic_iff_of_mulEquiv e, Group.isCyclic_prod_iff]
      refine ⟨inferInstance, ih, ?_⟩
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_pi]
      simp only [Fintype.card_multiplicative, ZMod.card]
      refine Nat.Coprime.prod_right ?_
      intro i _
      exact hcop a i.1 (fun h => ha (h ▸ i.2))
  let eTop : ((i : ι) → Multiplicative (ZMod (n i))) ≃*
      ((i : (Finset.univ : Finset ι)) → Multiplicative (ZMod (n i.1))) :=
    { toFun := fun f i => f i.1
      invFun := fun f i => f ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact (isCyclic_iff_of_mulEquiv eTop).mpr (hfin Finset.univ)

private theorem four_le_card_addAut_zmod_prod {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hncop : ¬ Nat.Coprime a b) :
    4 ≤ Nat.card (AddAut (ZMod a × ZMod b)) := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  let d := Nat.gcd a b
  have hd_gt : 1 < d := by
    have hpos : 0 < d := Nat.gcd_pos_of_pos_left b (by omega)
    have hne : d ≠ 1 := hncop
    omega
  have hd_a : d ∣ a := Nat.gcd_dvd_left a b
  have hd_b : d ∣ b := Nat.gcd_dvd_right a b
  let a' := a / d
  let b' := b / d
  have ha'_mul : d * a' = a := Nat.mul_div_cancel' hd_a
  have hb'_mul : d * b' = b := Nat.mul_div_cancel' hd_b
  have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd (by omega) hd_a) (by omega)
  have hb'_pos : 0 < b' := Nat.div_pos (Nat.le_of_dvd (by omega) hd_b) (by omega)
  have ha'_lt : a' < a := Nat.div_lt_self (by omega) hd_gt
  have hb'_lt : b' < b := Nat.div_lt_self (by omega) hd_gt
  have ha'_ne : (a' : ZMod a) ≠ 0 := by
    intro h
    have hdvd : a ∣ a' := (ZMod.natCast_eq_zero_iff a' a).mp h
    have := Nat.le_of_dvd ha'_pos hdvd
    omega
  have hb'_ne : (b' : ZMod b) ≠ 0 := by
    intro h
    have hdvd : b ∣ b' := (ZMod.natCast_eq_zero_iff b' b).mp h
    have := Nat.le_of_dvd hb'_pos hdvd
    omega
  let ιBase : ℤ →+ ZMod a :=
    { toFun := fun k => (a' : ZMod a) * (k : ZMod a)
      map_zero' := by simp
      map_add' := fun x y => by push_cast; ring }
  let πBase : ℤ →+ ZMod b :=
    { toFun := fun k => (b' : ZMod b) * (k : ZMod b)
      map_zero' := by simp
      map_add' := fun x y => by push_cast; ring }
  let ιHom : ZMod b →+ ZMod a :=
    ZMod.lift b ⟨ιBase, by
      show (a' : ZMod a) * ((b : ℤ) : ZMod a) = 0
      rw [Int.cast_natCast]
      have hcast : ((a' : ZMod a) * (b : ZMod a)) = ((a' * b : ℕ) : ZMod a) := by push_cast; rfl
      rw [hcast, ZMod.natCast_eq_zero_iff]
      refine ⟨b', ?_⟩
      calc
        a' * b = a' * (d * b') := by rw [hb'_mul]
        _ = (d * a') * b' := by ring
        _ = a * b' := by rw [ha'_mul]⟩
  let πHom : ZMod a →+ ZMod b :=
    ZMod.lift a ⟨πBase, by
      show (b' : ZMod b) * ((a : ℤ) : ZMod b) = 0
      rw [Int.cast_natCast]
      have hcast : ((b' : ZMod b) * (a : ZMod b)) = ((b' * a : ℕ) : ZMod b) := by push_cast; rfl
      rw [hcast, ZMod.natCast_eq_zero_iff]
      refine ⟨a', ?_⟩
      calc
        b' * a = b' * (d * a') := by rw [ha'_mul]
        _ = (d * b') * a' := by ring
        _ = b * a' := by rw [hb'_mul]⟩
  have hι1 : ιHom 1 = (a' : ZMod a) := by
    have h1 : (1 : ZMod b) = ((1 : ℤ) : ZMod b) := by simp
    rw [h1, ZMod.lift_coe]
    simp [ιBase]
  have hπ1 : πHom 1 = (b' : ZMod b) := by
    have h1 : (1 : ZMod a) = ((1 : ℤ) : ZMod a) := by simp
    rw [h1, ZMod.lift_coe]
    simp [πBase]
  let f₁ : AddAut (ZMod a × ZMod b) := AddEquiv.refl _
  let f₂ : AddAut (ZMod a × ZMod b) :=
    { toFun := fun p => (p.1 + ιHom p.2, p.2)
      invFun := fun p => (p.1 - ιHom p.2, p.2)
      left_inv := fun ⟨x, y⟩ => by simp
      right_inv := fun ⟨x, y⟩ => by simp
      map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ =>
        Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring) rfl }
  let f₃ : AddAut (ZMod a × ZMod b) :=
    { toFun := fun p => (p.1, p.2 + πHom p.1)
      invFun := fun p => (p.1, p.2 - πHom p.1)
      left_inv := fun ⟨x, y⟩ => by simp
      right_inv := fun ⟨x, y⟩ => by simp
      map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ =>
        Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring) }
  let f₄ : AddAut (ZMod a × ZMod b) := f₃.trans f₂
  let g : Fin 4 → AddAut (ZMod a × ZMod b) := ![f₁, f₂, f₃, f₄]
  have h12 : f₁ ≠ f₂ := by
    intro h
    have := congrArg (fun φ : AddAut (ZMod a × ZMod b) => (φ (0, 1)).1) h
    simp [f₁, f₂, hι1] at this
    exact ha'_ne this.symm
  have h13 : f₁ ≠ f₃ := by
    intro h
    have := congrArg (fun φ : AddAut (ZMod a × ZMod b) => (φ (1, 0)).2) h
    simp [f₁, f₃, hπ1] at this
    exact hb'_ne this.symm
  have h14 : f₁ ≠ f₄ := by
    intro h
    have := congrArg (fun φ : AddAut (ZMod a × ZMod b) => (φ (1, 0)).2) h
    simp [f₁, f₄, f₂, f₃, hπ1] at this
    exact hb'_ne this.symm
  have h23 : f₂ ≠ f₃ := by
    intro h
    have := congrArg (fun φ : AddAut (ZMod a × ZMod b) => (φ (1, 0)).2) h
    simp [f₂, f₃, hπ1] at this
    exact hb'_ne this.symm
  have h24 : f₂ ≠ f₄ := by
    intro h
    have := congrArg (fun φ : AddAut (ZMod a × ZMod b) => (φ (1, 0)).2) h
    simp [f₂, f₄, f₃, hπ1] at this
    exact hb'_ne this.symm
  have h34 : f₃ ≠ f₄ := by
    intro h
    have := congrArg (fun φ : AddAut (ZMod a × ZMod b) => (φ (0, 1)).1) h
    simp [f₃, f₄, f₂, hι1] at this
    exact ha'_ne this.symm
  have hinj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
    all_goals first
      | exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h14
      | exact absurd hij h23 | exact absurd hij h24 | exact absurd hij h34
      | exact absurd hij.symm h12 | exact absurd hij.symm h13 | exact absurd hij.symm h14
      | exact absurd hij.symm h23 | exact absurd hij.symm h24 | exact absurd hij.symm h34
  have : Finite (AddAut (ZMod a × ZMod b)) :=
    Finite.of_injective (fun φ : AddAut (ZMod a × ZMod b) => (φ : ZMod a × ZMod b → ZMod a × ZMod b))
      DFunLike.coe_injective
  have hle := Nat.card_le_card_of_injective g hinj
  simpa using hle

theorem card_mulAut_noncyclic_ge_four {G : Type*} [Group G] [Fintype G]
    (hnc : ¬ IsCyclic G) : 4 ≤ Nat.card (MulAut G) := by
  by_cases hcomm : IsMulCommutative G
  · let : CommGroup G := { ‹Group G› with mul_comm := hcomm.is_comm.comm }
    obtain ⟨ι, hfin, n, hn_gt, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
    have hnc' : ¬ IsCyclic ((i : ι) → Multiplicative (ZMod (n i))) :=
      fun hc => hnc ((isCyclic_iff_of_mulEquiv e).mpr hc)
    have hex : ∃ i j : ι, i ≠ j ∧ ¬ Nat.Coprime (n i) (n j) := by
      by_contra hall
      push Not at hall
      exact hnc' (isCyclic_pi_of_pairwise_coprime (fun i => by have := hn_gt i; omega) hall)
    obtain ⟨i₀, i₁, hne, hncop⟩ := hex
    classical
    let R := {i : ι // i ≠ i₀ ∧ i ≠ i₁}
    let eSplit : ((i : ι) → Multiplicative (ZMod (n i))) ≃*
        (Multiplicative (ZMod (n i₀)) × Multiplicative (ZMod (n i₁))) ×
          ((r : R) → Multiplicative (ZMod (n r.1))) :=
      { toFun := fun f => ((f i₀, f i₁), fun r => f r.1)
        invFun := fun p i =>
          if h0 : i = i₀ then h0 ▸ p.1.1
          else if h1 : i = i₁ then h1 ▸ p.1.2
          else p.2 ⟨i, h0, h1⟩
        left_inv := fun f => by
          funext i
          by_cases h0 : i = i₀
          · subst h0; simp
          · by_cases h1 : i = i₁
            · subst h1; simp [h0]
            · simp [h0, h1]
        right_inv := fun ⟨⟨x, y⟩, g⟩ => by
          apply Prod.ext
          · apply Prod.ext
            · simp
            · simp [hne.symm]
          · funext ⟨r, hr0, hr1⟩
            simp [hr0, hr1]
        map_mul' := fun _ _ => rfl }
    rw [card_mulAut_congr (e.trans eSplit)]
    have h4add : 4 ≤ Nat.card (AddAut (ZMod (n i₀) × ZMod (n i₁))) :=
      four_le_card_addAut_zmod_prod (hn_gt i₀) (hn_gt i₁) hncop
    let eProd : Multiplicative (ZMod (n i₀) × ZMod (n i₁)) ≃*
        Multiplicative (ZMod (n i₀)) × Multiplicative (ZMod (n i₁)) :=
      { toFun := fun x => (Multiplicative.ofAdd (Multiplicative.toAdd x).1,
          Multiplicative.ofAdd (Multiplicative.toAdd x).2)
        invFun := fun p => Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    let eMA : AddAut (ZMod (n i₀) × ZMod (n i₁)) ≃
        MulAut (Multiplicative (ZMod (n i₀)) × Multiplicative (ZMod (n i₁))) :=
      { toFun := fun φ => eProd.symm.trans ((AddEquiv.toMultiplicative φ).trans eProd)
        invFun := fun ψ => AddEquiv.toMultiplicative.symm (eProd.trans (ψ.trans eProd.symm))
        left_inv := fun φ => by ext ⟨x, y⟩ <;> rfl
        right_inv := fun ψ => by ext ⟨x, y⟩ <;> rfl }
    have h4mul : 4 ≤ Nat.card (MulAut (Multiplicative (ZMod (n i₀)) × Multiplicative (ZMod (n i₁)))) := by
      rw [← Nat.card_congr eMA]
      exact h4add
    let inj : MulAut (Multiplicative (ZMod (n i₀)) × Multiplicative (ZMod (n i₁))) →
        MulAut ((Multiplicative (ZMod (n i₀)) × Multiplicative (ZMod (n i₁))) ×
          ((r : R) → Multiplicative (ZMod (n r.1)))) :=
      fun φ => MulEquiv.prodCongr φ (MulEquiv.refl _)
    have hinj : Function.Injective inj := by
      intro φ₁ φ₂ h
      ext p
      · have h1 := congrArg (fun ψ => (ψ (p, 1)).1.1) h
        exact h1
      · have h2 := congrArg (fun ψ => (ψ (p, 1)).1.2) h
        exact h2
    have : ∀ i, NeZero (n i) := fun i => ⟨by have := hn_gt i; omega⟩
    have : Finite (MulAut ((Multiplicative (ZMod (n i₀)) × Multiplicative (ZMod (n i₁))) ×
        ((r : R) → Multiplicative (ZMod (n r.1))))) :=
      Finite.of_injective (fun ψ => (ψ : _ → _)) DFunLike.coe_injective
    exact h4mul.trans (Nat.card_le_card_of_injective inj hinj)
  · exact four_le_card_mulAut_of_not_comm hcomm

end GaussGroupFunction
