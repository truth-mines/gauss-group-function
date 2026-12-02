module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import GaussGroupFunction.Defs

/-!
# Fundamental Embedding Identity and Abelian `p`-Group Classification

Proves the fundamental embedding identity
`∑_{K ≤ G, K ≅ H} |Aut(K)| = |Inj(H, G)|`,
general lower-bound combinators for families of pairwise non-isomorphic subgroups,
the central elementary abelian embedding bound for finite `p`-groups, the exact formula
`f(Z_{p^k} × Z_p) = p^2 - p + 1 - (p - 1) / p^k`, and the classification of finite
abelian `p`-groups with `f(P) < 7 / 2`.
-/

set_option autoImplicit false

@[expose] public section

namespace GaussGroupFunction

open scoped BigOperators

/-! ### Small reusable arithmetic and order helpers -/

private theorem mul_zmod_pow_card {m : ℕ} [NeZero m] (x : Multiplicative (ZMod m)) :
    x ^ m = 1 := by
  have h := pow_card_eq_one (x := x)
  have hcard : Fintype.card (Multiplicative (ZMod m)) = m := by simp [ZMod.card]
  rwa [hcard] at h

private theorem pow_add_mod_of_pow_eq_one {G : Type*} [Group G] {x : G} {m : ℕ}
    (hxm : x ^ m = 1) (a b : ℕ) : x ^ ((a + b) % m) = x ^ a * x ^ b := by
  have hdiv : a + b = (a + b) % m + m * ((a + b) / m) := by
    have := Nat.mod_add_div (a + b) m
    linarith
  calc
    x ^ ((a + b) % m) = x ^ ((a + b) % m) * (x ^ m) ^ ((a + b) / m) := by
      rw [hxm, one_pow, mul_one]
    _ = x ^ ((a + b) % m + m * ((a + b) / m)) := by rw [pow_add, pow_mul]
    _ = x ^ (a + b) := by rw [← hdiv]
    _ = x ^ a * x ^ b := pow_add x a b

private theorem zpow_eq_pow_zmod_val {G : Type*} [Group G] {w : G} {m : ℕ} [NeZero m]
    (hm : w ^ m = 1) (k : ℤ) : w ^ k = w ^ (k : ZMod m).val := by
  have hdvd : ((m : ℕ) : ℤ) ∣ k - (((k : ZMod m).val : ℕ) : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨t, ht⟩ := hdvd
  have hk : k = (((k : ZMod m).val : ℕ) : ℤ) + ((m : ℕ) : ℤ) * t := by linarith
  conv_lhs => rw [hk]
  rw [zpow_add, zpow_natCast, zpow_mul, zpow_natCast, hm, one_zpow, mul_one]

private theorem dvd_of_eq_mul_dvd {a b c d : ℕ} (h : a = b * c) (hd : a ∣ b * d) (hb : 0 < b) :
    c ∣ d :=
  (Nat.mul_dvd_mul_iff_left hb).mp (h ▸ hd)

private theorem dvd_of_eq_mul_dvd_right {a b c d : ℕ} (h : b * c = a) (hd : c ∣ d) :
    a ∣ b * d :=
  h ▸ Nat.mul_dvd_mul_left b hd

private theorem eq_inv_of_mul_eq_one_left {G : Type*} [Group G] {a b : G} (h : a * b = 1) :
    a⁻¹ = b := by
  calc
    a⁻¹ = a⁻¹ * (a * b) := by rw [h, mul_one]
    _ = b := by simp

private theorem one_add_mul_div_of_mod_eq_one {n p : ℕ} (h : n % p = 1) :
    n = 1 + p * (n / p) := by
  have hmd := Nat.mod_add_div n p
  rw [h] at hmd
  exact hmd.symm

private theorem orderOf_pow_prime_pred {G : Type*} [Group G] {u : G} {p c : ℕ}
    (hp : p.Prime) (hc : 1 ≤ c) (hu : orderOf u = p ^ c) :
    orderOf (u ^ (p ^ (c - 1))) = p := by
  have hpos : 0 < p ^ (c - 1) := pow_pos hp.pos (c - 1)
  have hmul : p ^ (c - 1) * p = p ^ c := by
    rw [← pow_succ, Nat.sub_add_cancel hc]
  rw [orderOf_pow' u hpos.ne', hu]
  have hgcd : Nat.gcd (p ^ c) (p ^ (c - 1)) = p ^ (c - 1) :=
    Nat.gcd_eq_right ⟨p, by rw [← hmul, mul_comm]⟩
  rw [hgcd]
  exact Nat.div_eq_of_eq_mul_right hpos hmul.symm

private theorem orderOf_ofAdd_one_zmod {m : ℕ} [NeZero m] (hm : 0 < m) :
    orderOf (Multiplicative.ofAdd (1 : ZMod m)) = m := by
  rw [orderOf_eq_iff hm]
  refine ⟨mul_zmod_pow_card _, ?_⟩
  intro k hk hkpos hpow
  have h0 : (k : ZMod m) = 0 := by
    have h := congrArg Multiplicative.toAdd hpow
    simpa [nsmul_eq_mul] using h
  have hdvd : m ∣ k := (ZMod.natCast_eq_zero_iff k m).mp h0
  have := Nat.le_of_dvd hkpos hdvd
  omega

/-! ### Fundamental Embedding Identity -/

open Classical in
theorem sum_card_mulAut_iso_and_eq_card_inj {H G : Type*} [Group H] [Fintype H]
    [Group G] [Fintype G] (Q : Subgroup G → Prop) :
    ∑ K ∈ Finset.univ.filter (fun K : Subgroup G => Nonempty (H ≃* K) ∧ Q K),
        Nat.card (MulAut K) =
      Nat.card {f : H →* G // Function.Injective f ∧ Q f.range} := by
  have : Finite (H →* G) :=
    Finite.of_injective (fun f : H →* G => (f : H → G)) DFunLike.coe_injective
  let InjQ := {f : H →* G // Function.Injective f ∧ Q f.range}
  let : Fintype InjQ := Fintype.ofFinite InjQ
  rw [Nat.card_eq_fintype_card]
  have hmap : ∀ f ∈ (Finset.univ : Finset InjQ),
      f.1.range ∈ Finset.univ.filter (fun K : Subgroup G => Nonempty (H ≃* K) ∧ Q K) := by
    intro f _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ⟨MonoidHom.ofInjective f.2.1⟩, f.2.2⟩
  have hfib := Finset.card_eq_sum_card_fiberwise hmap
  rw [Finset.card_univ] at hfib
  rw [hfib]
  refine Finset.sum_congr rfl ?_
  intro K hK
  rw [Finset.mem_filter] at hK
  obtain ⟨φK⟩ := hK.2.1
  have hQK : Q K := hK.2.2
  let e : MulAut K ≃ {f : InjQ // f.1.range = K} :=
    { toFun := fun α =>
        let g : H →* G := K.subtype.comp (α.toMonoidHom.comp φK.toMonoidHom)
        have hginj : Function.Injective g :=
          Subtype.val_injective.comp (α.injective.comp φK.injective)
        have hgrange : g.range = K := by
          have hsurj : Function.Surjective (α.toMonoidHom.comp φK.toMonoidHom) :=
            α.surjective.comp φK.surjective
          rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hsurj,
            ← MonoidHom.range_eq_map, Subgroup.range_subtype]
        ⟨⟨g, hginj, hgrange.symm ▸ hQK⟩, hgrange⟩
      invFun := fun f =>
        φK.symm.trans ((MonoidHom.ofInjective f.1.2.1).trans (MulEquiv.subgroupCongr f.2))
      left_inv := fun α => by
        ext x
        change ((K.subtype.comp (α.toMonoidHom.comp φK.toMonoidHom)) (φK.symm x)) = (α x : G)
        simp
      right_inv := fun f => by
        apply Subtype.ext
        apply Subtype.ext
        ext x
        change (K.subtype ((MulEquiv.subgroupCongr f.2)
          ((MonoidHom.ofInjective f.1.2.1) (φK.symm (φK x))))) = f.1.1 x
        simp [MonoidHom.ofInjective_apply] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

open Classical in
theorem sum_card_mulAut_iso_eq_card_inj {H G : Type*} [Group H] [Fintype H]
    [Group G] [Fintype G] :
    ∑ K ∈ Finset.univ.filter (fun K : Subgroup G => Nonempty (H ≃* K)),
        Nat.card (MulAut K) =
      Nat.card {f : H →* G // Function.Injective f} := by
  convert sum_card_mulAut_iso_and_eq_card_inj (H := H) (G := G) (fun _ => True) using 1
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext K
    simp
  · exact Nat.card_congr ⟨fun f => ⟨f.1, f.2, trivial⟩, fun f => ⟨f.1, f.2.1⟩,
      fun _ => rfl, fun _ => rfl⟩

/-! ### Lower-bound combinators for pairwise non-isomorphic subgroup families -/

theorem sum_subgroup_ge_sum_inj_and {ι G : Type*} [Group G] [Fintype G]
    (s : Finset ι) (H : ι → Type*) [∀ i, Group (H i)] [∀ i, Fintype (H i)]
    (P Q : Subgroup G → Prop) [DecidablePred P]
    (hPQ : ∀ i ∈ s, ∀ K : Subgroup G, Nonempty (H i ≃* K) → Q K → P K)
    (hni : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Nonempty (H i ≃* H j)) :
    ∑ i ∈ s, Nat.card {f : H i →* G // Function.Injective f ∧ Q f.range} ≤
      ∑ K ∈ Finset.univ.filter P, Nat.card (MulAut K) := by
  let : DecidableEq (Subgroup G) := Classical.decEq (Subgroup G)
  let S : ι → Finset (Subgroup G) :=
    open Classical in
    fun i => Finset.univ.filter (fun K : Subgroup G => Nonempty (H i ≃* K) ∧ Q K)
  have hsum_eq : ∀ i ∈ s,
      Nat.card {f : H i →* G // Function.Injective f ∧ Q f.range} =
        ∑ K ∈ S i, Nat.card (MulAut K) := by
    intro i _
    exact (sum_card_mulAut_iso_and_eq_card_inj (H := H i) (G := G) Q).symm
  rw [Finset.sum_congr rfl hsum_eq]
  have hdisj : (s : Set ι).PairwiseDisjoint S := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro K hKi hKj
    simp only [S, Finset.mem_filter] at hKi hKj
    obtain ⟨ei⟩ := hKi.2.1
    obtain ⟨ej⟩ := hKj.2.1
    exact hni i hi j hj hij ⟨ei.trans ej.symm⟩
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum_of_subset ?_
  intro K hK
  rw [Finset.mem_biUnion] at hK
  obtain ⟨i, hi, hKi⟩ := hK
  simp only [S, Finset.mem_filter] at hKi
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hPQ i hi K hKi.2.1 hKi.2.2⟩

theorem sum_subgroup_ge_sum_inj {ι G : Type*} [Group G] [Fintype G]
    (s : Finset ι) (H : ι → Type*) [∀ i, Group (H i)] [∀ i, Fintype (H i)]
    (P : Subgroup G → Prop) [DecidablePred P]
    (hP : ∀ i ∈ s, ∀ K : Subgroup G, Nonempty (H i ≃* K) → P K)
    (hni : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Nonempty (H i ≃* H j)) :
    ∑ i ∈ s, Nat.card {f : H i →* G // Function.Injective f} ≤
      ∑ K ∈ Finset.univ.filter P, Nat.card (MulAut K) := by
  have h := sum_subgroup_ge_sum_inj_and s H P (fun _ => True)
    (fun i hi K hK _ => hP i hi K hK) hni
  have heq : ∀ i ∈ s,
      Nat.card {f : H i →* G // Function.Injective f} =
        Nat.card {f : H i →* G // Function.Injective f ∧ True} := by
    intro i _
    exact Nat.card_congr ⟨fun f => ⟨f.1, f.2, trivial⟩, fun f => ⟨f.1, f.2.1⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Finset.sum_congr rfl heq]
  exact h

theorem noncyclicGaussSum_ge_sum_inj_and {ι G : Type*} [Group G] [Fintype G]
    (s : Finset ι) (H : ι → Type*) [∀ i, Group (H i)] [∀ i, Fintype (H i)]
    (Q : Subgroup G → Prop)
    (hnc : ∀ i ∈ s, ¬ IsCyclic (H i))
    (hni : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Nonempty (H i ≃* H j)) :
    ∑ i ∈ s, Nat.card {f : H i →* G // Function.Injective f ∧ Q f.range} ≤
      noncyclicGaussSum G := by
  unfold noncyclicGaussSum
  open Classical in
  refine sum_subgroup_ge_sum_inj_and s H (fun K : Subgroup G => ¬ IsCyclic K) Q ?_ hni
  intro i hi K ⟨e⟩ _
  exact fun hc => hnc i hi ((isCyclic_iff_of_mulEquiv e).mpr hc)

theorem noncyclicGaussSum_ge_sum_inj {ι G : Type*} [Group G] [Fintype G]
    (s : Finset ι) (H : ι → Type*) [∀ i, Group (H i)] [∀ i, Fintype (H i)]
    (hnc : ∀ i ∈ s, ¬ IsCyclic (H i))
    (hni : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Nonempty (H i ≃* H j)) :
    ∑ i ∈ s, Nat.card {f : H i →* G // Function.Injective f} ≤ noncyclicGaussSum G := by
  unfold noncyclicGaussSum
  open Classical in
  refine sum_subgroup_ge_sum_inj s H (fun K : Subgroup G => ¬ IsCyclic K) ?_ hni
  intro i hi K ⟨e⟩
  exact fun hc => hnc i hi ((isCyclic_iff_of_mulEquiv e).mpr hc)

theorem noncyclicGaussSum_ge_card_inj {H G : Type*} [Group H] [Fintype H]
    [Group G] [Fintype G] (hnc : ¬ IsCyclic H) :
    Nat.card {f : H →* G // Function.Injective f} ≤ noncyclicGaussSum G := by
  have h := noncyclicGaussSum_ge_sum_inj (G := G) ({()} : Finset Unit) (fun _ => H)
    (fun _ _ => hnc) (fun i _ j _ hij => absurd (Subsingleton.elim i j) hij)
  simpa using h

/-! ### Elementary `p`-power torsion cardinalities -/

private theorem card_pow_p_pow_eq_one_zmod_pow {p c d : ℕ} (hp : p.Prime) [NeZero p] :
    Nat.card {x : Multiplicative (ZMod (p ^ c)) // x ^ (p ^ d) = 1} = p ^ min c d := by
  have : NeZero (p ^ c) := ⟨pow_ne_zero c hp.ne_zero⟩
  by_cases hcd : c ≤ d
  · rw [min_eq_left hcd]
    have hall : ∀ x : Multiplicative (ZMod (p ^ c)), x ^ (p ^ d) = 1 := by
      intro x
      obtain ⟨q, hq⟩ := Nat.pow_dvd_pow p hcd
      rw [hq, pow_mul, mul_zmod_pow_card, one_pow]
    let e : Multiplicative (ZMod (p ^ c)) ≃
        {x : Multiplicative (ZMod (p ^ c)) // x ^ (p ^ d) = 1} :=
      ⟨fun x => ⟨x, hall x⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  · have hdc : d ≤ c := by omega
    rw [min_eq_right hdc]
    have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
    have hmul_pow : p ^ d * p ^ (c - d) = p ^ c := by
      rw [← pow_add, Nat.add_sub_of_le hdc]
    have hpos_cd : 0 < p ^ (c - d) := pow_pos hp.pos (c - d)
    have hiff : ∀ x : Multiplicative (ZMod (p ^ c)),
        x ^ (p ^ d) = 1 ↔ p ^ (c - d) ∣ (Multiplicative.toAdd x).val := by
      intro x
      have hpow_eq : x ^ (p ^ d) = 1 ↔ (p ^ d : ℕ) • Multiplicative.toAdd x = 0 := by
        constructor
        · intro h
          simpa using congrArg Multiplicative.toAdd h
        · intro h
          apply Multiplicative.toAdd.injective
          simpa using h
      rw [hpow_eq, nsmul_eq_mul]
      have hval : ((p ^ d : ℕ) : ZMod (p ^ c)) * Multiplicative.toAdd x =
          (((p ^ d * (Multiplicative.toAdd x).val : ℕ)) : ZMod (p ^ c)) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [hval, ZMod.natCast_eq_zero_iff]
      constructor
      · intro hdvd
        exact dvd_of_eq_mul_dvd hmul_pow.symm hdvd (pow_pos hp.pos d)
      · intro hdvd
        exact dvd_of_eq_mul_dvd_right hmul_pow hdvd
    let e : ZMod (p ^ d) ≃ {x : Multiplicative (ZMod (p ^ c)) // x ^ (p ^ d) = 1} :=
      { toFun := fun a =>
          ⟨Multiplicative.ofAdd (((a.val * p ^ (c - d) : ℕ) : ZMod (p ^ c))), by
            rw [hiff]
            have hlt : a.val * p ^ (c - d) < p ^ c := by
              rw [← hmul_pow]
              exact Nat.mul_lt_mul_of_pos_right a.val_lt hpos_cd
            rw [toAdd_ofAdd, ZMod.val_natCast_of_lt hlt]
            exact dvd_mul_left _ _⟩
        invFun := fun x => (((Multiplicative.toAdd x.1).val / p ^ (c - d) : ℕ) : ZMod (p ^ d))
        left_inv := fun a => by
          have hlt : a.val * p ^ (c - d) < p ^ c := by
            rw [← hmul_pow]
            exact Nat.mul_lt_mul_of_pos_right a.val_lt hpos_cd
          simp only [toAdd_ofAdd, ZMod.val_natCast_of_lt hlt,
            Nat.mul_div_cancel _ hpos_cd, ZMod.natCast_zmod_val]
        right_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          have hdvd : p ^ (c - d) ∣ (Multiplicative.toAdd x).val := (hiff x).mp hx
          have hlt : (Multiplicative.toAdd x).val / p ^ (c - d) < p ^ d := by
            rw [Nat.div_lt_iff_lt_mul hpos_cd, hmul_pow]
            exact (Multiplicative.toAdd x).val_lt
          simp only [ZMod.val_natCast_of_lt hlt, Nat.div_mul_cancel hdvd,
            ZMod.natCast_zmod_val, ofAdd_toAdd] }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

private theorem card_pow_p_eq_one_zmod_pow {p c : ℕ} (hp : p.Prime) [NeZero p] (hc : 1 ≤ c) :
    Nat.card {x : Multiplicative (ZMod (p ^ c)) // x ^ p = 1} = p := by
  simpa [pow_one, Nat.min_eq_right hc] using
    card_pow_p_pow_eq_one_zmod_pow (p := p) (c := c) (d := 1) hp

private theorem isPGroup_zmod_pow_prod_pi {p c s : ℕ} (hp : p.Prime) [NeZero p] :
    IsPGroup p (Multiplicative (ZMod (p ^ c)) × (Fin s → Multiplicative (ZMod p))) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ c) := ⟨pow_ne_zero c hp.ne_zero⟩
  refine IsPGroup.of_card (n := c + s) ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_pi,
    Fintype.card_multiplicative, ZMod.card]
  simp [ZMod.card, pow_add]

private theorem card_pow_p_eq_one_zmod_pow_prod_pi {p c s : ℕ} (hp : p.Prime) [NeZero p]
    (hc : 1 ≤ c) :
    Nat.card {x : Multiplicative (ZMod (p ^ c)) × (Fin s → Multiplicative (ZMod p)) //
      x ^ p = 1} = p ^ (s + 1) := by
  have : NeZero (p ^ c) := ⟨pow_ne_zero c hp.ne_zero⟩
  have hpi_pow : ∀ y : Fin s → Multiplicative (ZMod p), y ^ p = 1 := by
    intro y
    funext i
    exact mul_zmod_pow_card (y i)
  let e : {x : Multiplicative (ZMod (p ^ c)) × (Fin s → Multiplicative (ZMod p)) //
      x ^ p = 1} ≃
      {x : Multiplicative (ZMod (p ^ c)) // x ^ p = 1} × (Fin s → Multiplicative (ZMod p)) :=
    { toFun := fun g => (⟨g.1.1, congrArg Prod.fst g.2⟩, g.1.2)
      invFun := fun q => ⟨(q.1.1, q.2), Prod.ext q.1.2 (hpi_pow q.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, card_pow_p_eq_one_zmod_pow hp hc,
    Nat.card_eq_fintype_card, Fintype.card_pi]
  simp [ZMod.card, pow_succ']

private theorem not_isCyclic_zmod_pow_prod_pi {p c s : ℕ} (hp : p.Prime) [NeZero p]
    (hc : 1 ≤ c) (hs : 1 ≤ s) :
    ¬ IsCyclic (Multiplicative (ZMod (p ^ c)) × (Fin s → Multiplicative (ZMod p))) := by
  have : NeZero (p ^ c) := ⟨pow_ne_zero c hp.ne_zero⟩
  intro hcyc
  have hle : Fintype.card {x : Multiplicative (ZMod (p ^ c)) × (Fin s → Multiplicative (ZMod p)) //
      x ^ p = 1} ≤ p := by
    have h := IsCyclic.card_pow_eq_one_le
      (α := Multiplicative (ZMod (p ^ c)) × (Fin s → Multiplicative (ZMod p))) hp.pos
    simpa [Fintype.card_subtype] using h
  rw [← Nat.card_eq_fintype_card, card_pow_p_eq_one_zmod_pow_prod_pi hp hc] at hle
  have hge : p ^ 2 ≤ p ^ (s + 1) := Nat.pow_le_pow_right hp.pos (by omega)
  have hgt : p < p ^ 2 := by nlinarith [hp.two_le]
  omega

private theorem zmod_pow_prod_pi_iso_eq {p c₁ c₂ s₁ s₂ : ℕ} (hp : p.Prime) [NeZero p]
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (e : (Multiplicative (ZMod (p ^ c₁)) × (Fin s₁ → Multiplicative (ZMod p))) ≃*
      (Multiplicative (ZMod (p ^ c₂)) × (Fin s₂ → Multiplicative (ZMod p)))) :
    c₁ = c₂ ∧ s₁ = s₂ := by
  have : NeZero (p ^ c₁) := ⟨pow_ne_zero c₁ hp.ne_zero⟩
  have : NeZero (p ^ c₂) := ⟨pow_ne_zero c₂ hp.ne_zero⟩
  have htor : p ^ (s₁ + 1) = p ^ (s₂ + 1) := by
    rw [← card_pow_p_eq_one_zmod_pow_prod_pi hp hc₁,
      ← card_pow_p_eq_one_zmod_pow_prod_pi hp hc₂]
    refine Nat.card_congr
      ⟨fun x => ⟨e x.1, by rw [← map_pow, x.2, map_one]⟩,
       fun y => ⟨e.symm y.1, by rw [← map_pow, y.2, map_one]⟩,
       fun x => Subtype.ext (e.symm_apply_apply x.1),
       fun y => Subtype.ext (e.apply_symm_apply y.1)⟩
  have hs : s₁ = s₂ := by
    have := Nat.pow_right_injective hp.two_le htor
    omega
  have hcard : p ^ (c₁ + s₁) = p ^ (c₂ + s₂) := by
    have h := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_multiplicative,
      ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add] at h
    exact h
  have hcs : c₁ + s₁ = c₂ + s₂ := Nat.pow_right_injective hp.two_le hcard
  exact ⟨by omega, hs⟩

/-! ### Counting linearly independent extensions over `ZMod p` -/

private theorem card_linearIndependent_cons {p r : ℕ} [Fact p.Prime]
    {v₀ : Fin r → ZMod p} (hv₀ : v₀ ≠ 0) :
    ∀ s : ℕ, s < r →
      Nat.card {v : Fin s → (Fin r → ZMod p) // LinearIndependent (ZMod p) (Fin.cons v₀ v)} =
        ∏ j ∈ Finset.Icc 1 s, (p ^ r - p ^ j) := by
  intro s
  induction s with
  | zero =>
    intro _
    have hli0 : LinearIndependent (ZMod p) (Fin.cons v₀ (Fin.elim0 : Fin 0 → (Fin r → ZMod p))) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      have h0 : g 0 • v₀ = 0 := by simpa using hg
      exact (smul_eq_zero.mp h0).resolve_right hv₀
    have : Unique {v : Fin 0 → (Fin r → ZMod p) //
        LinearIndependent (ZMod p) (Fin.cons v₀ v)} :=
      ⟨⟨⟨Fin.elim0, hli0⟩⟩, fun x => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_unique]
    simp
  | succ s ih =>
    intro hs
    let V := Fin r → ZMod p
    have hcons_snoc : ∀ (v : Fin s → V) (x : V),
        Fin.cons (α := fun _ => V) v₀ (Fin.snoc (α := fun _ => V) v x) =
          Fin.snoc (α := fun _ => V) (Fin.cons (α := fun _ => V) v₀ v) x := by
      intro v x
      funext i
      refine Fin.cases ?_ ?_ i
      · change v₀ = Fin.snoc (α := fun _ => V) (Fin.cons (α := fun _ => V) v₀ v) x (Fin.castSucc 0)
        rw [Fin.snoc_castSucc]
        rfl
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · change Fin.snoc (α := fun _ => V) v x (Fin.last s) =
            Fin.snoc (α := fun _ => V) (Fin.cons (α := fun _ => V) v₀ v) x (Fin.last (s + 1))
          simp [Fin.snoc_last]
        · intro k
          change Fin.snoc (α := fun _ => V) v x (Fin.castSucc k) =
            Fin.snoc (α := fun _ => V) (Fin.cons (α := fun _ => V) v₀ v) x k.castSucc.succ
          rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          rfl
    let T := {v : Fin s → V // LinearIndependent (ZMod p) (Fin.cons (α := fun _ => V) v₀ v)}
    let e : {v : Fin (s + 1) → V // LinearIndependent (ZMod p) (Fin.cons (α := fun _ => V) v₀ v)} ≃
        Σ v : T, ((Submodule.span (ZMod p) (Set.range (Fin.cons (α := fun _ => V) v₀ v.1)) : Set V)ᶜ : Set V) :=
      { toFun := fun w =>
          have hsnoc : Fin.snoc (α := fun _ => V)
                (Fin.cons (α := fun _ => V) v₀ (Fin.init w.1)) (w.1 (Fin.last s)) =
              Fin.cons (α := fun _ => V) v₀ w.1 := by
            rw [← hcons_snoc, Fin.snoc_init_self]
          have hli : LinearIndependent (ZMod p)
              (Fin.snoc (α := fun _ => V)
                (Fin.cons (α := fun _ => V) v₀ (Fin.init w.1)) (w.1 (Fin.last s))) := by
            rw [hsnoc]
            exact w.2
          have hpair := linearIndependent_finSnoc.mp hli
          ⟨⟨Fin.init w.1, hpair.1⟩, ⟨w.1 (Fin.last s), hpair.2⟩⟩
        invFun := fun q =>
          ⟨Fin.snoc (α := fun _ => V) q.1.1 q.2.1, by
            rw [hcons_snoc]
            exact linearIndependent_finSnoc.mpr ⟨q.1.2, q.2.2⟩⟩
        left_inv := fun w => by
          apply Subtype.ext
          exact Fin.snoc_init_self w.1
        right_inv := fun ⟨⟨v, hv⟩, ⟨x, hx⟩⟩ => by
          refine Sigma.ext ?_ ?_
          · apply Subtype.ext
            exact Fin.init_snoc (α := fun _ => V) x v
          · refine (Subtype.heq_iff_coe_eq (fun _ => by simp [Fin.init_snoc])).mpr ?_
            simp [Fin.snoc_last] }
    classical
    let : Fintype T := Fintype.ofFinite T
    have hfib : ∀ v : T,
        Fintype.card ((Submodule.span (ZMod p) (Set.range (Fin.cons v₀ v.1)) : Set V)ᶜ : Set V) =
          p ^ r - p ^ (s + 1) := by
      intro v
      rw [Fintype.card_compl_set]
      have hcardV : Fintype.card V = p ^ r := by
        simp [V, ZMod.card]
      have hcardS : Fintype.card (Submodule.span (ZMod p) (Set.range (Fin.cons v₀ v.1))) =
          p ^ (s + 1) := by
        rw [Module.card_eq_pow_finrank (K := ZMod p), finrank_span_eq_card v.2]
        simp [ZMod.card]
      rw [hcardV]
      simpa [SetLike.coe_sort_coe] using congrArg (p ^ r - ·) hcardS
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      ih (by omega), Finset.prod_Icc_succ_top (by omega : 1 ≤ s + 1)]

/-! ### Central Elementary Abelian Embedding Bound -/

private theorem sum_card_orderOf_eq_pow {p n : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P) (hcard : Fintype.card P = p ^ n) :
    ∑ c ∈ Finset.Icc 1 n, Nat.card {u : P // orderOf u = p ^ c} = Fintype.card P - 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let S := (Finset.univ : Finset P).erase 1
  have hS_card : S.card = Fintype.card P - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ]
  rw [← hS_card]
  have hmap : ∀ u ∈ S, Nat.log p (orderOf u) ∈ Finset.Icc 1 n := by
    intro u hu
    have hu1 : u ≠ 1 := (Finset.mem_erase.mp hu).1
    obtain ⟨c, hc⟩ := IsPGroup.iff_orderOf.mp hP u
    have hc_pos : 1 ≤ c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      rw [hc0, pow_zero] at hc
      exact hu1 (orderOf_eq_one_iff.mp hc)
    have hc_le : c ≤ n := by
      have hdvd : orderOf u ∣ Fintype.card P := orderOf_dvd_card
      rw [hc, hcard] at hdvd
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    rw [hc, Nat.log_pow hp.one_lt, Finset.mem_Icc]
    exact ⟨hc_pos, hc_le⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl ?_
  intro c hc
  rw [Finset.mem_Icc] at hc
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_erase, and_true]
  constructor
  · intro hord
    refine ⟨?_, ?_⟩
    · intro h1
      rw [h1, orderOf_one] at hord
      have hgt : 1 < p ^ c := Nat.one_lt_pow (by omega) hp.one_lt
      omega
    · rw [hord, Nat.log_pow hp.one_lt]
  · rintro ⟨_, hlog⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hP u
    rw [hk, Nat.log_pow hp.one_lt] at hlog
    rw [hk, hlog]

open Classical in
theorem noncyclic_abelian_sum_ge_of_central_elemAb {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P)
    (E : Subgroup P) (hEZ : E ≤ Subgroup.center P)
    (hE : Nonempty ((Fin r → Multiplicative (ZMod p)) ≃* E)) :
    (Fintype.card P - 1) *
      (∑ s ∈ Finset.Icc 1 (r - 1), ∏ j ∈ Finset.Icc 1 s, (p ^ r - p ^ j)) ≤
    ∑ K ∈ Finset.univ.filter (fun K : Subgroup P => ¬ IsCyclic K ∧ IsMulCommutative K),
      Nat.card (MulAut K) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨eE⟩ := hE
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
  rw [Nat.card_eq_fintype_card] at hn
  let V := Fin r → ZMod p
  let emb : V → P := fun v => (eE (fun i => Multiplicative.ofAdd (v i)) : P)
  have hemb_inj : Function.Injective emb := by
    intro v₁ v₂ h
    have h1 := eE.injective (Subtype.ext h)
    funext i
    exact Multiplicative.ofAdd.injective (congrFun h1 i)
  have hemb_zero : emb 0 = 1 := by
    change (eE 1 : P) = 1
    simp
  have hemb_add : ∀ v₁ v₂ : V, emb (v₁ + v₂) = emb v₁ * emb v₂ := by
    intro v₁ v₂
    have h1 : (fun i => Multiplicative.ofAdd ((v₁ + v₂) i)) =
        (fun i => Multiplicative.ofAdd (v₁ i)) * (fun i => Multiplicative.ofAdd (v₂ i)) := by
      funext i; rfl
    change (eE _ : P) = (eE _ : P) * (eE _ : P)
    rw [h1, map_mul, Subgroup.coe_mul]
  have hemb_mem_center : ∀ v : V, emb v ∈ Subgroup.center P := fun v => hEZ (eE _).2
  have hemb_smul : ∀ (a : ZMod p) (v : V), emb (a • v) = (emb v) ^ a.val := by
    intro a v
    have hnsmul : ∀ m : ℕ, emb (m • v) = (emb v) ^ m := by
      intro m
      induction m with
      | zero => simp [hemb_zero]
      | succ m ihm => rw [succ_nsmul, hemb_add, ihm, pow_succ]
    have hcast : a • v = a.val • v := by
      funext i
      change a * v i = a.val • v i
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [hcast, hnsmul]
  let H : ℕ × ℕ → Type := fun q =>
    Multiplicative (ZMod (p ^ q.1)) × (Fin q.2 → Multiplicative (ZMod p))
  let idx : Finset (ℕ × ℕ) := Finset.Icc 1 n ×ˢ Finset.Icc 1 (r - 1)
  have : ∀ q : ℕ × ℕ, NeZero (p ^ q.1) := fun q => ⟨pow_ne_zero q.1 hp.ne_zero⟩
  have hsum_le : ∑ q ∈ idx, Nat.card {f : H q →* P // Function.Injective f} ≤
      ∑ K ∈ Finset.univ.filter (fun K : Subgroup P => ¬ IsCyclic K ∧ IsMulCommutative K),
        Nat.card (MulAut K) := by
    refine sum_subgroup_ge_sum_inj idx H
      (fun K : Subgroup P => ¬ IsCyclic K ∧ IsMulCommutative K) ?_ ?_
    · intro ⟨c, s⟩ hcs K ⟨e⟩
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hcs
      refine ⟨fun hcyc => not_isCyclic_zmod_pow_prod_pi hp hcs.1.1 hcs.2.1
        ((isCyclic_iff_of_mulEquiv e).mpr hcyc), ?_⟩
      refine ⟨⟨fun a b => ?_⟩⟩
      have hcomm : e.symm a * e.symm b = e.symm b * e.symm a := mul_comm _ _
      have := congrArg e hcomm
      simpa using this
    · intro ⟨c₁, s₁⟩ h₁ ⟨c₂, s₂⟩ h₂ hne ⟨e⟩
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h₁ h₂
      have ⟨hc, hs⟩ := zmod_pow_prod_pi_iso_eq hp h₁.1.1 h₂.1.1 e
      exact hne (Prod.ext hc hs)
  have hterm : ∀ q ∈ idx,
      Nat.card {u : P // orderOf u = p ^ q.1} * (∏ j ∈ Finset.Icc 1 q.2, (p ^ r - p ^ j)) ≤
        Nat.card {f : H q →* P // Function.Injective f} := by
    intro ⟨c, s⟩ hcs
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hcs
    have hc1 : 1 ≤ c := hcs.1.1
    have hsr : s < r := by omega
    let U := {u : P // orderOf u = p ^ c}
    let wOf : U → P := fun u => u.1 ^ (p ^ (c - 1))
    have hw_ord : ∀ u : U, orderOf (wOf u) = p := fun u =>
      orderOf_pow_prime_pred hp hc1 u.2
    let v0Of : U → V := fun u =>
      if h : ∃ v : V, emb v = wOf u then Classical.choose h
      else Pi.single ⟨0, by omega⟩ (1 : ZMod p)
    have hv0_ne : ∀ u : U, v0Of u ≠ 0 := by
      intro u
      dsimp only [v0Of]
      split_ifs with h
      · intro h0
        have heq : emb 0 = wOf u := h0 ▸ Classical.choose_spec h
        rw [hemb_zero] at heq
        have hord := hw_ord u
        rw [← heq, orderOf_one] at hord
        exact hp.ne_one hord.symm
      · intro h0
        have h1 : (Pi.single ⟨0, by omega⟩ (1 : ZMod p) : V) ⟨0, by omega⟩ = 0 :=
          congrFun h0 ⟨0, by omega⟩
        simp only [Pi.single_eq_same] at h1
        exact one_ne_zero h1
    have hv0_span : ∀ (u : U) (v : V), emb v ∈ Subgroup.zpowers (wOf u) →
        v ∈ Submodule.span (ZMod p) ({v0Of u} : Set V) := by
      intro u v hv
      obtain ⟨k, hk⟩ := hv
      change (wOf u) ^ k = emb v at hk
      have hwp : (wOf u) ^ p = 1 := by
        have h := pow_orderOf_eq_one (wOf u)
        rwa [hw_ord u] at h
      rw [zpow_eq_pow_zmod_val hwp k] at hk
      let k' : ZMod p := (k : ZMod p)
      dsimp only [v0Of]
      split_ifs with h
      · have hw_eq : emb (Classical.choose h) = wOf u := Classical.choose_spec h
        have hv_eq : emb v = emb (k' • Classical.choose h) := by
          rw [hemb_smul, hw_eq, hk]
        rw [hemb_inj hv_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · by_cases hk0 : k' = 0
        · have hkv : k'.val = 0 := by rw [hk0, ZMod.val_zero]
          change (wOf u) ^ k'.val = emb v at hk
          rw [hkv, pow_zero] at hk
          rw [hemb_inj (hk.symm.trans hemb_zero.symm)]
          exact Submodule.zero_mem _
        · exfalso
          apply h
          refine ⟨k'⁻¹ • v, ?_⟩
          change (wOf u) ^ k'.val = emb v at hk
          rw [hemb_smul, ← hk, ← pow_mul]
          have h1 : (k'⁻¹ * k' : ZMod p) = 1 := inv_mul_cancel₀ hk0
          have hmod : (k'⁻¹.val * k'.val) % p = 1 := by
            have := congrArg ZMod.val h1
            rw [ZMod.val_mul, ZMod.val_one] at this
            exact this
          have heq := one_add_mul_div_of_mod_eq_one hmod
          rw [mul_comm, heq, pow_add, pow_one, pow_mul, hwp, one_pow, mul_one]
    let Dom := Σ u : U, {v : Fin s → V // LinearIndependent (ZMod p) (Fin.cons (v0Of u) v)}
    let buildHom : Dom → {f : H (c, s) →* P // Function.Injective f} := fun ⟨u, ⟨v, hv⟩⟩ =>
      let f : H (c, s) →* P :=
        { toFun := fun g =>
            u.1 ^ (Multiplicative.toAdd g.1).val *
              emb (∑ i : Fin s, (Multiplicative.toAdd (g.2 i)) • v i)
          map_one' := by
            simp [ZMod.val_zero, hemb_zero]
          map_mul' := fun g₁ g₂ => by
            have hu_pow : u.1 ^ (p ^ c) = 1 := by
              have h := pow_orderOf_eq_one u.1
              rwa [u.2] at h
            have hx_mul : u.1 ^ (Multiplicative.toAdd (g₁.1 * g₂.1)).val =
                u.1 ^ (Multiplicative.toAdd g₁.1).val * u.1 ^ (Multiplicative.toAdd g₂.1).val := by
              change u.1 ^ ((Multiplicative.toAdd g₁.1 + Multiplicative.toAdd g₂.1).val) = _
              rw [ZMod.val_add]
              exact pow_add_mod_of_pow_eq_one hu_pow _ _
            have hy_mul : emb (∑ i : Fin s, (Multiplicative.toAdd ((g₁.2 * g₂.2) i)) • v i) =
                emb (∑ i : Fin s, (Multiplicative.toAdd (g₁.2 i)) • v i) *
                  emb (∑ i : Fin s, (Multiplicative.toAdd (g₂.2 i)) • v i) := by
              rw [← hemb_add, ← Finset.sum_add_distrib]
              congr 1
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [← add_smul]
              rfl
            have hcu : u.1 ^ (Multiplicative.toAdd g₂.1).val *
                emb (∑ i : Fin s, (Multiplicative.toAdd (g₁.2 i)) • v i) =
                emb (∑ i : Fin s, (Multiplicative.toAdd (g₁.2 i)) • v i) *
                u.1 ^ (Multiplicative.toAdd g₂.1).val :=
              Subgroup.mem_center_iff.mp (hemb_mem_center _) _
            change u.1 ^ (Multiplicative.toAdd (g₁.1 * g₂.1)).val *
                emb (∑ i : Fin s, (Multiplicative.toAdd ((g₁.2 * g₂.2) i)) • v i) = _
            rw [hx_mul, hy_mul]
            calc
              u.1 ^ (Multiplicative.toAdd g₁.1).val * u.1 ^ (Multiplicative.toAdd g₂.1).val *
                  (emb (∑ i : Fin s, (Multiplicative.toAdd (g₁.2 i)) • v i) *
                    emb (∑ i : Fin s, (Multiplicative.toAdd (g₂.2 i)) • v i))
                = u.1 ^ (Multiplicative.toAdd g₁.1).val *
                  (u.1 ^ (Multiplicative.toAdd g₂.1).val *
                    emb (∑ i : Fin s, (Multiplicative.toAdd (g₁.2 i)) • v i)) *
                  emb (∑ i : Fin s, (Multiplicative.toAdd (g₂.2 i)) • v i) := by group
              _ = u.1 ^ (Multiplicative.toAdd g₁.1).val *
                  (emb (∑ i : Fin s, (Multiplicative.toAdd (g₁.2 i)) • v i) *
                    u.1 ^ (Multiplicative.toAdd g₂.1).val) *
                  emb (∑ i : Fin s, (Multiplicative.toAdd (g₂.2 i)) • v i) := by rw [hcu]
              _ = _ := by group }
      have hfinj : Function.Injective f := by
        rw [injective_iff_map_eq_one']
        intro g
        constructor
        · intro hfg
          by_contra hg1
          have hpg : IsPGroup p (H (c, s)) := isPGroup_zmod_pow_prod_pi hp
          obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hpg g
          have hk1 : 1 ≤ k := by
            by_contra h0
            have hk0 : k = 0 := by omega
            rw [hk0, pow_zero] at hk
            exact hg1 (orderOf_eq_one_iff.mp hk)
          let g' : H (c, s) := g ^ (p ^ (k - 1))
          have hg'_ord : orderOf g' = p := orderOf_pow_prime_pred hp hk1 hk
          have hg'_ne : g' ≠ 1 := fun h => by
            rw [h, orderOf_one] at hg'_ord; exact hp.ne_one hg'_ord.symm
          have hg'_pow : g' ^ p = 1 := by
            have h := pow_orderOf_eq_one g'
            rwa [hg'_ord] at h
          have hfg' : f g' = 1 := by rw [map_pow, hfg, one_pow]
          have hx'_pow : g'.1 ^ p = 1 := congrArg Prod.fst hg'_pow
          have hx'_dvd : p ^ (c - 1) ∣ (Multiplicative.toAdd g'.1).val := by
            have hpow_eq : (p : ℕ) • Multiplicative.toAdd g'.1 = 0 := by
              simpa using congrArg Multiplicative.toAdd hx'_pow
            rw [nsmul_eq_mul] at hpow_eq
            have hval : ((p : ℕ) : ZMod (p ^ c)) * Multiplicative.toAdd g'.1 =
                ((p * (Multiplicative.toAdd g'.1).val : ℕ) : ZMod (p ^ c)) := by
              rw [Nat.cast_mul, ZMod.natCast_zmod_val]
            rw [hval, ZMod.natCast_eq_zero_iff] at hpow_eq
            have hmul_c : p ^ c = p * p ^ (c - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hc1]
            exact dvd_of_eq_mul_dvd hmul_c hpow_eq hp.pos
          let a := (Multiplicative.toAdd g'.1).val / p ^ (c - 1)
          have ha_mul : a * p ^ (c - 1) = (Multiplicative.toAdd g'.1).val :=
            Nat.div_mul_cancel hx'_dvd
          have ha_lt : a < p := by
            rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos (c - 1))]
            have hmul_c : p * p ^ (c - 1) = p ^ c := by
              rw [← pow_succ', Nat.sub_add_cancel hc1]
            rw [hmul_c]
            exact (Multiplicative.toAdd g'.1).val_lt
          have hux : u.1 ^ (Multiplicative.toAdd g'.1).val = (wOf u) ^ a := by
            rw [← ha_mul, mul_comm, pow_mul]
          have hfg'_eq : (wOf u) ^ a * emb (∑ i : Fin s, (Multiplicative.toAdd (g'.2 i)) • v i) = 1 := by
            simpa [f, hux] using hfg'
          have hmem_zpow : emb (∑ i : Fin s, (Multiplicative.toAdd (g'.2 i)) • v i) ∈
              Subgroup.zpowers (wOf u) := by
            refine ⟨-(a : ℤ), ?_⟩
            change (wOf u) ^ (-(a : ℤ)) = _
            rw [zpow_neg, zpow_natCast]
            exact eq_inv_of_mul_eq_one_left hfg'_eq
          have hspan := hv0_span u _ hmem_zpow
          rw [Submodule.mem_span_singleton] at hspan
          obtain ⟨t, ht⟩ := hspan
          have hlin : ∑ i : Fin (s + 1),
              (Fin.cons (-t) (fun j => Multiplicative.toAdd (g'.2 j)) : Fin (s + 1) → ZMod p) i •
                (Fin.cons (v0Of u) v : Fin (s + 1) → V) i = 0 := by
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, neg_smul, ht, neg_add_cancel]
          have hcoeff := Fintype.linearIndependent_iff.mp hv _ hlin
          have hy'_one : g'.2 = 1 := by
            funext j
            have hj := hcoeff j.succ
            simp only [Fin.cons_succ] at hj
            exact Multiplicative.toAdd.injective hj
          have hw_one : (wOf u) ^ a = 1 := by
            have hsum0 : (∑ i : Fin s, (Multiplicative.toAdd (g'.2 i)) • v i) = 0 := by
              refine Finset.sum_eq_zero ?_
              intro i _
              have hi := hcoeff i.succ
              simp only [Fin.cons_succ] at hi
              simp [hi]
            rw [hsum0, hemb_zero, mul_one] at hfg'_eq
            exact hfg'_eq
          have ha0 : a = 0 := by
            have hdvd : p ∣ a := by
              rw [← hw_ord u]
              exact orderOf_dvd_of_pow_eq_one hw_one
            rcases Nat.eq_zero_or_pos a with ha0' | hpos
            · exact ha0'
            · have := Nat.le_of_dvd hpos hdvd
              omega
          have hx'_one : g'.1 = 1 := by
            have hval0 : (Multiplicative.toAdd g'.1).val = 0 := by
              rw [← ha_mul, ha0, zero_mul]
            exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hval0)
          exact hg'_ne (Prod.ext hx'_one hy'_one)
        · intro h
          rw [h, map_one]
      ⟨f, hfinj⟩
    have hbuild_inj : Function.Injective buildHom := by
      intro ⟨u₁, ⟨v₁, hv₁⟩⟩ ⟨u₂, ⟨v₂, hv₂⟩⟩ h
      have hfun := congrArg (fun x => x.1) h
      have hu_eq : u₁ = u₂ := by
        apply Subtype.ext
        have h1 := congrArg (fun φ : H (c, s) →* P => φ (Multiplicative.ofAdd 1, 1)) hfun
        have hval1 : (1 : ZMod (p ^ c)).val = 1 := by
          have : Fact (1 < p ^ c) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
          exact ZMod.val_one (p ^ c)
        simpa [buildHom, hval1, hemb_zero] using h1
      subst hu_eq
      refine Sigma.ext rfl ?_
      apply heq_of_eq
      apply Subtype.ext
      funext i
      let ySingle : Fin s → Multiplicative (ZMod p) :=
        fun j => if j = i then Multiplicative.ofAdd 1 else 1
      have hi := congrArg (fun φ : H (c, s) →* P => φ (1, ySingle)) hfun
      have hsum_single : ∀ (v : Fin s → V),
          (∑ j : Fin s, (Multiplicative.toAdd (ySingle j)) • v j) = v i := by
        intro v
        rw [Finset.sum_eq_single i]
        · simp [ySingle]
        · intro j _ hji
          simp [ySingle, hji]
        · intro hi'
          exact absurd (Finset.mem_univ i) hi'
      have hemb_eq : emb (v₁ i) = emb (v₂ i) := by
        simpa [buildHom, ZMod.val_zero, hsum_single] using hi
      exact hemb_inj hemb_eq
    have : Finite (H (c, s) →* P) :=
      Finite.of_injective (fun f : H (c, s) →* P => (f : H (c, s) → P)) DFunLike.coe_injective
    have hcard_le := Nat.card_le_card_of_injective buildHom hbuild_inj
    have hcard_dom : Nat.card Dom =
        Nat.card U * ∏ j ∈ Finset.Icc 1 s, (p ^ r - p ^ j) := by
      let : Fintype U := Fintype.ofFinite U
      let : ∀ u : U, Fintype {v : Fin s → V // LinearIndependent (ZMod p) (Fin.cons (v0Of u) v)} :=
        fun _ => Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hfib_eq : ∀ u : U,
          Fintype.card {v : Fin s → V // LinearIndependent (ZMod p) (Fin.cons (v0Of u) v)} =
            ∏ j ∈ Finset.Icc 1 s, (p ^ r - p ^ j) := by
        intro u
        rw [← Nat.card_eq_fintype_card]
        exact card_linearIndependent_cons (hv₀ := hv0_ne u) s hsr
      simp_rw [hfib_eq]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    rw [← hcard_dom]
    exact hcard_le
  have hsum_terms : (Fintype.card P - 1) *
      (∑ s ∈ Finset.Icc 1 (r - 1), ∏ j ∈ Finset.Icc 1 s, (p ^ r - p ^ j)) ≤
      ∑ q ∈ idx, Nat.card {f : H q →* P // Function.Injective f} := by
    calc
      (Fintype.card P - 1) *
          (∑ s ∈ Finset.Icc 1 (r - 1), ∏ j ∈ Finset.Icc 1 s, (p ^ r - p ^ j))
        = (∑ c ∈ Finset.Icc 1 n, Nat.card {u : P // orderOf u = p ^ c}) *
          (∑ s ∈ Finset.Icc 1 (r - 1), ∏ j ∈ Finset.Icc 1 s, (p ^ r - p ^ j)) := by
        rw [sum_card_orderOf_eq_pow hp hP hn]
      _ = ∑ c ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 (r - 1),
          Nat.card {u : P // orderOf u = p ^ c} * (∏ j ∈ Finset.Icc 1 s, (p ^ r - p ^ j)) := by
        rw [Finset.sum_mul_sum]
      _ = ∑ q ∈ idx,
          Nat.card {u : P // orderOf u = p ^ q.1} * (∏ j ∈ Finset.Icc 1 q.2, (p ^ r - p ^ j)) := by
        rw [Finset.sum_product]
      _ ≤ ∑ q ∈ idx, Nat.card {f : H q →* P // Function.Injective f} :=
        Finset.sum_le_sum hterm
  exact hsum_terms.trans hsum_le

open Classical in
theorem noncyclic_abelian_sum_ge_of_central_rank_two {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P)
    (E : Subgroup P) (hEZ : E ≤ Subgroup.center P)
    (hE : Nonempty ((Multiplicative (ZMod p) × Multiplicative (ZMod p)) ≃* E)) :
    (p ^ 2 - p) * (Fintype.card P - 1) ≤
    ∑ K ∈ Finset.univ.filter (fun K : Subgroup P => ¬ IsCyclic K ∧ IsMulCommutative K),
      Nat.card (MulAut K) := by
  obtain ⟨e⟩ := hE
  let eFin2 : (Fin 2 → Multiplicative (ZMod p)) ≃*
      (Multiplicative (ZMod p) × Multiplicative (ZMod p)) :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun q i => if i = 0 then q.1 else q.2
      left_inv := fun f => by
        funext i
        fin_cases i <;> rfl
      right_inv := fun ⟨a, b⟩ => rfl
      map_mul' := fun _ _ => rfl }
  have h := noncyclic_abelian_sum_ge_of_central_elemAb (r := 2) hp le_rfl hP E hEZ
    ⟨eFin2.trans e⟩
  simpa [mul_comm] using h

theorem noncyclicGaussSum_ge_of_central_rank_two {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P)
    (E : Subgroup P) (hEZ : E ≤ Subgroup.center P)
    (hE : Nonempty ((Multiplicative (ZMod p) × Multiplicative (ZMod p)) ≃* E)) :
    (p ^ 2 - p) * (Fintype.card P - 1) ≤ noncyclicGaussSum P := by
  unfold noncyclicGaussSum
  open Classical in
  refine (noncyclic_abelian_sum_ge_of_central_rank_two hp hP E hEZ hE).trans ?_
  open Classical in
  refine Finset.sum_le_sum_of_subset ?_
  intro K hK
  rw [Finset.mem_filter] at hK ⊢
  exact ⟨Finset.mem_univ _, hK.2.1⟩

/-! ### Exact embedding count for `Z_{p^c} × Z_p` into any abelian `p`-group -/

private theorem card_inj_zmod_pow_mul_zmod {p c : ℕ} (hp : p.Prime) [NeZero p] (hc : 1 ≤ c)
    {P : Type*} [Group P] [Fintype P] (hcomm : IsMulCommutative P) :
    Nat.card {f : (Multiplicative (ZMod (p ^ c)) × Multiplicative (ZMod p)) →* P //
        Function.Injective f} =
      Nat.card {u : P // orderOf u = p ^ c} * (Nat.card {v : P // v ^ p = 1} - p) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ c) := ⟨pow_ne_zero c hp.ne_zero⟩
  let H := Multiplicative (ZMod (p ^ c)) × Multiplicative (ZMod p)
  let U := {u : P // orderOf u = p ^ c}
  let Dom := Σ u : U, {v : P // v ^ p = 1 ∧ v ∉ Subgroup.zpowers (u.1 ^ (p ^ (c - 1)))}
  have hval1_c : (1 : ZMod (p ^ c)).val = 1 := by
    have : Fact (1 < p ^ c) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
    exact ZMod.val_one (p ^ c)
  have hval1_p : (1 : ZMod p).val = 1 := ZMod.val_one p
  have hw_ord : ∀ u : U, orderOf (u.1 ^ (p ^ (c - 1))) = p := fun u =>
    orderOf_pow_prime_pred hp hc u.2
  have hmul_comm : ∀ a b : P, a * b = b * a := hcomm.is_comm.comm
  let e : Dom ≃ {f : H →* P // Function.Injective f} :=
    { toFun := fun ⟨u, ⟨v, hv_pow, hv_not⟩⟩ =>
        let f : H →* P :=
          { toFun := fun g =>
              u.1 ^ (Multiplicative.toAdd g.1).val * v ^ (Multiplicative.toAdd g.2).val
            map_one' := by simp [ZMod.val_zero]
            map_mul' := fun g₁ g₂ => by
              have hu_pow : u.1 ^ (p ^ c) = 1 := by
                have h := pow_orderOf_eq_one u.1
                rwa [u.2] at h
              have hx : u.1 ^ (Multiplicative.toAdd (g₁.1 * g₂.1)).val =
                  u.1 ^ (Multiplicative.toAdd g₁.1).val * u.1 ^ (Multiplicative.toAdd g₂.1).val := by
                change u.1 ^ ((Multiplicative.toAdd g₁.1 + Multiplicative.toAdd g₂.1).val) = _
                rw [ZMod.val_add]
                exact pow_add_mod_of_pow_eq_one hu_pow _ _
              have hy : v ^ (Multiplicative.toAdd (g₁.2 * g₂.2)).val =
                  v ^ (Multiplicative.toAdd g₁.2).val * v ^ (Multiplicative.toAdd g₂.2).val := by
                change v ^ ((Multiplicative.toAdd g₁.2 + Multiplicative.toAdd g₂.2).val) = _
                rw [ZMod.val_add]
                exact pow_add_mod_of_pow_eq_one hv_pow _ _
              change u.1 ^ (Multiplicative.toAdd (g₁.1 * g₂.1)).val *
                  v ^ (Multiplicative.toAdd (g₁.2 * g₂.2)).val = _
              rw [hx, hy]
              calc
                u.1 ^ (Multiplicative.toAdd g₁.1).val * u.1 ^ (Multiplicative.toAdd g₂.1).val *
                    (v ^ (Multiplicative.toAdd g₁.2).val * v ^ (Multiplicative.toAdd g₂.2).val)
                  = u.1 ^ (Multiplicative.toAdd g₁.1).val *
                    (u.1 ^ (Multiplicative.toAdd g₂.1).val * v ^ (Multiplicative.toAdd g₁.2).val) *
                    v ^ (Multiplicative.toAdd g₂.2).val := by group
                _ = u.1 ^ (Multiplicative.toAdd g₁.1).val *
                    (v ^ (Multiplicative.toAdd g₁.2).val * u.1 ^ (Multiplicative.toAdd g₂.1).val) *
                    v ^ (Multiplicative.toAdd g₂.2).val := by
                  rw [hmul_comm (u.1 ^ (Multiplicative.toAdd g₂.1).val)]
                _ = _ := by group }
        have hfinj : Function.Injective f := by
          rw [injective_iff_map_eq_one']
          intro g
          constructor
          · intro hfg
            by_contra hg1
            have hHpg : IsPGroup p H := by
              refine IsPGroup.of_card (n := c + 1) ?_
              rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_multiplicative,
                Fintype.card_multiplicative, ZMod.card, ZMod.card, pow_succ]
            obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hHpg g
            have hk1 : 1 ≤ k := by
              by_contra h0
              have hk0 : k = 0 := by omega
              rw [hk0, pow_zero] at hk
              exact hg1 (orderOf_eq_one_iff.mp hk)
            let g' : H := g ^ (p ^ (k - 1))
            have hg'_ord : orderOf g' = p := orderOf_pow_prime_pred hp hk1 hk
            have hg'_ne : g' ≠ 1 := fun h => by
              rw [h, orderOf_one] at hg'_ord; exact hp.ne_one hg'_ord.symm
            have hg'_pow : g' ^ p = 1 := by
              have h := pow_orderOf_eq_one g'
              rwa [hg'_ord] at h
            have hfg' : f g' = 1 := by rw [map_pow, hfg, one_pow]
            have hx'_dvd : p ^ (c - 1) ∣ (Multiplicative.toAdd g'.1).val := by
              have hx'_pow : g'.1 ^ p = 1 := congrArg Prod.fst hg'_pow
              have hpow_eq : (p : ℕ) • Multiplicative.toAdd g'.1 = 0 := by
                simpa using congrArg Multiplicative.toAdd hx'_pow
              rw [nsmul_eq_mul] at hpow_eq
              have hval : ((p : ℕ) : ZMod (p ^ c)) * Multiplicative.toAdd g'.1 =
                  ((p * (Multiplicative.toAdd g'.1).val : ℕ) : ZMod (p ^ c)) := by
                rw [Nat.cast_mul, ZMod.natCast_zmod_val]
              rw [hval, ZMod.natCast_eq_zero_iff] at hpow_eq
              have hmul_c : p ^ c = p * p ^ (c - 1) := by rw [← pow_succ', Nat.sub_add_cancel hc]
              exact dvd_of_eq_mul_dvd hmul_c hpow_eq hp.pos
            let a := (Multiplicative.toAdd g'.1).val / p ^ (c - 1)
            have ha_mul : a * p ^ (c - 1) = (Multiplicative.toAdd g'.1).val :=
              Nat.div_mul_cancel hx'_dvd
            have ha_lt : a < p := by
              rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos (c - 1))]
              have hmul_c : p * p ^ (c - 1) = p ^ c := by rw [← pow_succ', Nat.sub_add_cancel hc]
              rw [hmul_c]
              exact (Multiplicative.toAdd g'.1).val_lt
            let b := (Multiplicative.toAdd g'.2).val
            have hb_lt : b < p := (Multiplicative.toAdd g'.2).val_lt
            have heq : (u.1 ^ (p ^ (c - 1))) ^ a * v ^ b = 1 := by
              have hux : u.1 ^ (Multiplicative.toAdd g'.1).val = (u.1 ^ (p ^ (c - 1))) ^ a := by
                rw [← ha_mul, mul_comm, pow_mul]
              simpa [f, hux, b] using hfg'
            rcases Nat.eq_zero_or_pos b with hb0 | hbpos
            · rw [hb0, pow_zero, mul_one] at heq
              have ha0 : a = 0 := by
                have hdvd : p ∣ a := by
                  rw [← hw_ord u]
                  exact orderOf_dvd_of_pow_eq_one heq
                rcases Nat.eq_zero_or_pos a with ha0' | hapos
                · exact ha0'
                · have := Nat.le_of_dvd hapos hdvd
                  omega
              have hx1 : g'.1 = 1 :=
                Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp (by rw [← ha_mul, ha0, zero_mul]))
              have hy1 : g'.2 = 1 :=
                Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hb0)
              exact hg'_ne (Prod.ext hx1 hy1)
            · exfalso
              apply hv_not
              have hvb : v ^ b = (u.1 ^ (p ^ (c - 1))) ^ (-(a : ℤ)) := by
                rw [zpow_neg, zpow_natCast]
                exact (eq_inv_of_mul_eq_one_left heq).symm
              have hb_ne : (b : ZMod p) ≠ 0 := by
                intro h0
                have := (ZMod.natCast_eq_zero_iff b p).mp h0
                have := Nat.le_of_dvd hbpos this
                omega
              let t := ((b : ZMod p)⁻¹).val
              have ht_mod : (t * b) % p = 1 := by
                have h1 : ((b : ZMod p)⁻¹ * (b : ZMod p)) = 1 := inv_mul_cancel₀ hb_ne
                have hv1 := congrArg ZMod.val h1
                rw [ZMod.val_mul, ZMod.val_natCast_of_lt hb_lt, ZMod.val_one] at hv1
                exact hv1
              have hv_eq : v = (v ^ b) ^ t := by
                rw [← pow_mul, mul_comm]
                have htb := one_add_mul_div_of_mod_eq_one ht_mod
                rw [htb, pow_add, pow_one, pow_mul, hv_pow, one_pow, mul_one]
              refine ⟨-(a : ℤ) * (t : ℤ), ?_⟩
              change (u.1 ^ (p ^ (c - 1))) ^ (-(a : ℤ) * (t : ℤ)) = v
              rw [zpow_mul, zpow_natCast, ← hvb, ← hv_eq]
          · intro h; rw [h, map_one]
        ⟨f, hfinj⟩
      invFun := fun f =>
        let u0 := f.1 (Multiplicative.ofAdd 1, 1)
        let v0 := f.1 (1, Multiplicative.ofAdd 1)
        have hu0 : orderOf u0 = p ^ c := by
          rw [orderOf_injective f.1 f.2]
          rw [Prod.orderOf_mk, orderOf_ofAdd_one_zmod (pow_pos hp.pos c), orderOf_one,
            Nat.lcm_one_right]
        have hv0_pow : v0 ^ p = 1 := by
          rw [← map_pow]
          have h1 : ((1 : Multiplicative (ZMod (p ^ c))),
              Multiplicative.ofAdd (1 : ZMod p)) ^ p = 1 :=
            Prod.ext (one_pow p) (mul_zmod_pow_card _)
          rw [h1, map_one]
        have hv0_not : v0 ∉ Subgroup.zpowers (u0 ^ (p ^ (c - 1))) := by
          rintro ⟨k, hk⟩
          change (u0 ^ (p ^ (c - 1))) ^ k = v0 at hk
          have hw_pow : (u0 ^ (p ^ (c - 1))) ^ p = 1 := by
            have h := pow_orderOf_eq_one u0
            rw [hu0] at h
            rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hc, h]
          rw [zpow_eq_pow_zmod_val hw_pow k, ← pow_mul] at hk
          let k' : ZMod p := (k : ZMod p)
          have hfeq : f.1 (Multiplicative.ofAdd ((p ^ (c - 1) * k'.val : ℕ) : ZMod (p ^ c)), 1) =
              f.1 (1, Multiplicative.ofAdd 1) := by
            have hlhs : (Multiplicative.ofAdd ((p ^ (c - 1) * k'.val : ℕ) : ZMod (p ^ c)),
                (1 : Multiplicative (ZMod p))) =
                ((Multiplicative.ofAdd (1 : ZMod (p ^ c)), (1 : Multiplicative (ZMod p))) : H) ^
                  (p ^ (c - 1) * k'.val) := by
              apply Prod.ext
              · apply Multiplicative.toAdd.injective
                simp [nsmul_eq_mul]
              · simp
            rw [hlhs, map_pow]
            exact hk
          have h2 := congrArg (fun q : H => Multiplicative.toAdd q.2) (f.2 hfeq)
          exact zero_ne_one h2
        ⟨⟨u0, hu0⟩, ⟨v0, hv0_pow, hv0_not⟩⟩
      left_inv := fun ⟨u, ⟨v, hv_pow, hv_not⟩⟩ => by
        refine Sigma.ext ?_ ?_
        · apply Subtype.ext
          simp [hval1_c, ZMod.val_zero]
        · refine (Subtype.heq_iff_coe_eq (fun _ => by simp [hval1_c, ZMod.val_zero])).mpr ?_
          simp [hval1_p, ZMod.val_zero]
      right_inv := fun f => by
        apply Subtype.ext
        ext ⟨x, y⟩
        have hdecomp : (x, y) =
            ((Multiplicative.ofAdd (1 : ZMod (p ^ c)), (1 : Multiplicative (ZMod p))) : H) ^
              (Multiplicative.toAdd x).val *
            (((1 : Multiplicative (ZMod (p ^ c))), Multiplicative.ofAdd (1 : ZMod p)) : H) ^
              (Multiplicative.toAdd y).val := by
          apply Prod.ext
          · apply Multiplicative.toAdd.injective
            simp [nsmul_eq_mul]
          · apply Multiplicative.toAdd.injective
            simp [nsmul_eq_mul]
        conv_rhs => rw [hdecomp, map_mul, map_pow, map_pow]
        rfl }
  let : Fintype U := Fintype.ofFinite U
  let : ∀ u : U, Fintype {v : P // v ^ p = 1 ∧ v ∉ Subgroup.zpowers (u.1 ^ (p ^ (c - 1)))} :=
    fun _ => Fintype.ofFinite _
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ u : U,
      Fintype.card {v : P // v ^ p = 1 ∧ v ∉ Subgroup.zpowers (u.1 ^ (p ^ (c - 1)))} =
        Nat.card {v : P // v ^ p = 1} - p := by
    intro u
    let S := Finset.univ.filter (fun v : P => v ^ p = 1)
    let T := Finset.univ.filter (fun v : P => v ∈ Subgroup.zpowers (u.1 ^ (p ^ (c - 1))))
    have hT_sub : T ⊆ S := by
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨k, rfl⟩ := hv.2
      change ((u.1 ^ (p ^ (c - 1))) ^ k) ^ p = 1
      have hw_pow : (u.1 ^ (p ^ (c - 1))) ^ p = 1 := by
        have h := pow_orderOf_eq_one u.1
        rw [u.2] at h
        rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hc, h]
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hw_pow, one_zpow]
    have hS_card : S.card = Nat.card {v : P // v ^ p = 1} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hT_card : T.card = p := by
      have : Fintype (Subgroup.zpowers (u.1 ^ (p ^ (c - 1)))) := Fintype.ofFinite _
      rw [← hw_ord u, ← Nat.card_zpowers, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hdiff : Fintype.card {v : P // v ^ p = 1 ∧ v ∉ Subgroup.zpowers (u.1 ^ (p ^ (c - 1)))} =
        (S \ T).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext v
      simp [S, T]
    rw [hdiff, Finset.card_sdiff_of_subset hT_sub, hS_card, hT_card]
  simp_rw [hfib]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

/-! ### Exact formula for `Z_{p^k} × Z_p` -/

theorem noncyclicGaussSum_zmod_pow_mul_zmod {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    noncyclicGaussSum (Multiplicative (ZMod (p ^ k)) × Multiplicative (ZMod p)) =
      (p ^ (k + 1) - 1) * (p ^ 2 - p) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let G := Multiplicative (ZMod (p ^ k)) × Multiplicative (ZMod p)
  have hGpg : IsPGroup p G := by
    refine IsPGroup.of_card (n := k + 1) ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_multiplicative,
      Fintype.card_multiplicative, ZMod.card, ZMod.card, pow_succ]
  have hGcard : Fintype.card G = p ^ (k + 1) := by
    simp [G, ZMod.card, pow_succ]
  have hGcomm : IsMulCommutative G := inferInstance
  let H : ℕ → Type := fun c => Multiplicative (ZMod (p ^ c)) × Multiplicative (ZMod p)
  have : ∀ c, NeZero (p ^ c) := fun c => ⟨pow_ne_zero c hp.ne_zero⟩
  open Classical in
  let S : ℕ → Finset (Subgroup G) :=
    fun c => Finset.univ.filter (fun K : Subgroup G => Nonempty (H c ≃* K))
  have hdisj : ((Finset.Icc 1 k : Finset ℕ) : Set ℕ).PairwiseDisjoint S := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hc₁ hc₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro K hK₁ hK₂
    simp only [S, Finset.mem_filter] at hK₁ hK₂
    obtain ⟨e₁⟩ := hK₁.2
    obtain ⟨e₂⟩ := hK₂.2
    have hcard : p ^ (c₁ + 1) = p ^ (c₂ + 1) := by
      have h := Fintype.card_congr (e₁.trans e₂.symm).toEquiv
      simp only [H, Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, ← pow_succ] at h
      exact h
    have := Nat.pow_right_injective hp.two_le hcard
    exact hne (by omega)
  have hunion : (Finset.Icc 1 k).biUnion S =
      open Classical in Finset.univ.filter (fun K : Subgroup G => ¬ IsCyclic K) := by
    ext K
    rw [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨c, hc, hKc⟩
      rw [Finset.mem_Icc] at hc
      simp only [S, Finset.mem_filter] at hKc
      obtain ⟨e⟩ := hKc.2
      refine ⟨Finset.mem_univ _, fun hcyc => ?_⟩
      let e1 : (Multiplicative (ZMod (p ^ c)) × (Fin 1 → Multiplicative (ZMod p))) ≃* H c :=
        { toFun := fun q => (q.1, q.2 0)
          invFun := fun q => (q.1, fun _ => q.2)
          left_inv := fun ⟨a, f⟩ => Prod.ext rfl (funext fun i => by fin_cases i; rfl)
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      exact not_isCyclic_zmod_pow_prod_pi hp hc.1 le_rfl
        ((isCyclic_iff_of_mulEquiv (e1.trans e)).mpr hcyc)
    · rintro ⟨_, hKnc⟩
      let K₂ : Subgroup (Multiplicative (ZMod p)) :=
        K.comap (MonoidHom.inr (Multiplicative (ZMod (p ^ k))) (Multiplicative (ZMod p)))
      have hdvd2 : Nat.card K₂ ∣ p := by
        have := Subgroup.card_subgroup_dvd_card K₂
        simpa [Nat.card_eq_fintype_card, ZMod.card] using this
      have hK2_top : K₂ = ⊤ := by
        rcases hp.eq_one_or_self_of_dvd _ hdvd2 with h1 | hp2
        · exfalso
          apply hKnc
          let fstK : K →* Multiplicative (ZMod (p ^ k)) :=
            (MonoidHom.fst _ _).comp K.subtype
          have hfst_inj : Function.Injective fstK := by
            rw [injective_iff_map_eq_one']
            intro ⟨⟨x, y⟩, hxy⟩
            constructor
            · intro hx
              have hx1 : x = 1 := hx
              have hyK2 : y ∈ K₂ := by
                change ((1 : Multiplicative (ZMod (p ^ k))), y) ∈ K
                exact hx1 ▸ hxy
              have : Subsingleton K₂ := (Nat.card_eq_one_iff_unique.mp h1).1
              have hy1 : y = 1 := congrArg Subtype.val (Subsingleton.elim (⟨y, hyK2⟩ : K₂) 1)
              exact Subtype.ext (Prod.ext hx1 hy1)
            · intro h; rw [h, map_one]
          have : IsCyclic fstK.range := inferInstance
          exact (isCyclic_iff_of_mulEquiv (MonoidHom.ofInjective hfst_inj)).mpr inferInstance
        · refine Subgroup.eq_of_le_of_card_ge le_top ?_
          rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
          exact hp2.ge
      let K₁ : Subgroup (Multiplicative (ZMod (p ^ k))) :=
        K.map (MonoidHom.fst (Multiplicative (ZMod (p ^ k))) (Multiplicative (ZMod p)))
      have hK_eq : K = K₁.prod ⊤ := by
        ext ⟨x, y⟩
        constructor
        · intro hxy
          exact ⟨⟨(x, y), hxy, rfl⟩, trivial⟩
        · rintro ⟨⟨⟨x', y'⟩, hmem, rfl⟩, _⟩
          have hy' : ((1 : Multiplicative (ZMod (p ^ k))), y'⁻¹) ∈ K := by
            have : y'⁻¹ ∈ K₂ := by rw [hK2_top]; trivial
            exact this
          have hy : ((1 : Multiplicative (ZMod (p ^ k))), y) ∈ K := by
            have : y ∈ K₂ := by rw [hK2_top]; trivial
            exact this
          have hx1 : (x', (1 : Multiplicative (ZMod p))) ∈ K := by
            have hmul := K.mul_mem hmem hy'
            have heq : (x', y') * (1, y'⁻¹) = (x', (1 : Multiplicative (ZMod p))) := by
              apply Prod.ext <;> simp
            rwa [heq] at hmul
          have hmul := K.mul_mem hx1 hy
          have heq : (x', (1 : Multiplicative (ZMod p))) * (1, y) = (x', y) := by
            apply Prod.ext <;> simp
          rwa [heq] at hmul
      have hK1_dvd : Nat.card K₁ ∣ p ^ k := by
        have := Subgroup.card_subgroup_dvd_card K₁
        simpa [Nat.card_eq_fintype_card, ZMod.card] using this
      obtain ⟨c, hck, hK1_card⟩ := (Nat.dvd_prime_pow hp).mp hK1_dvd
      have hc1 : 1 ≤ c := by
        by_contra h0
        have hc0 : c = 0 := by omega
        rw [hc0, pow_zero] at hK1_card
        have : Subsingleton K₁ := (Nat.card_eq_one_iff_unique.mp hK1_card).1
        have heq : K ≃* Multiplicative (ZMod p) :=
          (MulEquiv.subgroupCongr hK_eq).trans
            ((Subgroup.prodEquiv K₁ ⊤).trans
              ({ toFun := fun q => q.2.1
                 invFun := fun y => (1, ⟨y, trivial⟩)
                 left_inv := fun ⟨a, b⟩ => Prod.ext (Subsingleton.elim 1 a) rfl
                 right_inv := fun _ => rfl
                 map_mul' := fun _ _ => rfl }))
        exact hKnc ((isCyclic_iff_of_mulEquiv heq).mpr inferInstance)
      refine ⟨c, Finset.mem_Icc.mpr ⟨hc1, hck⟩, ?_⟩
      simp only [S, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hK1_cyc : IsCyclic K₁ := inferInstance
      let eK1 : Multiplicative (ZMod (p ^ c)) ≃* K₁ :=
        hK1_card ▸ zmodCyclicMulEquiv hK1_cyc
      exact ⟨(MulEquiv.prodCongr eK1 (Subgroup.topEquiv (G := Multiplicative (ZMod p))).symm).trans
        ((Subgroup.prodEquiv K₁ ⊤).symm.trans (MulEquiv.subgroupCongr hK_eq.symm))⟩
  unfold noncyclicGaussSum
  rw [← hunion, Finset.sum_biUnion hdisj]
  have hterm : ∀ c ∈ Finset.Icc 1 k,
      ∑ K ∈ S c, Nat.card (MulAut K) =
        Nat.card {u : G // orderOf u = p ^ c} * (p ^ 2 - p) := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    dsimp only [S]
    rw [sum_card_mulAut_iso_eq_card_inj, card_inj_zmod_pow_mul_zmod hp hc.1 hGcomm]
    congr 1
    have htorG : Nat.card {v : G // v ^ p = 1} = p ^ 2 := by
      let e1 : G ≃* (Multiplicative (ZMod (p ^ k)) × (Fin 1 → Multiplicative (ZMod p))) :=
        { toFun := fun q => (q.1, fun _ => q.2)
          invFun := fun q => (q.1, q.2 0)
          left_inv := fun _ => rfl
          right_inv := fun ⟨a, f⟩ => Prod.ext rfl (funext fun i => by fin_cases i; rfl)
          map_mul' := fun _ _ => rfl }
      have hcard := card_pow_p_eq_one_zmod_pow_prod_pi (p := p) (c := k) (s := 1) hp hk
      rw [← hcard]
      exact Nat.card_congr
        ⟨fun v => ⟨e1 v.1, by rw [← map_pow, v.2, map_one]⟩,
         fun w => ⟨e1.symm w.1, by rw [← map_pow, w.2, map_one]⟩,
         fun v => Subtype.ext (e1.symm_apply_apply v.1),
         fun w => Subtype.ext (e1.apply_symm_apply w.1)⟩
    rw [htorG]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hsum_ord : ∑ c ∈ Finset.Icc 1 k, Nat.card {u : G // orderOf u = p ^ c} =
      p ^ (k + 1) - 1 := by
    have hfull := sum_card_orderOf_eq_pow hp hGpg hGcard
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)] at hfull
    have hzero : Nat.card {u : G // orderOf u = p ^ (k + 1)} = 0 := by
      rw [Nat.card_eq_zero]
      left
      refine ⟨fun ⟨u, hu⟩ => ?_⟩
      have hupow : u ^ (p ^ k) = 1 := by
        have h2 : ∀ y : Multiplicative (ZMod p), y ^ (p ^ k) = 1 := by
          intro y
          obtain ⟨q, hq⟩ := dvd_pow_self p (by omega : k ≠ 0)
          rw [hq, pow_mul, mul_zmod_pow_card y, one_pow]
        exact Prod.ext (mul_zmod_pow_card u.1) (h2 u.2)
      have hdvd := orderOf_dvd_of_pow_eq_one hupow
      rw [hu] at hdvd
      have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
      omega
    rw [hzero, add_zero, hGcard] at hfull
    exact hfull
  rw [hsum_ord]

theorem gaussFun_zmod_pow_mul_zmod {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    gaussFun (Multiplicative (ZMod (p ^ k)) × Multiplicative (ZMod p)) =
      ((p : ℚ) ^ 2 - p + 1) - ((p : ℚ) - 1) / (p : ℚ) ^ k := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [gaussFun_eq_one_add, noncyclicGaussSum_zmod_pow_mul_zmod hk]
  have hcard : Fintype.card (Multiplicative (ZMod (p ^ k)) × Multiplicative (ZMod p)) =
      p ^ (k + 1) := by
    simp [ZMod.card, pow_succ]
  rw [hcard]
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
  have h1_le : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
  have hp_le : p ≤ p ^ 2 := by nlinarith [hp.two_le]
  rw [Nat.cast_mul, Nat.cast_sub h1_le, Nat.cast_sub hp_le]
  push_cast
  field_simp [hp_ne]
  ring

theorem gaussFun_two_pow_mul_two {k : ℕ} (hk : 1 ≤ k) :
    gaussFun (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)) =
      3 - 1 / (2 : ℚ) ^ k := by
  have h := gaussFun_zmod_pow_mul_zmod (p := 2) hk
  norm_num [one_div] at h ⊢
  exact h

/-! ### Universal abelian `p`-group bound and classification below `7 / 2` -/

theorem abelian_pgroup_noncyclicGaussSum_ge {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P) (hcomm : IsMulCommutative P) :
    (Fintype.card P - 1) * (Nat.card {v : P // v ^ p = 1} - p) ≤ noncyclicGaussSum P := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
  rw [Nat.card_eq_fintype_card] at hn
  let H : ℕ → Type := fun c => Multiplicative (ZMod (p ^ c)) × Multiplicative (ZMod p)
  have : ∀ c, NeZero (p ^ c) := fun c => ⟨pow_ne_zero c hp.ne_zero⟩
  have hsum_le : ∑ c ∈ Finset.Icc 1 n, Nat.card {f : H c →* P // Function.Injective f} ≤
      noncyclicGaussSum P := by
    refine noncyclicGaussSum_ge_sum_inj (Finset.Icc 1 n) H ?_ ?_
    · intro c hc hcyc
      rw [Finset.mem_Icc] at hc
      let e1 : (Multiplicative (ZMod (p ^ c)) × (Fin 1 → Multiplicative (ZMod p))) ≃* H c :=
        { toFun := fun q => (q.1, q.2 0)
          invFun := fun q => (q.1, fun _ => q.2)
          left_inv := fun ⟨a, f⟩ => Prod.ext rfl (funext fun i => by fin_cases i; rfl)
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      exact not_isCyclic_zmod_pow_prod_pi hp hc.1 le_rfl ((isCyclic_iff_of_mulEquiv e1).mpr hcyc)
    · intro c₁ _ c₂ _ hne ⟨e⟩
      have hcard : p ^ (c₁ + 1) = p ^ (c₂ + 1) := by
        have h := Fintype.card_congr e.toEquiv
        simp only [H, Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, ← pow_succ] at h
        exact h
      have := Nat.pow_right_injective hp.two_le hcard
      exact hne (by omega)
  have hterm : ∀ c ∈ Finset.Icc 1 n,
      Nat.card {f : H c →* P // Function.Injective f} =
        Nat.card {u : P // orderOf u = p ^ c} * (Nat.card {v : P // v ^ p = 1} - p) := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    exact card_inj_zmod_pow_mul_zmod hp hc.1 hcomm
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_card_orderOf_eq_pow hp hP hn] at hsum_le
  exact hsum_le

/-- Embedding count of `Z_{2^c} × Z_4` into `Z_{2^a} × Z_{2^b}` for `2 ≤ c ≤ a` and `2 ≤ b ≤ a`. -/
private theorem card_inj_zmod_two_pow_mul_four {a b c : ℕ} (hb : 2 ≤ b) (hba : b ≤ a)
    (hc2 : 2 ≤ c) :
    Nat.card {f : (Multiplicative (ZMod (2 ^ c)) × Multiplicative (ZMod 4)) →*
        (Multiplicative (ZMod (2 ^ a)) × Multiplicative (ZMod (2 ^ b))) // Function.Injective f} =
      Nat.card {u : Multiplicative (ZMod (2 ^ a)) × Multiplicative (ZMod (2 ^ b)) //
        orderOf u = 2 ^ c} * 8 := by
  classical
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a (by decide)⟩
  have : NeZero (2 ^ b) := ⟨pow_ne_zero b (by decide)⟩
  have : NeZero (2 ^ c) := ⟨pow_ne_zero c (by decide)⟩
  let G := Multiplicative (ZMod (2 ^ a)) × Multiplicative (ZMod (2 ^ b))
  let H := Multiplicative (ZMod (2 ^ c)) × Multiplicative (ZMod 4)
  let U := {u : G // orderOf u = 2 ^ c}
  let Dom := Σ u : U, {v : G // v ^ 4 = 1 ∧ v ^ 2 ∉ Subgroup.zpowers (u.1 ^ (2 ^ (c - 1)))}
  have hw_ord : ∀ u : U, orderOf (u.1 ^ (2 ^ (c - 1))) = 2 := fun u =>
    orderOf_pow_prime_pred Nat.prime_two (by omega) u.2
  have hval1_c : (1 : ZMod (2 ^ c)).val = 1 := by
    have : Fact (1 < 2 ^ c) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
    exact ZMod.val_one (2 ^ c)
  have hval1_4 : (1 : ZMod 4).val = 1 := rfl
  let e : Dom ≃ {f : H →* G // Function.Injective f} :=
    { toFun := fun ⟨u, ⟨v, hv4, hv_not⟩⟩ =>
        let f : H →* G :=
          { toFun := fun g =>
              u.1 ^ (Multiplicative.toAdd g.1).val * v ^ (Multiplicative.toAdd g.2).val
            map_one' := by simp [ZMod.val_zero]
            map_mul' := fun g₁ g₂ => by
              have hu_pow : u.1 ^ (2 ^ c) = 1 := by
                have h := pow_orderOf_eq_one u.1
                rwa [u.2] at h
              have hx : u.1 ^ (Multiplicative.toAdd (g₁.1 * g₂.1)).val =
                  u.1 ^ (Multiplicative.toAdd g₁.1).val * u.1 ^ (Multiplicative.toAdd g₂.1).val := by
                change u.1 ^ ((Multiplicative.toAdd g₁.1 + Multiplicative.toAdd g₂.1).val) = _
                rw [ZMod.val_add]
                exact pow_add_mod_of_pow_eq_one hu_pow _ _
              have hy : v ^ (Multiplicative.toAdd (g₁.2 * g₂.2)).val =
                  v ^ (Multiplicative.toAdd g₁.2).val * v ^ (Multiplicative.toAdd g₂.2).val := by
                change v ^ ((Multiplicative.toAdd g₁.2 + Multiplicative.toAdd g₂.2).val) = _
                rw [ZMod.val_add]
                exact pow_add_mod_of_pow_eq_one hv4 _ _
              change u.1 ^ (Multiplicative.toAdd (g₁.1 * g₂.1)).val *
                  v ^ (Multiplicative.toAdd (g₁.2 * g₂.2)).val = _
              rw [hx, hy]
              ac_rfl }
        have hfinj : Function.Injective f := by
          rw [injective_iff_map_eq_one']
          intro g
          constructor
          · intro hfg
            by_contra hg1
            have hHpg : IsPGroup 2 H := by
              refine IsPGroup.of_card (n := c + 2) ?_
              rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_multiplicative,
                Fintype.card_multiplicative, ZMod.card, ZMod.card, pow_add]
              norm_num
            obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hHpg g
            have hk1 : 1 ≤ k := by
              by_contra h0
              have hk0 : k = 0 := by omega
              rw [hk0, pow_zero] at hk
              exact hg1 (orderOf_eq_one_iff.mp hk)
            let g' : H := g ^ (2 ^ (k - 1))
            have hg'_ord : orderOf g' = 2 := orderOf_pow_prime_pred Nat.prime_two hk1 hk
            have hg'_ne : g' ≠ 1 := fun h => by
              rw [h, orderOf_one] at hg'_ord; omega
            have hg'_pow : g' ^ 2 = 1 := by
              have h := pow_orderOf_eq_one g'
              rwa [hg'_ord] at h
            have hfg' : f g' = 1 := by rw [map_pow, hfg, one_pow]
            have hx'_dvd : 2 ^ (c - 1) ∣ (Multiplicative.toAdd g'.1).val := by
              have hx'_pow : g'.1 ^ 2 = 1 := congrArg Prod.fst hg'_pow
              have hpow_eq : (2 : ℕ) • Multiplicative.toAdd g'.1 = 0 := by
                simpa using congrArg Multiplicative.toAdd hx'_pow
              rw [nsmul_eq_mul] at hpow_eq
              have hval : ((2 : ℕ) : ZMod (2 ^ c)) * Multiplicative.toAdd g'.1 =
                  ((2 * (Multiplicative.toAdd g'.1).val : ℕ) : ZMod (2 ^ c)) := by
                rw [Nat.cast_mul, ZMod.natCast_zmod_val]
              rw [hval, ZMod.natCast_eq_zero_iff] at hpow_eq
              have hmul_c : 2 ^ c = 2 * 2 ^ (c - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel (by omega)]
              exact dvd_of_eq_mul_dvd hmul_c hpow_eq (by decide)
            have hy'_cases : (Multiplicative.toAdd g'.2).val = 0 ∨
                (Multiplicative.toAdd g'.2).val = 2 := by
              have hy'_pow : g'.2 ^ 2 = 1 := congrArg Prod.snd hg'_pow
              have h0 : (2 : ℕ) • Multiplicative.toAdd g'.2 = 0 := by
                simpa using congrArg Multiplicative.toAdd hy'_pow
              have hlt : (Multiplicative.toAdd g'.2).val < 4 := (Multiplicative.toAdd g'.2).val_lt
              have hmod : (2 * (Multiplicative.toAdd g'.2).val) % 4 = 0 := by
                rw [nsmul_eq_mul] at h0
                have hval : ((2 : ℕ) : ZMod 4) * Multiplicative.toAdd g'.2 =
                    ((2 * (Multiplicative.toAdd g'.2).val : ℕ) : ZMod 4) := by
                  rw [Nat.cast_mul, ZMod.natCast_zmod_val]
                rw [hval, ZMod.natCast_eq_zero_iff] at h0
                exact Nat.mod_eq_zero_of_dvd h0
              omega
            let r := (Multiplicative.toAdd g'.1).val / 2 ^ (c - 1)
            have hr_mul : r * 2 ^ (c - 1) = (Multiplicative.toAdd g'.1).val :=
              Nat.div_mul_cancel hx'_dvd
            have hr_lt : r < 2 := by
              rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) (c - 1))]
              have hmul_c : 2 * 2 ^ (c - 1) = 2 ^ c := by
                rw [← pow_succ', Nat.sub_add_cancel (by omega)]
              rw [hmul_c]
              exact (Multiplicative.toAdd g'.1).val_lt
            have hux : u.1 ^ (Multiplicative.toAdd g'.1).val = (u.1 ^ (2 ^ (c - 1))) ^ r := by
              rw [← hr_mul, mul_comm, pow_mul]
            rcases hy'_cases with hy0 | hy2
            · have heq : (u.1 ^ (2 ^ (c - 1))) ^ r = 1 := by
                simpa [f, hux, hy0] using hfg'
              have hr0 : r = 0 := by
                have hdvd : 2 ∣ r := by rw [← hw_ord u]; exact orderOf_dvd_of_pow_eq_one heq
                obtain ⟨q, hq⟩ := hdvd
                omega
              have hx1 : g'.1 = 1 :=
                Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp (by rw [← hr_mul, hr0, zero_mul]))
              have hy1 : g'.2 = 1 :=
                Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hy0)
              exact hg'_ne (Prod.ext hx1 hy1)
            · exfalso
              apply hv_not
              have heq : (u.1 ^ (2 ^ (c - 1))) ^ r * v ^ 2 = 1 := by
                simpa [f, hux, hy2] using hfg'
              refine ⟨-(r : ℤ), ?_⟩
              change (u.1 ^ (2 ^ (c - 1))) ^ (-(r : ℤ)) = v ^ 2
              rw [zpow_neg, zpow_natCast]
              exact eq_inv_of_mul_eq_one_left heq
          · intro h; rw [h, map_one]
        ⟨f, hfinj⟩
      invFun := fun f =>
        let u0 := f.1 (Multiplicative.ofAdd 1, 1)
        let v0 := f.1 (1, Multiplicative.ofAdd 1)
        have hu0 : orderOf u0 = 2 ^ c := by
          rw [orderOf_injective f.1 f.2]
          rw [Prod.orderOf_mk, orderOf_ofAdd_one_zmod (pow_pos (by decide) c), orderOf_one,
            Nat.lcm_one_right]
        have hv0_4 : v0 ^ 4 = 1 := by
          rw [← map_pow]
          have h1 : ((1 : Multiplicative (ZMod (2 ^ c))),
              Multiplicative.ofAdd (1 : ZMod 4)) ^ 4 = 1 :=
            Prod.ext (one_pow 4) (mul_zmod_pow_card _)
          rw [h1, map_one]
        have hv0_not : v0 ^ 2 ∉ Subgroup.zpowers (u0 ^ (2 ^ (c - 1))) := by
          rintro ⟨k, hk⟩
          change (u0 ^ (2 ^ (c - 1))) ^ k = v0 ^ 2 at hk
          have hw2 : (u0 ^ (2 ^ (c - 1))) ^ 2 = 1 := by
            have h := pow_orderOf_eq_one u0
            rw [hu0] at h
            rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega), h]
          rw [zpow_eq_pow_zmod_val hw2 k, ← pow_mul] at hk
          let k' : ZMod 2 := (k : ZMod 2)
          have hfeq : f.1 (Multiplicative.ofAdd ((2 ^ (c - 1) * k'.val : ℕ) : ZMod (2 ^ c)), 1) =
              f.1 (1, Multiplicative.ofAdd (2 : ZMod 4)) := by
            have hlhs : (Multiplicative.ofAdd ((2 ^ (c - 1) * k'.val : ℕ) : ZMod (2 ^ c)),
                (1 : Multiplicative (ZMod 4))) =
                ((Multiplicative.ofAdd (1 : ZMod (2 ^ c)), (1 : Multiplicative (ZMod 4))) : H) ^
                  (2 ^ (c - 1) * k'.val) := by
              apply Prod.ext
              · apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul]
              · simp
            have hrhs : ((1 : Multiplicative (ZMod (2 ^ c))),
                Multiplicative.ofAdd (2 : ZMod 4)) =
                (((1 : Multiplicative (ZMod (2 ^ c))), Multiplicative.ofAdd (1 : ZMod 4)) : H) ^ 2 := by
              apply Prod.ext
              · simp
              · apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul]
            rw [hlhs, hrhs, map_pow, map_pow]
            exact hk
          have h2 : (0 : ZMod 4) = 2 := by
            simpa using congrArg (fun p : H => Multiplicative.toAdd p.2) (f.2 hfeq)
          exact absurd h2 (by decide)
        ⟨⟨u0, hu0⟩, ⟨v0, hv0_4, hv0_not⟩⟩
      left_inv := fun ⟨u, ⟨v, hv4, hv_not⟩⟩ => by
        refine Sigma.ext ?_ ?_
        · apply Subtype.ext; simp [hval1_c, ZMod.val_zero]
        · refine (Subtype.heq_iff_coe_eq (fun _ => by simp [hval1_c, ZMod.val_zero])).mpr ?_
          simp [hval1_4, ZMod.val_zero]
      right_inv := fun f => by
        apply Subtype.ext
        apply MonoidHom.ext
        rintro ⟨x, y⟩
        have hdecomp : (x, y) =
            ((Multiplicative.ofAdd (1 : ZMod (2 ^ c)), (1 : Multiplicative (ZMod 4))) : H) ^
              (Multiplicative.toAdd x).val *
            (((1 : Multiplicative (ZMod (2 ^ c))), Multiplicative.ofAdd (1 : ZMod 4)) : H) ^
              (Multiplicative.toAdd y).val := by
          apply Prod.ext
          · apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul]
          · apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul]
        conv_rhs => rw [hdecomp, map_mul, map_pow, map_pow]
        rfl }
  let emb4 : (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) →* G :=
    { toFun := fun q =>
        (Multiplicative.ofAdd (((Multiplicative.toAdd q.1).val * 2 ^ (a - 2) : ℕ) : ZMod (2 ^ a)),
         Multiplicative.ofAdd (((Multiplicative.toAdd q.2).val * 2 ^ (b - 2) : ℕ) : ZMod (2 ^ b)))
      map_one' := by
        apply Prod.ext <;> simp [ZMod.val_zero]
      map_mul' := fun q₁ q₂ => by
        have h1 : ∀ {m : ℕ} (hm : 2 ≤ m) (x y : ZMod 4),
            (((x + y).val * 2 ^ (m - 2) : ℕ) : ZMod (2 ^ m)) =
              ((x.val * 2 ^ (m - 2) : ℕ) : ZMod (2 ^ m)) +
                ((y.val * 2 ^ (m - 2) : ℕ) : ZMod (2 ^ m)) := by
          intro m hm x y
          rw [ZMod.val_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
          have hdiv : (x.val + y.val) % 4 + 4 * ((x.val + y.val) / 4) = x.val + y.val :=
            Nat.mod_add_div (x.val + y.val) 4
          have hmul : 4 * 2 ^ (m - 2) = 2 ^ m := by
            calc 4 * 2 ^ (m - 2) = 2 ^ 2 * 2 ^ (m - 2) := by norm_num
              _ = 2 ^ (2 + (m - 2)) := by rw [← pow_add]
              _ = 2 ^ m := by rw [Nat.add_sub_of_le hm]
          rw [Nat.ModEq]
          calc
            ((x.val + y.val) % 4 * 2 ^ (m - 2)) % 2 ^ m
              = ((x.val + y.val) % 4 * 2 ^ (m - 2) +
                  2 ^ m * ((x.val + y.val) / 4)) % 2 ^ m := by
                rw [Nat.add_mul_mod_self_left]
            _ = (((x.val + y.val) % 4 + 4 * ((x.val + y.val) / 4)) * 2 ^ (m - 2)) % 2 ^ m := by
                congr 1; rw [← hmul]; ring
            _ = ((x.val + y.val) * 2 ^ (m - 2)) % 2 ^ m := by rw [hdiv]
            _ = (x.val * 2 ^ (m - 2) + y.val * 2 ^ (m - 2)) % 2 ^ m := by rw [add_mul]
        apply Prod.ext
        · exact congrArg Multiplicative.ofAdd (h1 (by omega) _ _)
        · exact congrArg Multiplicative.ofAdd (h1 hb _ _) }
  have hemb4_inj : Function.Injective emb4 := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    have hx := congrArg (fun p : G => (Multiplicative.toAdd p.1).val) h
    have hy := congrArg (fun p : G => (Multiplicative.toAdd p.2).val) h
    have hlt_a : ∀ x : ZMod 4, x.val * 2 ^ (a - 2) < 2 ^ a := by
      intro x
      have hmul : 4 * 2 ^ (a - 2) = 2 ^ a := by
        calc 4 * 2 ^ (a - 2) = 2 ^ 2 * 2 ^ (a - 2) := by norm_num
          _ = 2 ^ a := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [← hmul]
      exact Nat.mul_lt_mul_of_pos_right x.val_lt (pow_pos (by decide) _)
    have hlt_b : ∀ y : ZMod 4, y.val * 2 ^ (b - 2) < 2 ^ b := by
      intro y
      have hmul : 4 * 2 ^ (b - 2) = 2 ^ b := by
        calc 4 * 2 ^ (b - 2) = 2 ^ 2 * 2 ^ (b - 2) := by norm_num
          _ = 2 ^ b := by rw [← pow_add, Nat.add_sub_of_le hb]
      rw [← hmul]
      exact Nat.mul_lt_mul_of_pos_right y.val_lt (pow_pos (by decide) _)
    simp only [emb4, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      ZMod.val_natCast_of_lt (hlt_a _), ZMod.val_natCast_of_lt (hlt_b _)] at hx hy
    have hxe : (Multiplicative.toAdd x₁).val = (Multiplicative.toAdd x₂).val :=
      Nat.eq_of_mul_eq_mul_right (pow_pos (by decide) _) hx
    have hye : (Multiplicative.toAdd y₁).val = (Multiplicative.toAdd y₂).val :=
      Nat.eq_of_mul_eq_mul_right (pow_pos (by decide) _) hy
    exact Prod.ext (Multiplicative.toAdd.injective (ZMod.val_injective 4 hxe))
      (Multiplicative.toAdd.injective (ZMod.val_injective 4 hye))
  have hemb4_range : ∀ v : G, v ^ 4 = 1 ↔ v ∈ emb4.range := by
    intro v
    constructor
    · intro hv4
      have hcard4 : Nat.card {x : G // x ^ 4 = 1} = 16 := by
        let eP : {x : G // x ^ 4 = 1} ≃
            {x : Multiplicative (ZMod (2 ^ a)) // x ^ 4 = 1} ×
              {y : Multiplicative (ZMod (2 ^ b)) // y ^ 4 = 1} :=
          ⟨fun g => (⟨g.1.1, congrArg Prod.fst g.2⟩, ⟨g.1.2, congrArg Prod.snd g.2⟩),
           fun q => ⟨(q.1.1, q.2.1), Prod.ext q.1.2 q.2.2⟩, fun _ => rfl, fun _ => rfl⟩
        rw [Nat.card_congr eP, Nat.card_prod]
        have ha4 : Nat.card {x : Multiplicative (ZMod (2 ^ a)) // x ^ 4 = 1} = 4 := by
          have h := card_pow_p_pow_eq_one_zmod_pow (p := 2) (c := a) (d := 2) Nat.prime_two
          rw [min_eq_right (by omega : 2 ≤ a)] at h
          exact h
        have hb4 : Nat.card {y : Multiplicative (ZMod (2 ^ b)) // y ^ 4 = 1} = 4 := by
          have h := card_pow_p_pow_eq_one_zmod_pow (p := 2) (c := b) (d := 2) Nat.prime_two
          rw [min_eq_right hb] at h
          exact h
        rw [ha4, hb4]
      have hsub : ∀ x ∈ emb4.range, x ^ 4 = 1 := by
        rintro _ ⟨q, rfl⟩
        rw [← map_pow]
        have hq4 : q ^ 4 = 1 := Prod.ext (mul_zmod_pow_card q.1) (mul_zmod_pow_card q.2)
        rw [hq4, map_one]
      have hcard_range : Nat.card emb4.range = 16 := by
        rw [← Nat.card_congr (MonoidHom.ofInjective hemb4_inj).toEquiv,
          Nat.card_eq_fintype_card]
        simp [ZMod.card]
      have hfin_eq : Finset.univ.filter (fun x : G => x ∈ emb4.range) =
          Finset.univ.filter (fun x : G => x ^ 4 = 1) := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ _, hsub x hx.2⟩
        · have h1 : (Finset.univ.filter (fun x : G => x ∈ emb4.range)).card = 16 := by
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hcard_range
          have h2 : (Finset.univ.filter (fun x : G => x ^ 4 = 1)).card = 16 := by
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hcard4
          omega
      have hv_mem : v ∈ Finset.univ.filter (fun x : G => x ^ 4 = 1) := by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hv4⟩
      rw [← hfin_eq, Finset.mem_filter] at hv_mem
      exact hv_mem.2
    · rintro ⟨q, rfl⟩
      rw [← map_pow]
      have hq4 : q ^ 4 = 1 := Prod.ext (mul_zmod_pow_card q.1) (mul_zmod_pow_card q.2)
      rw [hq4, map_one]
  let : Fintype U := Fintype.ofFinite U
  let : ∀ u : U, Fintype {v : G // v ^ 4 = 1 ∧ v ^ 2 ∉ Subgroup.zpowers (u.1 ^ (2 ^ (c - 1)))} :=
    fun _ => Fintype.ofFinite _
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ u : U,
      Fintype.card {v : G // v ^ 4 = 1 ∧ v ^ 2 ∉ Subgroup.zpowers (u.1 ^ (2 ^ (c - 1)))} = 8 := by
    intro u
    let w := u.1 ^ (2 ^ (c - 1))
    have hw2 : w ^ 2 = 1 := by
      have h := pow_orderOf_eq_one u.1
      rw [u.2] at h
      dsimp only [w]
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega), h]
    have hw4 : w ^ 4 = 1 := by
      have hsq : w ^ (2 * 2) = (w ^ 2) ^ 2 := pow_mul w 2 2
      simpa [hw2] using hsq
    obtain ⟨w₀, hw₀⟩ := (hemb4_range w).mp hw4
    have hw₀_ne : w₀ ≠ 1 := fun h => by
      have hw1 : w = 1 := by rw [← hw₀, h, map_one]
      have hord : orderOf w = 2 := hw_ord u
      rw [hw1, orderOf_one] at hord
      omega
    have hw₀_sq : w₀ ^ 2 = 1 := by
      apply hemb4_inj
      rw [map_pow, hw₀, hw2, map_one]
    have hzpow_iff : ∀ q : Multiplicative (ZMod 4) × Multiplicative (ZMod 4),
        (emb4 q) ^ 2 ∉ Subgroup.zpowers w ↔ q ^ 2 ≠ 1 ∧ q ^ 2 ≠ w₀ := by
      intro q
      have hzpow : Subgroup.zpowers w = ({1, w} : Set G) := by
        ext x
        simp only [SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨k, rfl⟩
          rw [zpow_eq_pow_zmod_val hw2 k]
          have hlt : (k : ZMod 2).val < 2 := (k : ZMod 2).val_lt
          interval_cases (k : ZMod 2).val
          · left; simp
          · right; simp
        · rintro (rfl | rfl)
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩
      have hmem : (emb4 q) ^ 2 ∈ Subgroup.zpowers w ↔ q ^ 2 = 1 ∨ q ^ 2 = w₀ := by
        change (emb4 q) ^ 2 ∈ (Subgroup.zpowers w : Set G) ↔ _
        rw [hzpow, Set.mem_insert_iff, Set.mem_singleton_iff, ← map_pow, ← hw₀]
        constructor
        · rintro (h | h)
          · left; exact hemb4_inj (by rw [h, map_one])
          · right; exact hemb4_inj h
        · rintro (h | h)
          · left; rw [h, map_one]
          · right; rw [h]
      rw [hmem, not_or]
    let eFib : {q : Multiplicative (ZMod 4) × Multiplicative (ZMod 4) // q ^ 2 ≠ 1 ∧ q ^ 2 ≠ w₀} ≃
        {v : G // v ^ 4 = 1 ∧ v ^ 2 ∉ Subgroup.zpowers w} :=
      { toFun := fun q =>
          ⟨emb4 q.1, (hemb4_range _).mpr (MonoidHom.mem_range.mpr ⟨q.1, rfl⟩),
            (hzpow_iff q.1).mpr q.2⟩
        invFun := fun v =>
          let q := Classical.choose ((hemb4_range v.1).mp v.2.1)
          have hq : emb4 q = v.1 := Classical.choose_spec ((hemb4_range v.1).mp v.2.1)
          ⟨q, (hzpow_iff q).mp (hq.symm ▸ v.2.2)⟩
        left_inv := fun q => by
          apply Subtype.ext
          exact hemb4_inj (Classical.choose_spec
            ((hemb4_range (emb4 q.1)).mp ((hemb4_range _).mpr (MonoidHom.mem_range.mpr ⟨q.1, rfl⟩))))
        right_inv := fun v => by
          apply Subtype.ext
          exact Classical.choose_spec ((hemb4_range v.1).mp v.2.1) }
    rw [← Fintype.card_congr eFib, Fintype.card_subtype]
    have hfin4 : ∀ w₀ : Multiplicative (ZMod 4) × Multiplicative (ZMod 4),
        w₀ ≠ 1 → w₀ ^ 2 = 1 →
        (Finset.univ.filter (fun q : Multiplicative (ZMod 4) × Multiplicative (ZMod 4) =>
          q ^ 2 ≠ 1 ∧ q ^ 2 ≠ w₀)).card = 8 := by
      decide
    exact hfin4 w₀ hw₀_ne hw₀_sq
  simp_rw [hfib]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

theorem abelian_pgroup_gaussFun_lt_seven_halves {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P)
    (hcomm : IsMulCommutative P) (hlt : gaussFun P < 7 / 2) :
    IsCyclic P ∨
      (p = 2 ∧ ∃ k ≥ 1, Nonempty (P ≃* Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2))) := by
  by_cases hcyc : IsCyclic P
  · exact Or.inl hcyc
  right
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hnc_lt : 2 * noncyclicGaussSum P < 5 * Fintype.card P := by
    rw [gaussFun_eq_one_add] at hlt
    have hpos : (0 : ℚ) < (Fintype.card P : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1 : (noncyclicGaussSum P : ℚ) / (Fintype.card P : ℚ) < 5 / 2 := by linarith
    have h2 : (noncyclicGaussSum P : ℚ) < (5 / 2) * (Fintype.card P : ℚ) := (div_lt_iff₀ hpos).mp h1
    have h3 : 2 * (noncyclicGaussSum P : ℚ) < 5 * (Fintype.card P : ℚ) := by linarith
    exact_mod_cast h3
  let : CommGroup P := { ‹Group P› with mul_comm := hcomm.is_comm.comm }
  obtain ⟨ι, hfin, n, hn_gt, ⟨eP⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite P
  have : ∀ i : ι, NeZero (n i) := fun i => ⟨by have := hn_gt i; omega⟩
  have hni_pow : ∀ i : ι, ∃ e ≥ 1, n i = p ^ e := by
    intro i
    classical
    let incl : Multiplicative (ZMod (n i)) →* ((j : ι) → Multiplicative (ZMod (n j))) :=
      { toFun := fun x j => if h : j = i then h ▸ x else 1
        map_one' := by
          funext j
          by_cases h : j = i
          · subst h; simp
          · simp [h]
        map_mul' := fun x y => by
          funext j
          by_cases h : j = i
          · subst h; simp
          · simp [h] }
    have hincl_inj : Function.Injective incl := by
      intro x y hxy
      have hi := congrFun hxy i
      simpa [incl] using hi
    have hinj : Function.Injective (eP.symm.toMonoidHom.comp incl) :=
      eP.symm.injective.comp hincl_inj
    have hpg_i : IsPGroup p (Multiplicative (ZMod (n i))) := hP.of_injective _ hinj
    obtain ⟨e, he⟩ := IsPGroup.iff_card.mp hpg_i
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at he
    have he1 : 1 ≤ e := by
      have hgt := hn_gt i
      rw [he] at hgt
      by_contra h0
      have he0 : e = 0 := by omega
      rw [he0, pow_zero] at hgt
      omega
    exact ⟨e, he1, he⟩
  have htor_card : Nat.card {v : P // v ^ p = 1} = p ^ (Fintype.card ι) := by
    let eTor : {v : P // v ^ p = 1} ≃
        ((i : ι) → {x : Multiplicative (ZMod (n i)) // x ^ p = 1}) :=
      { toFun := fun v i => ⟨(eP v.1) i, by
          have h := congrFun (by rw [← map_pow, v.2, map_one] : (eP v.1) ^ p = 1) i
          simpa using h⟩
        invFun := fun f => ⟨eP.symm (fun i => (f i).1), by
          apply eP.injective
          rw [map_pow, MulEquiv.apply_symm_apply, map_one]
          funext i
          exact (f i).2⟩
        left_inv := fun v => Subtype.ext (eP.symm_apply_apply v.1)
        right_inv := fun f => funext fun i => Subtype.ext (congrFun (eP.apply_symm_apply _) i) }
    rw [Nat.card_congr eTor, Nat.card_pi]
    have hfac : ∀ i : ι, Nat.card {x : Multiplicative (ZMod (n i)) // x ^ p = 1} = p := by
      intro i
      obtain ⟨e, he1, hni⟩ := hni_pow i
      rw [hni]
      exact card_pow_p_eq_one_zmod_pow hp he1
    simp_rw [hfac]
    simp
  have hrank_ge2 : 2 ≤ Fintype.card ι := by
    by_contra hlt2
    push Not at hlt2
    interval_cases hι : Fintype.card ι
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
      have : Subsingleton ((i : ι) → Multiplicative (ZMod (n i))) :=
        ⟨fun f g => funext fun i => isEmptyElim i⟩
      exact hcyc ((isCyclic_iff_of_mulEquiv eP).mpr inferInstance)
    · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hι
      let e1 : ((i : ι) → Multiplicative (ZMod (n i))) ≃* Multiplicative (ZMod (n i₀)) :=
        { toFun := fun f => f i₀
          invFun := fun x i => cast (congrArg (fun j => Multiplicative (ZMod (n j))) (hi₀ i).symm) x
          left_inv := fun f => by funext i; rw [hi₀ i]; rfl
          right_inv := fun x => by simp
          map_mul' := fun _ _ => rfl }
      exact hcyc ((isCyclic_iff_of_mulEquiv (eP.trans e1)).mpr inferInstance)
  have hP_ge_tor : Nat.card {v : P // v ^ p = 1} ≤ Fintype.card P := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have huniv := abelian_pgroup_noncyclicGaussSum_ge hp hP hcomm
  rw [htor_card] at huniv hP_ge_tor
  have hp2 : p = 2 := by
    by_contra hne2
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have htor_ge : p ^ 2 ≤ p ^ Fintype.card ι := Nat.pow_le_pow_right hp.pos hrank_ge2
    have hP_ge : 9 ≤ Fintype.card P := by
      have : 9 ≤ p ^ 2 := by nlinarith
      omega
    have hsub_ge : 6 ≤ p ^ Fintype.card ι - p := by
      have : p + 6 ≤ p ^ 2 := by nlinarith
      omega
    have hmul_ge : 6 * (Fintype.card P - 1) ≤ noncyclicGaussSum P := by
      calc 6 * (Fintype.card P - 1) = (Fintype.card P - 1) * 6 := by ring
        _ ≤ (Fintype.card P - 1) * (p ^ Fintype.card ι - p) := Nat.mul_le_mul_left _ hsub_ge
        _ ≤ noncyclicGaussSum P := huniv
    omega
  subst hp2
  refine ⟨rfl, ?_⟩
  have hrank_eq2 : Fintype.card ι = 2 := by
    by_contra hne
    have hge3 : 3 ≤ Fintype.card ι := by omega
    have htor_ge : 8 ≤ 2 ^ Fintype.card ι := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ Fintype.card ι := Nat.pow_le_pow_right (by decide) hge3
    have hP_ge : 8 ≤ Fintype.card P := htor_ge.trans hP_ge_tor
    have hmul_ge : 6 * (Fintype.card P - 1) ≤ noncyclicGaussSum P := by
      calc 6 * (Fintype.card P - 1) = (Fintype.card P - 1) * 6 := by ring
        _ ≤ (Fintype.card P - 1) * (2 ^ Fintype.card ι - 2) :=
          Nat.mul_le_mul_left _ (by omega)
        _ ≤ noncyclicGaussSum P := huniv
    omega
  let : DecidableEq ι := Classical.decEq ι
  obtain ⟨eι⟩ := Fintype.truncEquivFinOfCardEq hrank_eq2
  obtain ⟨e₀, he₀_ge, hn₀⟩ := hni_pow (eι.symm 0)
  obtain ⟨e₁, he₁_ge, hn₁⟩ := hni_pow (eι.symm 1)
  have hfin1 : ∀ i : ι, eι i ≠ 0 → (1 : Fin 2) = eι i := by
    intro i h0
    apply Fin.ext
    have hlt := (eι i).isLt
    have hne0 : (eι i).val ≠ 0 := fun hv => h0 (Fin.ext hv)
    change 1 = (eι i).val
    omega
  let eFin2 : ((i : ι) → Multiplicative (ZMod (n i))) ≃*
      (Multiplicative (ZMod (n (eι.symm 0))) × Multiplicative (ZMod (n (eι.symm 1)))) :=
    { toFun := fun f => (f (eι.symm 0), f (eι.symm 1))
      invFun := fun q i =>
        if h0 : eι i = 0 then
          cast (congrArg (fun j => Multiplicative (ZMod (n j))) (eι.symm_apply_eq.mpr h0.symm)) q.1
        else
          cast (congrArg (fun j => Multiplicative (ZMod (n j)))
            (eι.symm_apply_eq.mpr (hfin1 i h0))) q.2
      left_inv := fun f => by
        funext i
        by_cases h0 : eι i = 0
        · have hi : eι.symm 0 = i := eι.symm_apply_eq.mpr h0.symm
          subst hi
          simp
        · have hi : eι.symm 1 = i := eι.symm_apply_eq.mpr (hfin1 i h0)
          subst hi
          simp
      right_inv := fun ⟨x, y⟩ => by
        apply Prod.ext
        · simp
        · simp
      map_mul' := fun _ _ => rfl }
  let eCast0 : Multiplicative (ZMod (n (eι.symm 0))) ≃* Multiplicative (ZMod (2 ^ e₀)) :=
    hn₀ ▸ MulEquiv.refl _
  let eCast1 : Multiplicative (ZMod (n (eι.symm 1))) ≃* Multiplicative (ZMod (2 ^ e₁)) :=
    hn₁ ▸ MulEquiv.refl _
  let eProd0 : P ≃*
      Multiplicative (ZMod (2 ^ e₀)) × Multiplicative (ZMod (2 ^ e₁)) :=
    (eP.trans eFin2).trans (MulEquiv.prodCongr eCast0 eCast1)
  have hex_ab : ∃ a b : ℕ, 1 ≤ b ∧ b ≤ a ∧
      Nonempty (P ≃* Multiplicative (ZMod (2 ^ a)) × Multiplicative (ZMod (2 ^ b))) := by
    by_cases hle : e₁ ≤ e₀
    · exact ⟨e₀, e₁, he₁_ge, hle, ⟨eProd0⟩⟩
    · exact ⟨e₁, e₀, he₀_ge, by omega, ⟨eProd0.trans MulEquiv.prodComm⟩⟩
  obtain ⟨a, b, hb1, hba, ⟨eAB⟩⟩ := hex_ab
  have hb_eq1 : b = 1 := by
    by_contra hne1
    have hb2 : 2 ≤ b := by omega
    have : NeZero (2 ^ a) := ⟨pow_ne_zero a (by decide)⟩
    have : NeZero (2 ^ b) := ⟨pow_ne_zero b (by decide)⟩
    let Q := Multiplicative (ZMod (2 ^ a)) × Multiplicative (ZMod (2 ^ b))
    have hQcard : Fintype.card Q = 2 ^ (a + b) := by
      simp [Q, ZMod.card, pow_add]
    have hQpg : IsPGroup 2 Q := by
      refine IsPGroup.of_card (n := a + b) ?_
      rw [Nat.card_eq_fintype_card, hQcard]
    have hncQ_lt : 2 * noncyclicGaussSum Q < 5 * Fintype.card Q := by
      rw [← noncyclicGaussSum_congr eAB, ← Fintype.card_congr eAB.toEquiv]
      exact hnc_lt
    let Fam : Bool × ℕ → Type := fun q =>
      if q.1 then Multiplicative (ZMod (2 ^ q.2)) × Multiplicative (ZMod 4)
      else Multiplicative (ZMod (2 ^ q.2)) × Multiplicative (ZMod 2)
    let : ∀ q : Bool × ℕ, Group (Fam q) := fun ⟨tag, c⟩ => by
      cases tag <;> dsimp [Fam] <;> infer_instance
    let : ∀ q : Bool × ℕ, Fintype (Fam q) := fun ⟨tag, c⟩ => by
      have : NeZero (2 ^ c) := ⟨pow_ne_zero c (by decide)⟩
      cases tag <;> dsimp [Fam] <;> infer_instance
    let s1 : Finset (Bool × ℕ) := (Finset.Icc 1 a).image (fun c => (false, c))
    let s2 : Finset (Bool × ℕ) := (Finset.Icc 2 a).image (fun c => (true, c))
    have hdisj_s : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx1 hx2
      obtain ⟨_, _, rfl⟩ := hx1
      obtain ⟨_, _, h⟩ := hx2
      cases h
    have htor4 : ∀ (tag : Bool) (c : ℕ), 1 ≤ c →
        Nat.card {x : Fam (tag, c) // x ^ 4 = 1} =
          if tag then if 2 ≤ c then 16 else 8 else if 2 ≤ c then 8 else 4 := by
      intro tag c hc1
      have : NeZero (2 ^ c) := ⟨pow_ne_zero c (by decide)⟩
      cases tag
      · dsimp [Fam]
        let eP4 : {x : Multiplicative (ZMod (2 ^ c)) × Multiplicative (ZMod 2) // x ^ 4 = 1} ≃
            {x : Multiplicative (ZMod (2 ^ c)) // x ^ 4 = 1} ×
              {y : Multiplicative (ZMod 2) // y ^ 4 = 1} :=
          ⟨fun g => (⟨g.1.1, congrArg Prod.fst g.2⟩, ⟨g.1.2, congrArg Prod.snd g.2⟩),
           fun q => ⟨(q.1.1, q.2.1), Prod.ext q.1.2 q.2.2⟩, fun _ => rfl, fun _ => rfl⟩
        rw [Nat.card_congr eP4, Nat.card_prod]
        have h1 : Nat.card {x : Multiplicative (ZMod (2 ^ c)) // x ^ 4 = 1} = 2 ^ min c 2 :=
          card_pow_p_pow_eq_one_zmod_pow (p := 2) (c := c) (d := 2) Nat.prime_two
        have h2 : Nat.card {y : Multiplicative (ZMod 2) // y ^ 4 = 1} = 2 := by
          simpa using card_pow_p_pow_eq_one_zmod_pow (p := 2) (c := 1) (d := 2) Nat.prime_two
        rw [h1, h2]
        split_ifs with h2c
        · rw [min_eq_right h2c]; norm_num
        · have hc_eq : c = 1 := by omega
          subst hc_eq; norm_num
      · dsimp [Fam]
        let eP4 : {x : Multiplicative (ZMod (2 ^ c)) × Multiplicative (ZMod 4) // x ^ 4 = 1} ≃
            {x : Multiplicative (ZMod (2 ^ c)) // x ^ 4 = 1} ×
              {y : Multiplicative (ZMod 4) // y ^ 4 = 1} :=
          ⟨fun g => (⟨g.1.1, congrArg Prod.fst g.2⟩, ⟨g.1.2, congrArg Prod.snd g.2⟩),
           fun q => ⟨(q.1.1, q.2.1), Prod.ext q.1.2 q.2.2⟩, fun _ => rfl, fun _ => rfl⟩
        rw [Nat.card_congr eP4, Nat.card_prod]
        have h1 : Nat.card {x : Multiplicative (ZMod (2 ^ c)) // x ^ 4 = 1} = 2 ^ min c 2 :=
          card_pow_p_pow_eq_one_zmod_pow (p := 2) (c := c) (d := 2) Nat.prime_two
        have h2 : Nat.card {y : Multiplicative (ZMod 4) // y ^ 4 = 1} = 4 := by
          simpa using card_pow_p_pow_eq_one_zmod_pow (p := 2) (c := 2) (d := 2) Nat.prime_two
        rw [h1, h2]
        split_ifs with h2c
        · rw [min_eq_right h2c]; norm_num
        · have hc_eq : c = 1 := by omega
          subst hc_eq; norm_num
    have hsum_fam : ∑ q ∈ s1 ∪ s2, Nat.card {f : Fam q →* Q // Function.Injective f} ≤
        noncyclicGaussSum Q := by
      refine noncyclicGaussSum_ge_sum_inj (s1 ∪ s2) Fam ?_ ?_
      · intro ⟨tag, c⟩ hmem hcyc
        have : NeZero (2 ^ c) := ⟨pow_ne_zero c (by decide)⟩
        rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
        rcases hmem with ⟨c', hc', hEq⟩ | ⟨c', hc', hEq⟩
        · cases hEq
          rw [Finset.mem_Icc] at hc'
          let e1 : (Multiplicative (ZMod (2 ^ c)) × (Fin 1 → Multiplicative (ZMod 2))) ≃*
              Fam (false, c) :=
            { toFun := fun q => (q.1, q.2 0)
              invFun := fun q => (q.1, fun _ => q.2)
              left_inv := fun ⟨x, f⟩ => Prod.ext rfl (funext fun i => by fin_cases i; rfl)
              right_inv := fun _ => rfl
              map_mul' := fun _ _ => rfl }
          exact not_isCyclic_zmod_pow_prod_pi Nat.prime_two hc'.1 le_rfl
            ((isCyclic_iff_of_mulEquiv e1).mpr hcyc)
        · cases hEq
          rw [Finset.mem_Icc] at hc'
          classical
          have hle : Fintype.card {x : Fam (true, c) // x ^ 4 = 1} ≤ 4 := by
            have := IsCyclic.card_pow_eq_one_le (α := Fam (true, c)) (by decide : 0 < 4)
            simpa [Fintype.card_subtype] using this
          rw [← Nat.card_eq_fintype_card, htor4 true c (by omega)] at hle
          simp [hc'.1] at hle
      · intro ⟨t₁, c₁⟩ h₁ ⟨t₂, c₂⟩ h₂ hne ⟨e⟩
        have hmem_info : ∀ (t : Bool) (c : ℕ), (t, c) ∈ s1 ∪ s2 →
            (t = false ∧ 1 ≤ c) ∨ (t = true ∧ 2 ≤ c) := by
          intro t c hm
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hm
          rcases hm with ⟨c', hc', hEq⟩ | ⟨c', hc', hEq⟩
          · cases hEq; rw [Finset.mem_Icc] at hc'; exact Or.inl ⟨rfl, hc'.1⟩
          · cases hEq; rw [Finset.mem_Icc] at hc'; exact Or.inr ⟨rfl, hc'.1⟩
        have hi₁ := hmem_info t₁ c₁ h₁
        have hi₂ := hmem_info t₂ c₂ h₂
        have htor_eq : Nat.card {x : Fam (t₁, c₁) // x ^ 4 = 1} =
            Nat.card {x : Fam (t₂, c₂) // x ^ 4 = 1} :=
          Nat.card_congr
            ⟨fun x => ⟨e x.1, by rw [← map_pow, x.2, map_one]⟩,
             fun y => ⟨e.symm y.1, by rw [← map_pow, y.2, map_one]⟩,
             fun x => Subtype.ext (e.symm_apply_apply x.1),
             fun y => Subtype.ext (e.apply_symm_apply y.1)⟩
        have hcard_eq : Fintype.card (Fam (t₁, c₁)) = Fintype.card (Fam (t₂, c₂)) :=
          Fintype.card_congr e.toEquiv
        rcases hi₁ with ⟨rfl, hc1⟩ | ⟨rfl, hc1⟩ <;> rcases hi₂ with ⟨rfl, hc2⟩ | ⟨rfl, hc2⟩
        · have : NeZero (2 ^ c₁) := ⟨pow_ne_zero c₁ (by decide)⟩
          have : NeZero (2 ^ c₂) := ⟨pow_ne_zero c₂ (by decide)⟩
          simp only [Fam, Bool.false_eq_true, ↓reduceIte, Fintype.card_prod,
            Fintype.card_multiplicative, ZMod.card, ← pow_succ] at hcard_eq
          have := Nat.pow_right_injective (by decide : 2 ≤ 2) hcard_eq
          exact hne (by congr 1; omega)
        · rw [htor4 false c₁ hc1, htor4 true c₂ (by omega)] at htor_eq
          simp [hc2] at htor_eq
          split_ifs at htor_eq <;> omega
        · rw [htor4 true c₁ (by omega), htor4 false c₂ hc2] at htor_eq
          simp [hc1] at htor_eq
          split_ifs at htor_eq <;> omega
        · have : NeZero (2 ^ c₁) := ⟨pow_ne_zero c₁ (by decide)⟩
          have : NeZero (2 ^ c₂) := ⟨pow_ne_zero c₂ (by decide)⟩
          simp only [Fam, ↓reduceIte, Fintype.card_prod, Fintype.card_multiplicative,
            ZMod.card] at hcard_eq
          have hpow : 2 ^ (c₁ + 2) = 2 ^ (c₂ + 2) := by
            simpa [pow_add] using hcard_eq
          have := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
          exact hne (by congr 1; omega)
    rw [Finset.sum_union hdisj_s] at hsum_fam
    have hQ_tor2 : Nat.card {v : Q // v ^ 2 = 1} = 4 := by
      let eP2 : {v : Q // v ^ 2 = 1} ≃
          {x : Multiplicative (ZMod (2 ^ a)) // x ^ 2 = 1} ×
            {y : Multiplicative (ZMod (2 ^ b)) // y ^ 2 = 1} :=
        ⟨fun g => (⟨g.1.1, congrArg Prod.fst g.2⟩, ⟨g.1.2, congrArg Prod.snd g.2⟩),
         fun q => ⟨(q.1.1, q.2.1), Prod.ext q.1.2 q.2.2⟩, fun _ => rfl, fun _ => rfl⟩
      rw [Nat.card_congr eP2, Nat.card_prod,
        card_pow_p_eq_one_zmod_pow Nat.prime_two (by omega),
        card_pow_p_eq_one_zmod_pow Nat.prime_two (by omega)]
    have hsum_ord_a : ∑ c ∈ Finset.Icc 1 a, Nat.card {u : Q // orderOf u = 2 ^ c} =
        Fintype.card Q - 1 := by
      have hfull := sum_card_orderOf_eq_pow Nat.prime_two hQpg hQcard
      have hsplit : Finset.Icc 1 (a + b) = Finset.Icc 1 a ∪ Finset.Icc (a + 1) (a + b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj_ab : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) (a + b)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj_ab] at hfull
      have htail : ∑ c ∈ Finset.Icc (a + 1) (a + b), Nat.card {u : Q // orderOf u = 2 ^ c} = 0 := by
        refine Finset.sum_eq_zero ?_
        intro c hc
        rw [Finset.mem_Icc] at hc
        rw [Nat.card_eq_zero]
        left
        refine ⟨fun ⟨u, hu⟩ => ?_⟩
        have hupow : u ^ (2 ^ a) = 1 := by
          have h2 : ∀ y : Multiplicative (ZMod (2 ^ b)), y ^ (2 ^ a) = 1 := by
            intro y
            obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hba
            rw [hq, pow_mul, mul_zmod_pow_card y, one_pow]
          exact Prod.ext (mul_zmod_pow_card u.1) (h2 u.2)
        have hdvd := orderOf_dvd_of_pow_eq_one hupow
        rw [hu] at hdvd
        have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
        omega
      rw [htail, add_zero] at hfull
      exact hfull
    have hord2 : Nat.card {u : Q // orderOf u = 2 ^ 1} = 3 := by
      have hdiff : Fintype.card {u : Q // orderOf u = 2} =
          Fintype.card {v : Q // v ^ 2 = 1} - 1 := by
        let S := Finset.univ.filter (fun v : Q => v ^ 2 = 1)
        have h1S : (1 : Q) ∈ S := by simp [S]
        have heq : Finset.univ.filter (fun u : Q => orderOf u = 2) = S.erase 1 := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S]
          constructor
          · intro ho
            exact ⟨fun h1 => by rw [h1, orderOf_one] at ho; omega,
              by have h := pow_orderOf_eq_one u; rwa [ho] at h⟩
          · rintro ⟨hu1, hu2⟩
            have hdvd : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one hu2
            rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd with h1 | h2
            · exact absurd (orderOf_eq_one_iff.mp h1) hu1
            · exact h2
        rw [Fintype.card_subtype, Fintype.card_subtype, heq, Finset.card_erase_of_mem h1S]
      rw [pow_one, Nat.card_eq_fintype_card, hdiff, ← Nat.card_eq_fintype_card, hQ_tor2]
    have hs1_val : ∑ q ∈ s1, Nat.card {f : Fam q →* Q // Function.Injective f} =
        (Fintype.card Q - 1) * 2 := by
      rw [Finset.sum_image (by intro x _ y _ h; cases h; rfl)]
      have hterm : ∀ c ∈ Finset.Icc 1 a,
          Nat.card {f : Fam (false, c) →* Q // Function.Injective f} =
            Nat.card {u : Q // orderOf u = 2 ^ c} * 2 := by
        intro c hc
        rw [Finset.mem_Icc] at hc
        change Nat.card {f : (Multiplicative (ZMod (2 ^ c)) × Multiplicative (ZMod 2)) →* Q //
          Function.Injective f} = _
        rw [card_inj_zmod_pow_mul_zmod Nat.prime_two hc.1 inferInstance, hQ_tor2]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum_ord_a]
    have hs2_val : ∑ q ∈ s2, Nat.card {f : Fam q →* Q // Function.Injective f} =
        (Fintype.card Q - 4) * 8 := by
      rw [Finset.sum_image (by intro x _ y _ h; cases h; rfl)]
      have hterm : ∀ c ∈ Finset.Icc 2 a,
          Nat.card {f : Fam (true, c) →* Q // Function.Injective f} =
            Nat.card {u : Q // orderOf u = 2 ^ c} * 8 := by
        intro c hc
        rw [Finset.mem_Icc] at hc
        change Nat.card {f : (Multiplicative (ZMod (2 ^ c)) × Multiplicative (ZMod 4)) →* Q //
          Function.Injective f} = _
        exact card_inj_zmod_two_pow_mul_four hb2 hba hc.1
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hsplit1 : Finset.Icc 1 a = insert 1 (Finset.Icc 2 a) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h1not : (1 : ℕ) ∉ Finset.Icc 2 a := by simp
      rw [hsplit1, Finset.sum_insert h1not, hord2] at hsum_ord_a
      have hsum2 : ∑ c ∈ Finset.Icc 2 a, Nat.card {u : Q // orderOf u = 2 ^ c} =
          Fintype.card Q - 4 := by omega
      rw [hsum2]
    rw [hs1_val, hs2_val] at hsum_fam
    have hQ_ge16 : 16 ≤ Fintype.card Q := by
      rw [hQcard]
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  subst hb_eq1
  exact ⟨a, by omega, ⟨by simpa using eAB⟩⟩

theorem abelian_pgroup_gaussFun_lt_three {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P)
    (hcomm : IsMulCommutative P) (hlt : gaussFun P < 3) :
    IsCyclic P ∨
      (p = 2 ∧ ∃ k ≥ 1, Nonempty (P ≃* Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2))) :=
  abelian_pgroup_gaussFun_lt_seven_halves hp hP hcomm (by linarith)

end GaussGroupFunction
