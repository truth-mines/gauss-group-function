module

public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Sylow
public import GaussGroupFunction.ModularGroup

/-!
# Classification of Finite `p`-Groups and Nilpotent Groups with `f(G) < 3`

Establishes:
1. The normal elementary abelian subgroup dichotomy
   (`exists_normal_elemAb_two_or_dihedral_quaternion_semidihedral`): a noncyclic finite `p`-group
   without a normal `Z_p × Z_p` has `p = 2` and is dihedral, generalized quaternion, or
   semidihedral.
2. The normal `Z_2^3` lower bound (`pgroup_normal_elemAb_three_gaussFun_ge`): `137 / 32 ≤ gaussFun P`.
3. The sharp odd `p`-group lower bound (`odd_pgroup_noncyclic_gaussFun_ge`):
   `2 * p - 2 + 1 / p^2 ≤ gaussFun P`, hence `37 / 9 ≤ gaussFun P`.
4. Complete classification of finite `p`-groups with `gaussFun P < 3`
   (`pgroup_gaussFun_lt_three_iff`, `pgroup_gaussFun_gt_three_of_not_classified`,
   `pgroup_noncyclic_gaussFun_ge_five_halves`).
5. Complete classification of finite nilpotent groups with `gaussFun G < 3`
   (`nilpotent_gaussFun_lt_three_iff`, `nilpotent_gaussFun_values_lt_three`).
-/

set_option autoImplicit false

@[expose] public section

namespace GaussGroupFunction

open scoped BigOperators

/-! ### General subgroup sum splits and finite `p`-group structure helpers -/


private theorem orderOf_pow_prime_pred_aux {G : Type*} [Group G] {u : G} {p c : ℕ}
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

private theorem pow_mod_of_pow_eq_one {G : Type*} [Group G] {x : G} {m : ℕ}
    (hxm : x ^ m = 1) (k : ℕ) : x ^ (k % m) = x ^ k := by
  have hdiv : k % m + m * (k / m) = k := Nat.mod_add_div k m
  calc
    x ^ (k % m) = x ^ (k % m) * (x ^ m) ^ (k / m) := by rw [hxm, one_pow, mul_one]
    _ = x ^ (k % m + m * (k / m)) := by rw [pow_add, pow_mul]
    _ = x ^ k := by rw [hdiv]

private theorem pow_add_mod_of_pow_eq_one_aux {G : Type*} [Group G] {x : G} {m : ℕ}
    (hxm : x ^ m = 1) (a b : ℕ) : x ^ ((a + b) % m) = x ^ a * x ^ b := by
  rw [pow_mod_of_pow_eq_one hxm, pow_add]

private theorem zpow_eq_pow_zmod_val_aux {G : Type*} [Group G] {w : G} {m : ℕ} [NeZero m]
    (hm : w ^ m = 1) (k : ℤ) : w ^ k = w ^ (k : ZMod m).val := by
  have hdvd : ((m : ℕ) : ℤ) ∣ k - (((k : ZMod m).val : ℕ) : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨t, ht⟩ := hdvd
  have hk : k = (((k : ZMod m).val : ℕ) : ℤ) + ((m : ℕ) : ℤ) * t := by linarith
  conv_lhs => rw [hk]
  rw [zpow_add, zpow_natCast, zpow_mul, zpow_natCast, hm, one_zpow, mul_one]

private theorem zmod_eq_zero_of_pow_eq_one {G : Type*} [Group G] {a : G} {m : ℕ} [NeZero m]
    (ha_ord : orderOf a = m) {i : ZMod m} (h : a ^ i.val = 1) : i = 0 := by
  have hdvd : orderOf a ∣ i.val := orderOf_dvd_of_pow_eq_one h
  rw [ha_ord] at hdvd
  have hlt := i.val_lt
  have hv0 : i.val = 0 := by
    rcases Nat.eq_zero_or_pos i.val with h0 | hpos
    · exact h0
    · have := Nat.le_of_dvd hpos hdvd; omega
  exact (ZMod.val_eq_zero i).mp hv0

private theorem zmod_eq_of_pow_eq {G : Type*} [Group G] {a : G} {m : ℕ} [NeZero m]
    (ha_ord : orderOf a = m) {i j : ZMod m} (h : a ^ i.val = a ^ j.val) : i = j := by
  have hapow : a ^ m = 1 := by have := pow_orderOf_eq_one a; rwa [ha_ord] at this
  have hsub : a ^ (i - j).val = 1 := by
    rw [sub_eq_add_neg, ZMod.val_add, pow_add_mod_of_pow_eq_one_aux hapow, h,
      ← pow_add, ← pow_mod_of_pow_eq_one hapow, ← ZMod.val_add, add_neg_cancel,
      ZMod.val_zero, pow_zero]
  exact sub_eq_zero.mp (zmod_eq_zero_of_pow_eq_one ha_ord hsub)

private theorem isMulCommutative_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : IsMulCommutative G) : IsMulCommutative H := by
  refine ⟨⟨fun a b => ?_⟩⟩
  have h := hG.is_comm.comm (e.symm a) (e.symm b)
  have h' := congrArg e h
  simpa using h'

open Classical in
private theorem sum_noncyclic_le_subgroup_eq {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] :
    ∑ K ∈ Finset.univ.filter (fun K : Subgroup G => ¬ IsCyclic K ∧ K ≤ H),
        Nat.card (MulAut K) =
      noncyclicGaussSum H := by
  unfold noncyclicGaussSum
  refine Finset.sum_bij (fun K _ => K.subgroupOf H) ?_ ?_ ?_ ?_
  · intro K hK
    rw [Finset.mem_filter] at hK ⊢
    refine ⟨Finset.mem_univ _, fun hcyc => hK.2.1 ?_⟩
    exact (isCyclic_iff_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hK.2.2)).mp hcyc
  · intro K₁ hK₁ K₂ hK₂ heq
    rw [Finset.mem_filter] at hK₁ hK₂
    ext g
    constructor
    · intro hg
      have hmem : (⟨g, hK₁.2.2 hg⟩ : H) ∈ K₁.subgroupOf H := hg
      rw [heq] at hmem
      exact hmem
    · intro hg
      have hmem : (⟨g, hK₂.2.2 hg⟩ : H) ∈ K₂.subgroupOf H := hg
      rw [← heq] at hmem
      exact hmem
  · intro L hL
    rw [Finset.mem_filter] at hL
    refine ⟨L.map H.subtype, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun hcyc => hL.2 ?_, ?_⟩
      · exact (isCyclic_iff_of_mulEquiv
          (Subgroup.equivMapOfInjective L H.subtype Subtype.val_injective)).mpr hcyc
      · rintro g ⟨x, _, rfl⟩
        exact x.2
    · ext x
      simp [Subgroup.mem_subgroupOf]
  · intro K hK
    rw [Finset.mem_filter] at hK
    exact card_mulAut_congr (Subgroup.subgroupOfEquivOfLe hK.2.2).symm

open Classical in
private theorem noncyclicGaussSum_eq_subgroup_add_not_le {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] :
    noncyclicGaussSum G =
      noncyclicGaussSum H +
        ∑ K ∈ Finset.univ.filter (fun K : Subgroup G => ¬ IsCyclic K ∧ ¬ K ≤ H),
          Nat.card (MulAut K) := by
  rw [← sum_noncyclic_le_subgroup_eq H]
  unfold noncyclicGaussSum
  let S := Finset.univ.filter (fun K : Subgroup G => ¬ IsCyclic K)
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun K : Subgroup G => K ≤ H)
    (f := fun K : Subgroup G => Nat.card (MulAut K))
  rw [← hsplit]
  congr 1
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext K; simp [S]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext K; simp [S]

private theorem noncyclicGaussSum_subgroup_le {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] : noncyclicGaussSum H ≤ noncyclicGaussSum G := by
  rw [noncyclicGaussSum_eq_subgroup_add_not_le H]
  exact Nat.le_add_right _ _

/-- In a finite `p`-group `P`, every nontrivial normal subgroup intersects the center in an
element of exact order `p`. -/
private theorem exists_central_orderOf_prime_of_normal {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P)
    (N : Subgroup P) [hN : N.Normal] (hNne : N ≠ ⊥) :
    ∃ z ∈ N, z ∈ Subgroup.center P ∧ orderOf z = p := by
  have : Fact p.Prime := ⟨hp⟩
  let : MulAction P N :=
    { smul := fun g x => ⟨g * x.1 * g⁻¹, hN.conj_mem x.1 x.2 g⟩
      one_smul := fun x => Subtype.ext (by change (1 : P) * x.1 * (1 : P)⁻¹ = x.1; simp)
      mul_smul := fun g₁ g₂ x => Subtype.ext (by
        change (g₁ * g₂) * x.1 * (g₁ * g₂)⁻¹ = g₁ * (g₂ * x.1 * g₂⁻¹) * g₁⁻¹; group) }
  have hmod : Nat.card N ≡ Nat.card (MulAction.fixedPoints P N) [MOD p] :=
    IsPGroup.card_modEq_card_fixedPoints hP N
  have hNpg : IsPGroup p N := hP.to_subgroup N
  have hNtriv : Nontrivial N := by
    rw [Subgroup.nontrivial_iff_ne_bot]
    exact hNne
  obtain ⟨k, hkpos, hNcard⟩ := (IsPGroup.nontrivial_iff_card (hG := hNpg)).mp hNtriv
  have hp_dvd_N : p ∣ Nat.card N := by
    rw [hNcard]
    exact dvd_pow_self p (by omega)
  have hp_dvd_fix : p ∣ Nat.card (MulAction.fixedPoints P N) :=
    Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hp_dvd_N))
  have h1mem : (1 : N) ∈ MulAction.fixedPoints P N := by
    intro g
    exact Subtype.ext (by change g * (1 : P) * g⁻¹ = 1; simp)
  have hfix_pos : 0 < Nat.card (MulAction.fixedPoints P N) := by
    have : Nonempty (MulAction.fixedPoints P N) := ⟨⟨1, h1mem⟩⟩
    exact Nat.card_pos
  have hfix_gt1 : 1 < Nat.card (MulAction.fixedPoints P N) := by
    have hle := Nat.le_of_dvd hfix_pos hp_dvd_fix
    have := hp.two_le
    omega
  have hfix_nt : Nontrivial (MulAction.fixedPoints P N) :=
    (Finite.one_lt_card_iff_nontrivial).mp hfix_gt1
  obtain ⟨⟨x, hx_fix⟩, hx_ne⟩ := exists_ne (⟨1, h1mem⟩ : MulAction.fixedPoints P N)
  have hx1 : x.1 ≠ 1 := fun h => hx_ne (Subtype.ext (Subtype.ext h))
  have hx_cent : x.1 ∈ Subgroup.center P := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hgx := congrArg Subtype.val (hx_fix g)
    change g * x.1 * g⁻¹ = x.1 at hgx
    calc g * x.1 = (g * x.1 * g⁻¹) * g := by group
      _ = x.1 * g := by rw [hgx]
  obtain ⟨c, hc⟩ := IsPGroup.iff_orderOf.mp hP x.1
  have hc1 : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0, pow_zero] at hc
    exact hx1 (orderOf_eq_one_iff.mp hc)
  refine ⟨x.1 ^ (p ^ (c - 1)), N.pow_mem x.2 _, (Subgroup.center P).pow_mem hx_cent _,
    orderOf_pow_prime_pred_aux hp hc1 hc⟩

/-- In a finite group `G`, the index of the centralizer of a normal subgroup `N` divides
`|MulAut N|`. -/
private theorem index_centralizer_dvd_card_mulAut {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [hN : N.Normal] :
    (Subgroup.centralizer (N : Set G)).index ∣ Nat.card (MulAut N) := by
  let φ : G →* MulAut N :=
    { toFun := fun g =>
        { toFun := fun x => ⟨g * x.1 * g⁻¹, hN.conj_mem x.1 x.2 g⟩
          invFun := fun x => ⟨g⁻¹ * x.1 * g, by simpa using hN.conj_mem x.1 x.2 g⁻¹⟩
          left_inv := fun x => Subtype.ext (by group)
          right_inv := fun x => Subtype.ext (by group)
          map_mul' := fun x y => Subtype.ext (by
            change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group) }
      map_one' := by ext x; change (1 : G) * x.1 * (1 : G)⁻¹ = x.1; simp
      map_mul' := fun g₁ g₂ => by
        ext x
        change (g₁ * g₂) * x.1 * (g₁ * g₂)⁻¹ = g₁ * (g₂ * x.1 * g₂⁻¹) * g₁⁻¹
        group }
  have hker : φ.ker = Subgroup.centralizer (N : Set G) := by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff, SetLike.mem_coe]
    constructor
    · intro hg n hn
      have h1 := congrArg (fun (f : MulAut N) => (f ⟨n, hn⟩ : G)) hg
      change g * n * g⁻¹ = n at h1
      calc n * g = (g * n * g⁻¹) * g := by rw [h1]
        _ = g * n := by group
    · intro hg
      ext ⟨n, hn⟩
      change g * n * g⁻¹ = n
      calc g * n * g⁻¹ = (n * g) * g⁻¹ := by rw [hg n hn]
        _ = n := by group
  have hcard_range : Nat.card φ.range = (Subgroup.centralizer (N : Set G)).index := by
    rw [← hker, Subgroup.index_eq_card]
    exact (Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv).symm
  rw [← hcard_range]
  exact Subgroup.card_subgroup_dvd_card φ.range

/-- Exact count of linearly independent `s`-tuples in `Fin r → ZMod p`. -/
private theorem card_linearIndependent_fin {p r : ℕ} [Fact p.Prime] :
    ∀ s : ℕ, s ≤ r →
      Nat.card {v : Fin s → (Fin r → ZMod p) // LinearIndependent (ZMod p) v} =
        ∏ j ∈ Finset.range s, (p ^ r - p ^ j) := by
  intro s
  induction s with
  | zero =>
    intro _
    have hli0 : LinearIndependent (ZMod p) (Fin.elim0 : Fin 0 → (Fin r → ZMod p)) := by
      rw [Fintype.linearIndependent_iff]
      intro _ _ i
      exact Fin.elim0 i
    have : Unique {v : Fin 0 → (Fin r → ZMod p) // LinearIndependent (ZMod p) v} :=
      ⟨⟨⟨Fin.elim0, hli0⟩⟩, fun x => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_unique]
    simp
  | succ s ih =>
    intro hs
    let V := Fin r → ZMod p
    let T := {v : Fin s → V // LinearIndependent (ZMod p) v}
    let e : {v : Fin (s + 1) → V // LinearIndependent (ZMod p) v} ≃
        Σ v : T, ((Submodule.span (ZMod p) (Set.range v.1) : Set V)ᶜ : Set V) :=
      { toFun := fun w =>
          have hli : LinearIndependent (ZMod p)
              (Fin.snoc (α := fun _ => V) (Fin.init w.1) (w.1 (Fin.last s))) := by
            rw [Fin.snoc_init_self]
            exact w.2
          have hpair := linearIndependent_finSnoc.mp hli
          ⟨⟨Fin.init w.1, hpair.1⟩, ⟨w.1 (Fin.last s), hpair.2⟩⟩
        invFun := fun q =>
          ⟨Fin.snoc (α := fun _ => V) q.1.1 q.2.1, linearIndependent_finSnoc.mpr ⟨q.1.2, q.2.2⟩⟩
        left_inv := fun w => Subtype.ext (Fin.snoc_init_self w.1)
        right_inv := fun ⟨⟨v, hv⟩, ⟨x, hx⟩⟩ => by
          refine Sigma.ext ?_ ?_
          · exact Subtype.ext (Fin.init_snoc (α := fun _ => V) x v)
          · refine (Subtype.heq_iff_coe_eq (fun _ => by simp [Fin.init_snoc])).mpr ?_
            simp [Fin.snoc_last] }
    classical
    let : Fintype T := Fintype.ofFinite T
    have hfib : ∀ v : T,
        Fintype.card ((Submodule.span (ZMod p) (Set.range v.1) : Set V)ᶜ : Set V) =
          p ^ r - p ^ s := by
      intro v
      rw [Fintype.card_compl_set]
      have hcardV : Fintype.card V = p ^ r := by simp [V, ZMod.card]
      have hcardS : Fintype.card (Submodule.span (ZMod p) (Set.range v.1)) = p ^ s := by
        rw [Module.card_eq_pow_finrank (K := ZMod p), finrank_span_eq_card v.2]
        simp [ZMod.card]
      rw [hcardV]
      simpa [SetLike.coe_sort_coe] using congrArg (p ^ r - ·) hcardS
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      ih (by omega), Finset.prod_range_succ]

/-- Automorphism group order `|Aut(Z_p^r)| = |GL_r(F_p)| = ∏_{j < r} (p^r - p^j)`. -/
private theorem card_mulAut_fin_zmod {p r : ℕ} (hp : p.Prime) :
    Nat.card (MulAut (Fin r → Multiplicative (ZMod p))) =
      ∏ j ∈ Finset.range r, (p ^ r - p ^ j) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let V := Fin r → ZMod p
  let G := Fin r → Multiplicative (ZMod p)
  let toAdd : G → V := fun f i => Multiplicative.toAdd (f i)
  let ofAdd : V → G := fun v i => Multiplicative.ofAdd (v i)
  have hto_of : ∀ v : V, toAdd (ofAdd v) = v := fun _ => rfl
  have hof_to : ∀ f : G, ofAdd (toAdd f) = f := fun _ => rfl
  have hof_add : ∀ v₁ v₂ : V, ofAdd (v₁ + v₂) = ofAdd v₁ * ofAdd v₂ := fun _ _ => rfl
  have hto_mul : ∀ f₁ f₂ : G, toAdd (f₁ * f₂) = toAdd f₁ + toAdd f₂ := fun _ _ => rfl
  have hof_zero : ofAdd 0 = 1 := rfl
  have hto_one : toAdd 1 = 0 := rfl
  have hnsmul : ∀ (φ : MulAut G) (m : ℕ) (v : V),
      toAdd (φ (ofAdd (m • v))) = m • toAdd (φ (ofAdd v)) := by
    intro φ m v
    induction m with
    | zero => simp [hof_zero, hto_one]
    | succ m ih =>
      rw [succ_nsmul, hof_add, map_mul, hto_mul, ih, succ_nsmul]
  have hsmul : ∀ (φ : MulAut G) (a : ZMod p) (v : V),
      toAdd (φ (ofAdd (a • v))) = a • toAdd (φ (ofAdd v)) := by
    intro φ a v
    have h1 : a • v = a.val • v := by
      funext i; change a * v i = a.val • v i; rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
    have h2 : a • toAdd (φ (ofAdd v)) = a.val • toAdd (φ (ofAdd v)) := by
      funext i; change a * _ = a.val • _; rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [h1, h2, hnsmul]
  have hsum : ∀ (φ : MulAut G) (s : Finset (Fin r)) (w : Fin r → V),
      toAdd (φ (ofAdd (∑ i ∈ s, w i))) = ∑ i ∈ s, toAdd (φ (ofAdd (w i))) := by
    classical
    intro φ s w
    induction s using Finset.induction_on with
    | empty => simp [hof_zero, hto_one]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, hof_add, map_mul, hto_mul, ih, Finset.sum_insert ha]
  let e : MulAut G ≃ {v : Fin r → V // LinearIndependent (ZMod p) v} :=
    { toFun := fun φ =>
        ⟨fun i => toAdd (φ (ofAdd (Pi.single i (1 : ZMod p)))), by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have h1 : toAdd (φ (ofAdd (∑ i : Fin r, c i • Pi.single i (1 : ZMod p)))) = 0 := by
            rw [hsum]
            simp_rw [hsmul]
            exact hc
          have h2 : φ (ofAdd (∑ i : Fin r, c i • Pi.single i (1 : ZMod p))) = 1 := by
            rw [← hof_to (φ _), h1, hof_zero]
          have h3 : ofAdd (∑ i : Fin r, c i • Pi.single i (1 : ZMod p)) = 1 :=
            φ.injective (by rw [h2, map_one])
          have h4 : (∑ i : Fin r, c i • Pi.single i (1 : ZMod p) : V) = 0 := by
            have := congrArg toAdd h3
            simpa [hto_of, hto_one] using this
          intro i
          have hi := congrFun h4 i
          rw [Finset.sum_apply, Finset.sum_eq_single i] at hi
          · change c i * Pi.single (M := fun _ => ZMod p) i (1 : ZMod p) i = 0 at hi
            simpa using hi
          · intro j _ hji
            change c j * Pi.single (M := fun _ => ZMod p) j (1 : ZMod p) i = 0
            rw [Pi.single_eq_of_ne hji.symm, mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h⟩
      invFun := fun ⟨v, hv⟩ =>
        let ψ : G →* G :=
          { toFun := fun f => ofAdd (∑ i : Fin r, toAdd f i • v i)
            map_one' := by
              have h0 : (∑ i : Fin r, toAdd 1 i • v i) = 0 :=
                Finset.sum_eq_zero fun i _ => by
                  change (0 : ZMod p) • v i = 0
                  exact zero_smul _ _
              rw [h0, hof_zero]
            map_mul' := fun f₁ f₂ => by
              rw [← hof_add, ← Finset.sum_add_distrib]
              congr 1
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [hto_mul, Pi.add_apply, add_smul] }
        have hψ_inj : Function.Injective ψ := by
          rw [injective_iff_map_eq_one']
          intro f
          constructor
          · intro hf
            have h0 : (∑ i : Fin r, toAdd f i • v i) = 0 := by
              have := congrArg toAdd hf
              simpa [ψ, hto_of, hto_one] using this
            have hc := Fintype.linearIndependent_iff.mp hv _ h0
            funext i
            exact Multiplicative.toAdd.injective (hc i)
          · intro h; rw [h, map_one]
        MulEquiv.ofBijective ψ (Finite.injective_iff_bijective.mp hψ_inj)
      left_inv := fun φ => by
        apply MulEquiv.ext
        intro f
        have hdecomp : toAdd f = ∑ i : Fin r, toAdd f i • Pi.single i (1 : ZMod p) := by
          funext j
          simp [Finset.sum_apply, Pi.single_apply]
        have h1 : toAdd (φ f) = ∑ i : Fin r, toAdd f i • toAdd (φ (ofAdd (Pi.single i 1))) := by
          conv_lhs => rw [← hof_to f, hdecomp]
          rw [hsum]
          simp_rw [hsmul]
        change ofAdd (∑ i : Fin r, toAdd f i • toAdd (φ (ofAdd (Pi.single i 1)))) = φ f
        rw [← h1, hof_to]
      right_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext
        funext i
        change ∑ j : Fin r, (Pi.single (M := fun _ => ZMod p) i (1 : ZMod p) j) • v j = v i
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi }
  rw [Nat.card_congr e, card_linearIndependent_fin r le_rfl]

/-- Any noncyclic finite abelian `p`-group has at least `p^2` elements of order dividing `p`. -/
private theorem prime_sq_le_card_pow_p_eq_one_of_abelian_not_isCyclic {p : ℕ} (hp : p.Prime)
    {A : Type*} [Group A] [Fintype A] (hA : IsPGroup p A) (hcomm : IsMulCommutative A)
    (hnc : ¬ IsCyclic A) :
    p ^ 2 ≤ Nat.card {x : A // x ^ p = 1} := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let : CommGroup A := { ‹Group A› with mul_comm := hcomm.is_comm.comm }
  obtain ⟨ι, hfin, n, hn_gt, ⟨eA⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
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
    have hincl_inj : Function.Injective incl := fun x y hxy => by
      simpa [incl] using congrFun hxy i
    have hpg_i : IsPGroup p (Multiplicative (ZMod (n i))) :=
      hA.of_injective (eA.symm.toMonoidHom.comp incl) (eA.symm.injective.comp hincl_inj)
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
  have hrank_ge2 : 2 ≤ Fintype.card ι := by
    by_contra hlt2
    push Not at hlt2
    interval_cases hι : Fintype.card ι
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
      have : Subsingleton ((i : ι) → Multiplicative (ZMod (n i))) :=
        ⟨fun f g => funext fun i => isEmptyElim i⟩
      exact hnc ((isCyclic_iff_of_mulEquiv eA).mpr inferInstance)
    · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hι
      let e1 : ((i : ι) → Multiplicative (ZMod (n i))) ≃* Multiplicative (ZMod (n i₀)) :=
        { toFun := fun f => f i₀
          invFun := fun x i =>
            cast (congrArg (fun j => Multiplicative (ZMod (n j))) (hi₀ i).symm) x
          left_inv := fun f => by funext i; rw [hi₀ i]; rfl
          right_inv := fun _ => by simp
          map_mul' := fun _ _ => rfl }
      exact hnc ((isCyclic_iff_of_mulEquiv (eA.trans e1)).mpr inferInstance)
  have htor_zmod : ∀ {c : ℕ}, 1 ≤ c →
      p ≤ Nat.card {x : Multiplicative (ZMod (p ^ c)) // x ^ p = 1} := by
    intro c hc
    have : NeZero (p ^ c) := ⟨pow_ne_zero c hp.ne_zero⟩
    have hmul : p * p ^ (c - 1) = p ^ c := by rw [← pow_succ', Nat.sub_add_cancel hc]
    let f : ZMod p → {x : Multiplicative (ZMod (p ^ c)) // x ^ p = 1} := fun a =>
      ⟨Multiplicative.ofAdd ((a.val * p ^ (c - 1) : ℕ) : ZMod (p ^ c)), by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul]
        rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        have : p * (a.val * p ^ (c - 1)) = p ^ c * a.val := by rw [← hmul]; ring
        rw [this]
        exact dvd_mul_right _ _⟩
    have hfinj : Function.Injective f := by
      intro a₁ a₂ h
      have h1 := congrArg (fun q => (Multiplicative.toAdd q.1).val) h
      have hlt : ∀ a : ZMod p, a.val * p ^ (c - 1) < p ^ c := fun a => by
        rw [← hmul]
        exact Nat.mul_lt_mul_of_pos_right a.val_lt (pow_pos hp.pos _)
      simp only [f, toAdd_ofAdd, ZMod.val_natCast_of_lt (hlt _)] at h1
      exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) h1)
    have hle := Nat.card_le_card_of_injective f hfinj
    simpa [Nat.card_eq_fintype_card, ZMod.card] using hle
  let eTor : {v : A // v ^ p = 1} ≃
      ((i : ι) → {x : Multiplicative (ZMod (n i)) // x ^ p = 1}) :=
    { toFun := fun v i => ⟨(eA v.1) i, by
        have h := congrFun (by rw [← map_pow, v.2, map_one] : (eA v.1) ^ p = 1) i
        simpa using h⟩
      invFun := fun f => ⟨eA.symm (fun i => (f i).1), by
        apply eA.injective
        rw [map_pow, MulEquiv.apply_symm_apply, map_one]
        funext i
        exact (f i).2⟩
      left_inv := fun v => Subtype.ext (eA.symm_apply_apply v.1)
      right_inv := fun f => funext fun i => Subtype.ext (congrFun (eA.apply_symm_apply _) i) }
  rw [Nat.card_congr eTor, Nat.card_pi]
  have hge_prod : ∏ _i : ι, p ≤
      ∏ i : ι, Nat.card {x : Multiplicative (ZMod (n i)) // x ^ p = 1} := by
    refine Finset.prod_le_prod ?_
    intro i _
    obtain ⟨e, he1, hni⟩ := hni_pow i
    rw [hni]
    exact htor_zmod he1
  rw [Finset.prod_const, Finset.card_univ] at hge_prod
  exact (Nat.pow_le_pow_right hp.pos hrank_ge2).trans hge_prod

/-- Construct a `Z_p × Z_p` isomorphism from two commuting order-`p` elements generating a
subgroup of order `p^2`. -/
private noncomputable def mulEquivElemAbTwo {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = p ^ 2) (x y : G)
    (hxp : x ^ p = 1) (hyp : y ^ p = 1) (hcomm : x * y = y * x)
    (hx1 : x ≠ 1) (hy_not : y ∉ Subgroup.zpowers x) :
    Multiplicative (ZMod p) × Multiplicative (ZMod p) ≃* G := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let : Fintype G := Fintype.ofFinite G
  have hx_ord : orderOf x = p := by
    have hdvd : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one hxp
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) hx1
    · exact hp'
  let f : (Multiplicative (ZMod p) × Multiplicative (ZMod p)) →* G :=
    { toFun := fun g => x ^ (Multiplicative.toAdd g.1).val * y ^ (Multiplicative.toAdd g.2).val
      map_one' := by simp [ZMod.val_zero]
      map_mul' := fun g₁ g₂ => by
        have hx : x ^ (Multiplicative.toAdd (g₁.1 * g₂.1)).val =
            x ^ (Multiplicative.toAdd g₁.1).val * x ^ (Multiplicative.toAdd g₂.1).val := by
          change x ^ (Multiplicative.toAdd g₁.1 + Multiplicative.toAdd g₂.1).val = _
          rw [ZMod.val_add]
          exact pow_add_mod_of_pow_eq_one_aux hxp _ _
        have hy : y ^ (Multiplicative.toAdd (g₁.2 * g₂.2)).val =
            y ^ (Multiplicative.toAdd g₁.2).val * y ^ (Multiplicative.toAdd g₂.2).val := by
          change y ^ (Multiplicative.toAdd g₁.2 + Multiplicative.toAdd g₂.2).val = _
          rw [ZMod.val_add]
          exact pow_add_mod_of_pow_eq_one_aux hyp _ _
        have hcomm_pow : ∀ a b : ℕ, x ^ a * y ^ b = y ^ b * x ^ a := fun a b =>
          Commute.pow_pow hcomm a b
        change x ^ (Multiplicative.toAdd (g₁.1 * g₂.1)).val *
            y ^ (Multiplicative.toAdd (g₁.2 * g₂.2)).val = _
        rw [hx, hy]
        calc x ^ (Multiplicative.toAdd g₁.1).val * x ^ (Multiplicative.toAdd g₂.1).val *
              (y ^ (Multiplicative.toAdd g₁.2).val * y ^ (Multiplicative.toAdd g₂.2).val)
            = x ^ (Multiplicative.toAdd g₁.1).val *
              (x ^ (Multiplicative.toAdd g₂.1).val * y ^ (Multiplicative.toAdd g₁.2).val) *
              y ^ (Multiplicative.toAdd g₂.2).val := by group
          _ = x ^ (Multiplicative.toAdd g₁.1).val *
              (y ^ (Multiplicative.toAdd g₁.2).val * x ^ (Multiplicative.toAdd g₂.1).val) *
              y ^ (Multiplicative.toAdd g₂.2).val := by rw [hcomm_pow]
          _ = _ := by group }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_one']
    intro g
    constructor
    · intro hfg
      change x ^ (Multiplicative.toAdd g.1).val * y ^ (Multiplicative.toAdd g.2).val = 1 at hfg
      set a := Multiplicative.toAdd g.1
      set b := Multiplicative.toAdd g.2
      have hb0 : b = 0 := by
        by_contra hbne
        have hyb : y ^ b.val = x ^ (-(a.val : ℤ)) := by
          rw [zpow_neg, zpow_natCast]
          calc y ^ b.val = (x ^ a.val)⁻¹ * (x ^ a.val * y ^ b.val) := by group
            _ = (x ^ a.val)⁻¹ := by rw [hfg, mul_one]
        let t := (b⁻¹).val
        have htb : (t * b.val) % p = 1 := by
          have h1 : b⁻¹ * b = 1 := inv_mul_cancel₀ hbne
          have hv := congrArg ZMod.val h1
          rw [ZMod.val_mul, ZMod.val_one] at hv
          exact hv
        have hy_eq : y = (y ^ b.val) ^ t := by
          rw [← pow_mul, mul_comm, ← pow_mod_of_pow_eq_one hyp (t * b.val), htb, pow_one]
        apply hy_not
        refine ⟨-(a.val : ℤ) * (t : ℤ), ?_⟩
        change x ^ (-(a.val : ℤ) * (t : ℤ)) = y
        rw [zpow_mul, zpow_natCast, ← hyb, ← hy_eq]
      have ha0 : a = 0 := by
        rw [hb0, ZMod.val_zero, pow_zero, mul_one] at hfg
        exact zmod_eq_zero_of_pow_eq_one hx_ord hfg
      exact Prod.ext (Multiplicative.toAdd.injective ha0) (Multiplicative.toAdd.injective hb0)
    · intro h; rw [h, map_one]
  have hcard_eq : Fintype.card (Multiplicative (ZMod p) × Multiplicative (ZMod p)) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card (α := G), hcard]
    simp [ZMod.card, sq]
  exact MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩)

/-- Any noncyclic finite abelian `p`-group contains a subgroup isomorphic to `Z_p × Z_p`. -/
private theorem exists_elemAb_two_of_abelian_not_isCyclic {p : ℕ} (hp : p.Prime)
    {A : Type*} [Group A] [Fintype A] (hA : IsPGroup p A) (hcomm : IsMulCommutative A)
    (hnc : ¬ IsCyclic A) :
    ∃ E : Subgroup A, Nonempty (E ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hge := prime_sq_le_card_pow_p_eq_one_of_abelian_not_isCyclic hp hA hcomm hnc
  let Ω : Subgroup A :=
    { carrier := {x : A | x ^ p = 1}
      one_mem' := one_pow p
      mul_mem' := fun {a b} ha hb => by
        change (a * b) ^ p = 1
        rw [Commute.mul_pow (hcomm.is_comm.comm a b) p, ha, hb, one_mul]
      inv_mem' := fun {a} ha => by
        change a⁻¹ ^ p = 1
        rw [inv_pow, ha, inv_one] }
  have hΩ_card : p ^ 2 ≤ Nat.card Ω := hge
  have hΩ_gt1 : 1 < Nat.card Ω := by
    have : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
    omega
  have hΩ_nt : Nontrivial Ω := (Finite.one_lt_card_iff_nontrivial).mp hΩ_gt1
  obtain ⟨x, hx1⟩ := exists_ne (1 : Ω)
  have hx1' : x.1 ≠ 1 := fun h => hx1 (Subtype.ext h)
  have hxp : x.1 ^ p = 1 := x.2
  have hx_ord : orderOf x.1 = p := by
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hxp) with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) hx1'
    · exact hp'
  have hzp_lt : Nat.card (Subgroup.zpowers x.1) < Nat.card Ω := by
    rw [Nat.card_zpowers, hx_ord]
    have : p < p ^ 2 := by nlinarith [hp.two_le]
    omega
  have hex_y : ∃ y : Ω, y.1 ∉ Subgroup.zpowers x.1 := by
    by_contra hall
    push Not at hall
    have hle : Ω ≤ Subgroup.zpowers x.1 := fun g hg => hall ⟨g, hg⟩
    have := Subgroup.card_le_of_le hle
    omega
  obtain ⟨y, hy_not⟩ := hex_y
  have hyp : y.1 ^ p = 1 := y.2
  let E : Subgroup A := Subgroup.zpowers x.1 ⊔ Subgroup.zpowers y.1
  have hE_eq : ∀ g : A, g ∈ E ↔ ∃ a b : ZMod p, g = x.1 ^ a.val * y.1 ^ b.val := by
    intro g
    constructor
    · intro hg
      let S : Subgroup A :=
        { carrier := {w : A | ∃ a b : ZMod p, w = x.1 ^ a.val * y.1 ^ b.val}
          one_mem' := ⟨0, 0, by simp [ZMod.val_zero]⟩
          mul_mem' := by
            rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
            refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
            rw [ZMod.val_add, ZMod.val_add,
              pow_add_mod_of_pow_eq_one_aux hxp, pow_add_mod_of_pow_eq_one_aux hyp]
            have hc : x.1 ^ a₂.val * y.1 ^ b₁.val = y.1 ^ b₁.val * x.1 ^ a₂.val :=
              Commute.pow_pow (hcomm.is_comm.comm x.1 y.1) _ _
            calc x.1 ^ a₁.val * y.1 ^ b₁.val * (x.1 ^ a₂.val * y.1 ^ b₂.val)
                = x.1 ^ a₁.val * (y.1 ^ b₁.val * x.1 ^ a₂.val) * y.1 ^ b₂.val := by group
              _ = x.1 ^ a₁.val * (x.1 ^ a₂.val * y.1 ^ b₁.val) * y.1 ^ b₂.val := by rw [← hc]
              _ = _ := by group
          inv_mem' := by
            rintro _ ⟨a, b, rfl⟩
            refine ⟨-a, -b, ?_⟩
            have hxa : x.1 ^ (-a).val = (x.1 ^ a.val)⁻¹ := by
              apply eq_inv_of_mul_eq_one_left
              rw [← pow_add, ← pow_mod_of_pow_eq_one hxp, ← ZMod.val_add, neg_add_cancel,
                ZMod.val_zero, pow_zero]
            have hyb : y.1 ^ (-b).val = (y.1 ^ b.val)⁻¹ := by
              apply eq_inv_of_mul_eq_one_left
              rw [← pow_add, ← pow_mod_of_pow_eq_one hyp, ← ZMod.val_add, neg_add_cancel,
                ZMod.val_zero, pow_zero]
            rw [hxa, hyb, mul_inv_rev,
              (Commute.pow_pow (hcomm.is_comm.comm x.1 y.1) a.val b.val).inv_left.inv_right.eq] }
      have hsub : E ≤ S := by
        refine sup_le ?_ ?_
        · rw [Subgroup.zpowers_le]
          exact ⟨1, 0, by simp [ZMod.val_one, ZMod.val_zero]⟩
        · rw [Subgroup.zpowers_le]
          exact ⟨0, 1, by simp [ZMod.val_one, ZMod.val_zero]⟩
      exact hsub hg
    · rintro ⟨a, b, rfl⟩
      have hxE : x.1 ∈ E := (le_sup_left : Subgroup.zpowers x.1 ≤ E) (Subgroup.mem_zpowers x.1)
      have hyE : y.1 ∈ E := (le_sup_right : Subgroup.zpowers y.1 ≤ E) (Subgroup.mem_zpowers y.1)
      exact E.mul_mem (E.pow_mem hxE a.val) (E.pow_mem hyE b.val)
  have hE_card : Nat.card E = p ^ 2 := by
    let φ : ZMod p × ZMod p → E := fun q =>
      ⟨x.1 ^ q.1.val * y.1 ^ q.2.val, (hE_eq _).mpr ⟨q.1, q.2, rfl⟩⟩
    have hsurj : Function.Surjective φ := by
      rintro ⟨g, hg⟩
      obtain ⟨a, b, rfl⟩ := (hE_eq g).mp hg
      exact ⟨(a, b), rfl⟩
    have hinj : Function.Injective φ := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have h1 : x.1 ^ a₁.val * y.1 ^ b₁.val = x.1 ^ a₂.val * y.1 ^ b₂.val :=
        congrArg Subtype.val h
      have hdiff : x.1 ^ (a₁ - a₂).val * y.1 ^ (b₁ - b₂).val = 1 := by
        have hxa : x.1 ^ (a₁ - a₂).val = x.1 ^ a₁.val * (x.1 ^ a₂.val)⁻¹ := by
          rw [sub_eq_add_neg, ZMod.val_add, pow_add_mod_of_pow_eq_one_aux hxp]
          congr 1
          apply eq_inv_of_mul_eq_one_left
          rw [← pow_add, ← pow_mod_of_pow_eq_one hxp, ← ZMod.val_add, neg_add_cancel,
            ZMod.val_zero, pow_zero]
        have hyb : y.1 ^ (b₁ - b₂).val = y.1 ^ b₁.val * (y.1 ^ b₂.val)⁻¹ := by
          rw [sub_eq_add_neg, ZMod.val_add, pow_add_mod_of_pow_eq_one_aux hyp]
          congr 1
          apply eq_inv_of_mul_eq_one_left
          rw [← pow_add, ← pow_mod_of_pow_eq_one hyp, ← ZMod.val_add, neg_add_cancel,
            ZMod.val_zero, pow_zero]
        rw [hxa, hyb]
        have hc : (x.1 ^ a₂.val)⁻¹ * y.1 ^ b₁.val = y.1 ^ b₁.val * (x.1 ^ a₂.val)⁻¹ :=
          (Commute.pow_pow (hcomm.is_comm.comm x.1 y.1) _ _).inv_left.eq
        calc x.1 ^ a₁.val * (x.1 ^ a₂.val)⁻¹ * (y.1 ^ b₁.val * (y.1 ^ b₂.val)⁻¹)
            = x.1 ^ a₁.val * ((x.1 ^ a₂.val)⁻¹ * y.1 ^ b₁.val) * (y.1 ^ b₂.val)⁻¹ := by group
          _ = (x.1 ^ a₁.val * y.1 ^ b₁.val) * (x.1 ^ a₂.val)⁻¹ * (y.1 ^ b₂.val)⁻¹ := by
            rw [hc]; group
          _ = (x.1 ^ a₂.val * y.1 ^ b₂.val) * (x.1 ^ a₂.val)⁻¹ * (y.1 ^ b₂.val)⁻¹ := by rw [h1]
          _ = x.1 ^ a₂.val * (y.1 ^ b₂.val * (x.1 ^ a₂.val)⁻¹) * (y.1 ^ b₂.val)⁻¹ := by group
          _ = x.1 ^ a₂.val * ((x.1 ^ a₂.val)⁻¹ * y.1 ^ b₂.val) * (y.1 ^ b₂.val)⁻¹ := by
            rw [(Commute.pow_pow (hcomm.is_comm.comm x.1 y.1) _ _).inv_left.eq]
          _ = 1 := by group
      have hb_eq : b₁ = b₂ := by
        by_contra hne
        have hsub_ne : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hne
        have hyb : y.1 ^ (b₁ - b₂).val = x.1 ^ (-((a₁ - a₂).val : ℤ)) := by
          rw [zpow_neg, zpow_natCast]
          calc y.1 ^ (b₁ - b₂).val = (x.1 ^ (a₁ - a₂).val)⁻¹ *
                (x.1 ^ (a₁ - a₂).val * y.1 ^ (b₁ - b₂).val) := by group
            _ = (x.1 ^ (a₁ - a₂).val)⁻¹ := by rw [hdiff, mul_one]
        let t := ((b₁ - b₂)⁻¹).val
        have htb : (t * (b₁ - b₂).val) % p = 1 := by
          have hinv : (b₁ - b₂)⁻¹ * (b₁ - b₂) = 1 := inv_mul_cancel₀ hsub_ne
          have hv := congrArg ZMod.val hinv
          rw [ZMod.val_mul, ZMod.val_one] at hv
          exact hv
        have hy_eq : y.1 = (y.1 ^ (b₁ - b₂).val) ^ t := by
          rw [← pow_mul, mul_comm, ← pow_mod_of_pow_eq_one hyp (t * (b₁ - b₂).val), htb, pow_one]
        apply hy_not
        refine ⟨-((a₁ - a₂).val : ℤ) * (t : ℤ), ?_⟩
        change x.1 ^ (-((a₁ - a₂).val : ℤ) * (t : ℤ)) = y.1
        rw [zpow_mul, zpow_natCast, ← hyb, ← hy_eq]
      have ha_eq : a₁ = a₂ := by
        rw [hb_eq, sub_self, ZMod.val_zero, pow_zero, mul_one] at hdiff
        exact sub_eq_zero.mp (zmod_eq_zero_of_pow_eq_one hx_ord hdiff)
      exact Prod.ext ha_eq hb_eq
    rw [← Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card,
      Fintype.card_prod, ZMod.card, sq]
  let xE : E := ⟨x.1, (le_sup_left : Subgroup.zpowers x.1 ≤ E) (Subgroup.mem_zpowers x.1)⟩
  let yE : E := ⟨y.1, (le_sup_right : Subgroup.zpowers y.1 ≤ E) (Subgroup.mem_zpowers y.1)⟩
  have hE_iso : Multiplicative (ZMod p) × Multiplicative (ZMod p) ≃* E :=
    mulEquivElemAbTwo hp hE_card xE yE
      (Subtype.ext (by change x.1 ^ p = 1; exact hxp))
      (Subtype.ext (by change y.1 ^ p = 1; exact hyp))
      (Subtype.ext (hcomm.is_comm.comm x.1 y.1))
      (fun h => hx1' (congrArg Subtype.val h))
      (by rintro ⟨k, hk⟩; exact hy_not ⟨k, congrArg Subtype.val hk⟩)
  exact ⟨E, ⟨hE_iso.symm⟩⟩

/-! ### Normal `Z_2^3` lower bound -/

/-- If a finite `2`-group `P` has a normal subgroup isomorphic to `Z_2^3`, then
`137 / 32 ≤ gaussFun P`. -/
theorem pgroup_normal_elemAb_three_gaussFun_ge {P : Type*} [Group P] [Fintype P]
    (hP : IsPGroup 2 P) (E : Subgroup P) [hEnorm : E.Normal]
    (hE : Nonempty (E ≃* (Fin 3 → Multiplicative (ZMod 2)))) :
    (137 : ℚ) / 32 ≤ gaussFun P := by
  classical
  obtain ⟨eE⟩ := hE
  let C : Subgroup P := Subgroup.centralizer (E : Set P)
  have hEcomm : IsMulCommutative E := isMulCommutative_of_mulEquiv eE.symm inferInstance
  have hEC : E ≤ C := by
    intro x hx y hy
    have h := hEcomm.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩
    exact congrArg Subtype.val h
  have hidx_dvd_aut : C.index ∣ Nat.card (MulAut E) := index_centralizer_dvd_card_mulAut E
  have haut_card : Nat.card (MulAut E) = 168 := by
    rw [card_mulAut_congr eE, card_mulAut_fin_zmod (p := 2) (r := 3) Nat.prime_two]
    decide
  rw [haut_card] at hidx_dvd_aut
  obtain ⟨k, hk⟩ := hP.index C
  have hidx_le8 : C.index ≤ 8 := by
    rw [hk] at hidx_dvd_aut ⊢
    by_contra hgt
    have hk4 : 4 ≤ k := by
      by_contra hlt4
      have : k ≤ 3 := by omega
      have : 2 ^ k ≤ 8 := by
        calc 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) this
          _ = 8 := by norm_num
      omega
    have h16 : 16 ∣ 168 := (Nat.pow_dvd_pow 2 hk4).trans hidx_dvd_aut
    exact absurd h16 (by decide)
  have hEcard : Nat.card E = 8 := by
    rw [Nat.card_congr eE.toEquiv, Nat.card_eq_fintype_card, Fintype.card_pi]
    decide
  have hC_ge8 : 8 ≤ Fintype.card C := by
    rw [← Nat.card_eq_fintype_card, ← hEcard]
    exact Subgroup.card_le_of_le hEC
  have hP_eq : Fintype.card P = Fintype.card C * C.index := by
    rw [← Nat.card_eq_fintype_card (α := P), ← Nat.card_eq_fintype_card (α := C)]
    exact (Subgroup.card_mul_index C).symm
  let EC : Subgroup C := E.subgroupOf C
  have hEC_cent : EC ≤ Subgroup.center C := by
    rintro ⟨x, hxC⟩ hxEC
    rw [Subgroup.mem_center_iff]
    rintro ⟨c, hcC⟩
    exact Subtype.ext (hcC x hxEC).symm
  have hEC_iso : Nonempty ((Fin 3 → Multiplicative (ZMod 2)) ≃* EC) :=
    ⟨eE.symm.trans (Subgroup.subgroupOfEquivOfLe hEC).symm⟩
  have hC_ab := noncyclic_abelian_sum_ge_of_central_elemAb (p := 2) (r := 3)
    Nat.prime_two (by decide) (hP.to_subgroup C) EC hEC_cent hEC_iso
  have hconst : ∑ s ∈ Finset.Icc 1 (3 - 1), ∏ j ∈ Finset.Icc 1 s, (2 ^ 3 - 2 ^ j) = 30 := by
    decide
  rw [hconst] at hC_ab
  have hC_nc : 30 * (Fintype.card C - 1) ≤ noncyclicGaussSum C := by
    rw [mul_comm]
    refine hC_ab.trans ?_
    unfold noncyclicGaussSum
    refine Finset.sum_le_sum_of_subset ?_
    intro K hK
    rw [Finset.mem_filter] at hK ⊢
    exact ⟨Finset.mem_univ _, hK.2.1⟩
  have hP_nc : 30 * (Fintype.card C - 1) ≤ noncyclicGaussSum P :=
    hC_nc.trans (noncyclicGaussSum_subgroup_le C)
  have hP_le : Fintype.card P ≤ 8 * Fintype.card C := by
    rw [hP_eq, mul_comm]
    exact Nat.mul_le_mul_right _ hidx_le8
  rw [gaussFun_eq_one_add]
  have hP_pos : (0 : ℚ) < (Fintype.card P : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [show (137 : ℚ) / 32 = 1 + 105 / 32 by norm_num]
  refine (add_le_add_iff_left (1 : ℚ)).mpr ?_
  rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 32) hP_pos]
  have hnc_q : (30 : ℚ) * ((Fintype.card C : ℚ) - 1) ≤ (noncyclicGaussSum P : ℚ) := by
    have h1 : 1 ≤ Fintype.card C := by omega
    have := Nat.cast_le (α := ℚ).mpr hP_nc
    rw [Nat.cast_mul, Nat.cast_sub h1] at this
    simpa using this
  have hP_le_q : (Fintype.card P : ℚ) ≤ 8 * (Fintype.card C : ℚ) := by exact_mod_cast hP_le
  have hC_ge8_q : (8 : ℚ) ≤ (Fintype.card C : ℚ) := by exact_mod_cast hC_ge8
  nlinarith

/-! ### Elementary arithmetic in `(ZMod (p ^ m))ˣ` and classification without normal `Z_p × Z_p` -/

/-- If `p` is an odd prime, `m ≥ 2`, and `r : ZMod (p ^ m)` satisfies `r ^ p = 1`, then
`p ^ (m - 1) ∣ (r - 1).val` (equivalently `r = 1 + t * p ^ (m - 1)`). -/
private theorem odd_prime_pow_eq_one_sub_dvd {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : 2 ≤ m) {r : ZMod (p ^ m)} (hrp : r ^ p = 1) :
    p ^ (m - 1) ∣ (r - 1).val := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  set d := (r - 1).val
  have hr_eq : r = 1 + (d : ZMod (p ^ m)) := by
    rw [ZMod.natCast_zmod_val]; ring
  by_cases hd0 : d = 0
  · simp [hd0]
  -- First show `p ∣ d`: in `(ZMod p)ˣ`, `proj r` has order dividing both `p` and `p - 1`.
  let proj : ZMod (p ^ m) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  have hproj_pow : (proj r) ^ p = 1 := by rw [← map_pow, hrp, map_one]
  have hproj_ne0 : proj r ≠ 0 := fun h0 => by
    rw [h0, zero_pow hp.ne_zero] at hproj_pow
    exact zero_ne_one hproj_pow
  let u : (ZMod p)ˣ := Units.mk0 (proj r) hproj_ne0
  have hu_p : u ^ p = 1 := Units.ext (by simpa [u] using hproj_pow)
  have hu_pm1 : u ^ (p - 1) = 1 := by
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    simpa [hcard] using pow_card_eq_one (x := u)
  have hu_one : u = 1 := by
    have hd1 : orderOf u ∣ p := orderOf_dvd_of_pow_eq_one hu_p
    have hd2 : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pm1
    have hcop : Nat.Coprime p (p - 1) := by
      have : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
      rw [← this, Nat.coprime_comm]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    have h1 : orderOf u = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
    exact orderOf_eq_one_iff.mp h1
  have hproj_r : proj r = 1 := congrArg Units.val hu_one
  have hp_dvd_d : p ∣ d := by
    have h0 : proj (r - 1) = 0 := by rw [map_sub, hproj_r, map_one, sub_self]
    rw [← ZMod.natCast_zmod_val (r - 1), map_natCast, ZMod.natCast_eq_zero_iff] at h0
    exact h0
  -- Take the maximal `v ∈ Icc 1 (m - 1)` with `p ^ v ∣ d`.
  let S : Finset ℕ := (Finset.Icc 1 (m - 1)).filter (fun v => p ^ v ∣ d)
  have h1S : 1 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, by omega⟩, by simpa using hp_dvd_d⟩
  obtain ⟨v, hvS, hvmax⟩ := S.exists_max_image id ⟨1, h1S⟩
  rw [Finset.mem_filter, Finset.mem_Icc] at hvS
  have hv_ge1 : 1 ≤ v := hvS.1.1
  have hv_le_m1 : v ≤ m - 1 := hvS.1.2
  have hv_dvd : p ^ v ∣ d := hvS.2
  by_cases hveq : v = m - 1
  · rwa [hveq] at hv_dvd
  exfalso
  have hv1_le_m1 : v + 1 ≤ m - 1 := by omega
  have hv2_le : v + 2 ≤ m := by omega
  let t := d / p ^ v
  have hd_eq : d = p ^ v * t := (Nat.mul_div_cancel' hv_dvd).symm
  have ht_not_dvd : ¬ p ∣ t := by
    intro hpt
    have hpow : p ^ (v + 1) ∣ d := by
      rw [hd_eq, pow_succ]
      exact Nat.mul_dvd_mul_left (p ^ v) hpt
    have hv1S : v + 1 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hv1_le_m1⟩, hpow⟩
    have := hvmax (v + 1) hv1S
    dsimp only [id] at this
    omega
  -- Reduce `r ^ p = 1` modulo `p ^ (v + 2)`.
  have hdvd_mod : p ^ (v + 2) ∣ (1 + d) ^ p - 1 := by
    have hcast : ((1 + d : ℕ) : ZMod (p ^ m)) ^ p = (1 : ZMod (p ^ m)) := by
      simpa [hr_eq, Nat.cast_add, Nat.cast_one] using hrp
    rw [← Nat.cast_pow] at hcast
    have h1_le : 1 ≤ (1 + d) ^ p := Nat.one_le_pow _ _ (by omega)
    have hsub0 : (((1 + d) ^ p - 1 : ℕ) : ZMod (p ^ m)) = 0 := by
      rw [Nat.cast_sub h1_le, hcast, Nat.cast_one, sub_self]
    exact (Nat.pow_dvd_pow p hv2_le).trans ((ZMod.natCast_eq_zero_iff _ _).mp hsub0)
  have hexp : (1 + d) ^ p = ∑ k ∈ Finset.range (p + 1), d ^ k * p.choose k := by
    have h := add_pow d 1 p
    rw [add_comm] at h
    simpa only [one_pow, mul_one, Nat.cast_id] using h
  have hsplit : ∑ k ∈ Finset.range (p + 1), d ^ k * p.choose k =
      1 + p * d + ∑ k ∈ Finset.Icc 2 p, d ^ k * p.choose k := by
    have hrange : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Icc 2 p)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      have := hp.two_le
      omega
    rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp [Nat.choose_zero_right, Nat.choose_one_right]
    ring
  rw [hsplit] at hexp
  have htail_dvd : p ^ (v + 2) ∣ ∑ k ∈ Finset.Icc 2 p, d ^ k * p.choose k := by
    refine Finset.dvd_sum ?_
    intro k hk
    rw [Finset.mem_Icc] at hk
    by_cases hkp : k = p
    · rw [hkp]
      have h3 : 3 ≤ p := by have := hp.two_le; omega
      have hle : v + 2 ≤ v * p := by nlinarith
      have hdp : p ^ (v * p) ∣ d ^ p := by
        rw [pow_mul]; exact pow_dvd_pow_of_dvd hv_dvd p
      exact ((Nat.pow_dvd_pow p hle).trans hdp).trans (dvd_mul_right _ _)
    · have hch : p ∣ p.choose k := hp.dvd_choose_self (by omega) (by omega)
      have hle : v + 1 ≤ v * k := by nlinarith [hk.1]
      have hdk : p ^ (v + 1) ∣ d ^ k := by
        refine (Nat.pow_dvd_pow p hle).trans ?_
        rw [pow_mul]
        exact pow_dvd_pow_of_dvd hv_dvd k
      have hmul : p ^ (v + 1) * p = p ^ (v + 2) := by rw [← pow_succ]
      rw [← hmul]
      exact Nat.mul_dvd_mul hdk hch
  have hsub_eq : (1 + d) ^ p - 1 = p * d + ∑ k ∈ Finset.Icc 2 p, d ^ k * p.choose k := by
    omega
  rw [hsub_eq] at hdvd_mod
  have hpd_dvd : p ^ (v + 2) ∣ p * d := (Nat.dvd_add_left htail_dvd).mp hdvd_mod
  rw [hd_eq] at hpd_dvd
  have hrewrite : p * (p ^ v * t) = p ^ (v + 1) * t := by rw [pow_succ']; ring
  have hpow2 : p ^ (v + 2) = p ^ (v + 1) * p := by rw [pow_succ]
  rw [hrewrite, hpow2] at hpd_dvd
  have hpt : p ∣ t := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (v + 1))).mp hpd_dvd
  exact ht_not_dvd hpt

/-- Solutions to `r ^ 2 = 1` in `ZMod (2 ^ m)` for `m ≥ 3` are `{1, 1 + 2^(m-1), -1, -1 + 2^(m-1)}`. -/
private theorem zmod_two_pow_sq_eq_one_cases {m : ℕ} (hm : 3 ≤ m) {r : ZMod (2 ^ m)}
    (hr : r ^ 2 = 1) :
    r = 1 ∨ r = 1 + ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) ∨
      r = -1 ∨ r = -1 + ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have h2m : 2 * 2 ^ (m - 1) = 2 ^ m := by rw [← pow_succ']; congr 1; omega
  have h2m2 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
  have hmul0 : (r - 1) * (r + 1) = 0 := by
    calc (r - 1) * (r + 1) = r ^ 2 - 1 := by ring
      _ = 0 := by rw [hr, sub_self]
  have hrodd : r.val % 2 = 1 := by
    by_contra heven
    have h2r : 2 ∣ r.val := Nat.dvd_of_mod_eq_zero (by omega)
    let proj : ZMod (2 ^ m) →+* ZMod 2 :=
      ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)
    have hpr : proj r = 0 := by
      rw [← ZMod.natCast_zmod_val r, map_natCast, ZMod.natCast_eq_zero_iff]
      exact h2r
    have h10 : (0 : ZMod 2) = 1 := by
      calc (0 : ZMod 2) = (proj r) ^ 2 := by rw [hpr]; norm_num
        _ = proj (r ^ 2) := (map_pow proj r 2).symm
        _ = 1 := by rw [hr, map_one]
    exact zero_ne_one h10
  have hdvd : 2 ^ m ∣ (r.val - 1) * (r.val + 1) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r.val),
      Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    exact hmul0
  set k := r.val / 2
  have hrval : r.val = 2 * k + 1 := by omega
  have hfac : (r.val - 1) * (r.val + 1) = 4 * (k * (k + 1)) := by
    rw [hrval]
    have : 2 * k + 1 - 1 = 2 * k := by omega
    rw [this]; ring
  rw [hfac] at hdvd
  have hpow : 2 ^ m = 4 * 2 ^ (m - 2) := by
    calc 2 ^ m = 2 ^ (2 + (m - 2)) := by rw [Nat.add_sub_of_le (by omega)]
      _ = 2 ^ 2 * 2 ^ (m - 2) := by rw [pow_add]
      _ = 4 * 2 ^ (m - 2) := by norm_num
  rw [hpow] at hdvd
  have hdvd' : 2 ^ (m - 2) ∣ k * (k + 1) :=
    (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp hdvd
  have hcases : 2 ^ (m - 2) ∣ k ∨ 2 ^ (m - 2) ∣ k + 1 := by
    by_cases hk_even : 2 ∣ k
    · left
      have hcop2 : Nat.Coprime (2 ^ (m - 2)) (k + 1) := by
        refine Nat.Coprime.pow_left (m - 2) ?_
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        intro h2
        have : 2 ∣ 1 := (Nat.dvd_add_right hk_even).mp h2
        exact absurd this (by decide)
      exact hcop2.dvd_of_dvd_mul_right hdvd'
    · right
      have hcop2 : Nat.Coprime (2 ^ (m - 2)) k := by
        refine Nat.Coprime.pow_left (m - 2) ?_
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hk_even
      exact hcop2.dvd_of_dvd_mul_left hdvd'
  have hlt : r.val < 2 ^ m := r.val_lt
  rcases hcases with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq_lt : q < 2 := by
      have : 2 ^ (m - 1) * q < 2 ^ m := by
        calc 2 ^ (m - 1) * q = 2 * (2 ^ (m - 2) * q) := by rw [← mul_assoc, h2m2]
          _ = 2 * k := by rw [← hq]
          _ < 2 ^ m := by omega
      rw [← h2m] at this
      have hpos : 0 < 2 ^ (m - 1) := pow_pos (by decide) _
      nlinarith
    interval_cases q
    · left
      rw [← ZMod.natCast_zmod_val r, hrval, hq]
      simp
    · right; left
      rw [← ZMod.natCast_zmod_val r, hrval, hq, mul_one, h2m2]
      push_cast; ring
  · have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hp'
      · simp at hq
      · exact hp'
    have hq_le : q ≤ 2 := by
      have : 2 ^ (m - 1) * q ≤ 2 ^ m := by
        calc 2 ^ (m - 1) * q = 2 * (2 ^ (m - 2) * q) := by rw [← mul_assoc, h2m2]
          _ = 2 * (k + 1) := by rw [← hq]
          _ = r.val + 1 := by omega
          _ ≤ 2 ^ m := by omega
      rw [← h2m] at this
      have hpos : 0 < 2 ^ (m - 1) := pow_pos (by decide) _
      nlinarith
    interval_cases q
    · right; right; right
      have hr_eq : r.val + 1 = 2 ^ (m - 1) := by
        calc r.val + 1 = 2 * (k + 1) := by omega
          _ = 2 * (2 ^ (m - 2) * 1) := by rw [hq]
          _ = 2 ^ (m - 1) := by rw [mul_one, h2m2]
      have hcast : r + 1 = ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) := by
        rw [← ZMod.natCast_zmod_val r, ← Nat.cast_one, ← Nat.cast_add, hr_eq]
      linear_combination hcast
    · right; right; left
      have hr_eq : r.val + 1 = 2 ^ m := by
        calc r.val + 1 = 2 * (k + 1) := by omega
          _ = 2 * (2 ^ (m - 2) * 2) := by rw [hq]
          _ = 2 * 2 ^ (m - 1) := by rw [← mul_assoc, h2m2, mul_comm]
          _ = 2 ^ m := h2m
      have hcast : r + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val r, ← Nat.cast_one, ← Nat.cast_add, hr_eq, ZMod.natCast_self]
      linear_combination hcast

/-- In `ZMod (2 ^ m)` (`m ≥ 3`), neither `-1` nor `-1 + 2 ^ (m - 1)` is a square. -/
private theorem zmod_two_pow_not_sq_neg_one {m : ℕ} (hm : 3 ≤ m) (x : ZMod (2 ^ m)) :
    x ^ 2 ≠ -1 ∧ x ^ 2 ≠ -1 + ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) := by
  let proj : ZMod (2 ^ m) →+* ZMod 4 :=
    ZMod.castHom (show 4 ∣ 2 ^ m by
      calc 4 = 2 ^ 2 := by norm_num
        _ ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)) (ZMod 4)
  have hsq_ne3 : ∀ y : ZMod 4, y ^ 2 ≠ -1 := by decide
  have hhalf0 : proj ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0 := by
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    calc 4 = 2 ^ 2 := by norm_num
      _ ∣ 2 ^ (m - 1) := Nat.pow_dvd_pow 2 (by omega)
  constructor
  · intro h
    have h' := congrArg proj h
    rw [map_pow, map_neg, map_one] at h'
    exact hsq_ne3 (proj x) h'
  · intro h
    have h' := congrArg proj h
    rw [map_pow, map_add, map_neg, map_one, hhalf0, add_zero] at h'
    exact hsq_ne3 (proj x) h'

/-- Explicit isomorphism constructors for `DihedralGroup`, `QuaternionGroup`, `SemidihedralGroup`
from generators `a, b` of a group of order `2 ^ (m + 1)`. -/
private noncomputable def mulEquivDihedralTwoPow {P : Type*} [Group P] [Fintype P] {m : ℕ}
    (_hm : 2 ≤ m) (hcard : Fintype.card P = 2 ^ (m + 1)) (a b : P)
    (ha_ord : orderOf a = 2 ^ m) (hb_not : b ∉ Subgroup.zpowers a)
    (hb2 : b ^ 2 = 1) (hconj : b * a * b⁻¹ = a⁻¹) :
    DihedralGroup (2 ^ m) ≃* P := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have hapow : a ^ (2 ^ m) = 1 := by
    have h := pow_orderOf_eq_one a; rwa [ha_ord] at h
  have hba : b * a = a⁻¹ * b := by
    calc b * a = (b * a * b⁻¹) * b := by group
      _ = a⁻¹ * b := by rw [hconj]
  have hab : a * b = b * a⁻¹ := by
    calc a * b = a * (b * a) * a⁻¹ := by group
      _ = a * (a⁻¹ * b) * a⁻¹ := by rw [hba]
      _ = b * a⁻¹ := by group
  have hapow_b : ∀ k : ℕ, a ^ k * b = b * (a⁻¹) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc a ^ (k + 1) * b = a ^ k * (a * b) := by rw [pow_succ, mul_assoc]
        _ = a ^ k * (b * a⁻¹) := by rw [hab]
        _ = (a ^ k * b) * a⁻¹ := by rw [mul_assoc]
        _ = b * (a⁻¹) ^ k * a⁻¹ := by rw [ih]
        _ = b * (a⁻¹) ^ (k + 1) := by rw [mul_assoc, pow_succ]
  have hinv_pow : ∀ i : ZMod (2 ^ m), (a⁻¹) ^ i.val = a ^ (-i).val := by
    intro i
    rw [inv_pow]
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, ← pow_mod_of_pow_eq_one hapow, ← ZMod.val_add, neg_add_cancel,
      ZMod.val_zero, pow_zero]
  have hapow_add : ∀ i j : ZMod (2 ^ m), a ^ (i + j).val = a ^ i.val * a ^ j.val := fun i j => by
    rw [ZMod.val_add]; exact pow_add_mod_of_pow_eq_one_aux hapow _ _
  have hapow_sub : ∀ i j : ZMod (2 ^ m), a ^ (j - i).val = a ^ (-i).val * a ^ j.val := fun i j => by
    rw [sub_eq_add_neg, add_comm, hapow_add]
  let f : DihedralGroup (2 ^ m) →* P :=
    { toFun := fun g =>
        match g with
        | DihedralGroup.r i => a ^ i.val
        | DihedralGroup.sr j => b * a ^ j.val
      map_one' := by change a ^ (0 : ZMod (2 ^ m)).val = 1; simp [ZMod.val_zero]
      map_mul' := fun g₁ g₂ => by
        cases g₁ with
        | r i =>
          cases g₂ with
          | r j => exact hapow_add i j
          | sr j =>
            change b * a ^ (j - i).val = a ^ i.val * (b * a ^ j.val)
            rw [← mul_assoc, hapow_b, hinv_pow, mul_assoc, hapow_sub]
        | sr i =>
          cases g₂ with
          | r j =>
            change b * a ^ (i + j).val = (b * a ^ i.val) * a ^ j.val
            rw [mul_assoc, hapow_add]
          | sr j =>
            change a ^ (j - i).val = (b * a ^ i.val) * (b * a ^ j.val)
            calc a ^ (j - i).val = a ^ (-i).val * a ^ j.val := hapow_sub i j
              _ = (b * b) * (a ^ (-i).val * a ^ j.val) := by rw [← sq, hb2, one_mul]
              _ = b * ((b * (a⁻¹) ^ i.val) * a ^ j.val) := by rw [hinv_pow]; group
              _ = b * ((a ^ i.val * b) * a ^ j.val) := by rw [← hapow_b]
              _ = (b * a ^ i.val) * (b * a ^ j.val) := by group }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_one']
    intro g
    constructor
    · intro hfg
      cases g with
      | r i =>
        change a ^ i.val = 1 at hfg
        rw [zmod_eq_zero_of_pow_eq_one ha_ord hfg]; rfl
      | sr j =>
        exfalso
        change b * a ^ j.val = 1 at hfg
        apply hb_not
        refine ⟨-(j.val : ℤ), ?_⟩
        change a ^ (-(j.val : ℤ)) = b
        rw [zpow_neg, zpow_natCast]
        calc (a ^ j.val)⁻¹ = b * a ^ j.val * (a ^ j.val)⁻¹ := by rw [hfg, one_mul]
          _ = b := by group
    · intro h; rw [h, map_one]
  have hcard_eq : Fintype.card (DihedralGroup (2 ^ m)) = Fintype.card P := by
    rw [DihedralGroup.card, hcard, pow_succ']
  exact MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩)

private noncomputable def mulEquivQuaternionTwoPow {P : Type*} [Group P] [Fintype P] {m : ℕ}
    (hm : 2 ≤ m) (hcard : Fintype.card P = 2 ^ (m + 1)) (a b : P)
    (ha_ord : orderOf a = 2 ^ m) (hb_not : b ∉ Subgroup.zpowers a)
    (hb2 : b ^ 2 = a ^ (2 ^ (m - 1))) (hconj : b * a * b⁻¹ = a⁻¹) :
    QuaternionGroup (2 ^ (m - 1)) ≃* P := by
  have h2k : 2 * 2 ^ (m - 1) = 2 ^ m := by rw [← pow_succ']; congr 1; omega
  have : NeZero (2 ^ (m - 1)) := ⟨pow_ne_zero (m - 1) (by decide)⟩
  have : NeZero (2 * 2 ^ (m - 1)) := ⟨by rw [h2k]; exact pow_ne_zero m (by decide)⟩
  have ha_ord' : orderOf a = 2 * 2 ^ (m - 1) := by rw [ha_ord, h2k]
  have hapow : a ^ (2 * 2 ^ (m - 1)) = 1 := by
    have h := pow_orderOf_eq_one a; rwa [ha_ord'] at h
  have hba : b * a = a⁻¹ * b := by
    calc b * a = (b * a * b⁻¹) * b := by group
      _ = a⁻¹ * b := by rw [hconj]
  have hab : a * b = b * a⁻¹ := by
    calc a * b = a * (b * a) * a⁻¹ := by group
      _ = a * (a⁻¹ * b) * a⁻¹ := by rw [hba]
      _ = b * a⁻¹ := by group
  have hapow_b : ∀ k : ℕ, a ^ k * b = b * (a⁻¹) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc a ^ (k + 1) * b = a ^ k * (a * b) := by rw [pow_succ, mul_assoc]
        _ = a ^ k * (b * a⁻¹) := by rw [hab]
        _ = (a ^ k * b) * a⁻¹ := by rw [mul_assoc]
        _ = b * (a⁻¹) ^ k * a⁻¹ := by rw [ih]
        _ = b * (a⁻¹) ^ (k + 1) := by rw [mul_assoc, pow_succ]
  have hinv_pow : ∀ i : ZMod (2 * 2 ^ (m - 1)), (a⁻¹) ^ i.val = a ^ (-i).val := by
    intro i
    rw [inv_pow]
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, ← pow_mod_of_pow_eq_one hapow, ← ZMod.val_add, neg_add_cancel,
      ZMod.val_zero, pow_zero]
  have hapow_add : ∀ i j : ZMod (2 * 2 ^ (m - 1)), a ^ (i + j).val = a ^ i.val * a ^ j.val :=
    fun i j => by rw [ZMod.val_add]; exact pow_add_mod_of_pow_eq_one_aux hapow _ _
  have hapow_sub : ∀ i j : ZMod (2 * 2 ^ (m - 1)), a ^ (j - i).val = a ^ (-i).val * a ^ j.val :=
    fun i j => by rw [sub_eq_add_neg, add_comm, hapow_add]
  let f : QuaternionGroup (2 ^ (m - 1)) →* P :=
    { toFun := fun g =>
        match g with
        | QuaternionGroup.a i => a ^ i.val
        | QuaternionGroup.xa j => b * a ^ j.val
      map_one' := by change a ^ (0 : ZMod (2 * 2 ^ (m - 1))).val = 1; simp [ZMod.val_zero]
      map_mul' := fun g₁ g₂ => by
        cases g₁ with
        | a i =>
          cases g₂ with
          | a j => exact hapow_add i j
          | xa j =>
            change b * a ^ (j - i).val = a ^ i.val * (b * a ^ j.val)
            rw [← mul_assoc, hapow_b, hinv_pow, mul_assoc, hapow_sub]
        | xa i =>
          cases g₂ with
          | a j =>
            change b * a ^ (i + j).val = (b * a ^ i.val) * a ^ j.val
            rw [mul_assoc, hapow_add]
          | xa j =>
            change a ^ (((2 ^ (m - 1) : ℕ) : ZMod (2 * 2 ^ (m - 1))) + j - i).val =
              (b * a ^ i.val) * (b * a ^ j.val)
            have hval_k : ((2 ^ (m - 1) : ℕ) : ZMod (2 * 2 ^ (m - 1))).val = 2 ^ (m - 1) :=
              ZMod.val_natCast_of_lt (by have := pow_pos (by decide : 0 < 2) (m - 1); omega)
            calc a ^ (((2 ^ (m - 1) : ℕ) : ZMod (2 * 2 ^ (m - 1))) + j - i).val
                = a ^ (((2 ^ (m - 1) : ℕ) : ZMod (2 * 2 ^ (m - 1))) + (j - i)).val := by
                  congr 2; ring
              _ = a ^ ((2 ^ (m - 1) : ℕ) : ZMod (2 * 2 ^ (m - 1))).val * a ^ (j - i).val :=
                  hapow_add _ _
              _ = a ^ (2 ^ (m - 1)) * (a ^ (-i).val * a ^ j.val) := by
                  rw [hval_k, hapow_sub]
              _ = (b * b) * (a ^ (-i).val * a ^ j.val) := by rw [← sq, hb2]
              _ = b * ((b * (a⁻¹) ^ i.val) * a ^ j.val) := by rw [hinv_pow]; group
              _ = b * ((a ^ i.val * b) * a ^ j.val) := by rw [← hapow_b]
              _ = (b * a ^ i.val) * (b * a ^ j.val) := by group }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_one']
    intro g
    constructor
    · intro hfg
      cases g with
      | a i =>
        change a ^ i.val = 1 at hfg
        rw [zmod_eq_zero_of_pow_eq_one ha_ord' hfg]; rfl
      | xa j =>
        exfalso
        change b * a ^ j.val = 1 at hfg
        apply hb_not
        refine ⟨-(j.val : ℤ), ?_⟩
        change a ^ (-(j.val : ℤ)) = b
        rw [zpow_neg, zpow_natCast]
        calc (a ^ j.val)⁻¹ = b * a ^ j.val * (a ^ j.val)⁻¹ := by rw [hfg, one_mul]
          _ = b := by group
    · intro h; rw [h, map_one]
  have hcard_eq : Fintype.card (QuaternionGroup (2 ^ (m - 1))) = Fintype.card P := by
    rw [QuaternionGroup.card, hcard]
    calc 4 * 2 ^ (m - 1) = 2 * (2 * 2 ^ (m - 1)) := by ring
      _ = 2 * 2 ^ m := by rw [h2k]
      _ = 2 ^ (m + 1) := by rw [pow_succ']
  exact MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩)

private noncomputable def mulEquivSemidihedralTwoPow {P : Type*} [Group P] [Fintype P] {m : ℕ}
    (hm : 3 ≤ m) (hcard : Fintype.card P = 2 ^ (m + 1)) (a b : P)
    (ha_ord : orderOf a = 2 ^ m) (hb_not : b ∉ Subgroup.zpowers a)
    (hb2 : b ^ 2 = 1) (hconj : b * a * b⁻¹ = a ^ (2 ^ (m - 1) - 1)) :
    SemidihedralGroup (m + 1) ≃* P := by
  have hm_eq : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  have : NeZero (2 ^ (m + 1 - 1)) := ⟨pow_ne_zero _ (by decide)⟩
  have ha_ord' : orderOf a = 2 ^ (m + 1 - 1) := by rw [hm_eq, ha_ord]
  have hapow : a ^ (2 ^ (m + 1 - 1)) = 1 := by
    have h := pow_orderOf_eq_one a; rwa [ha_ord'] at h
  have hba : b * a = a ^ (2 ^ (m - 1) - 1) * b := by
    calc b * a = (b * a * b⁻¹) * b := by group
      _ = a ^ (2 ^ (m - 1) - 1) * b := by rw [hconj]
  have hb_ak : ∀ k : ℕ, b * a ^ k = a ^ (k * (2 ^ (m - 1) - 1)) * b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc b * a ^ (k + 1) = (b * a ^ k) * a := by rw [pow_succ, mul_assoc]
        _ = a ^ (k * (2 ^ (m - 1) - 1)) * (b * a) := by rw [ih, mul_assoc]
        _ = a ^ (k * (2 ^ (m - 1) - 1)) * (a ^ (2 ^ (m - 1) - 1) * b) := by rw [hba]
        _ = a ^ ((k + 1) * (2 ^ (m - 1) - 1)) * b := by
          rw [← mul_assoc, ← pow_add, add_mul, one_mul]
  have htw_eq : sdTwist (m + 1) 1 = ((2 ^ (m - 1) - 1 : ℕ) : ZMod (2 ^ (m + 1 - 1))) := by
    have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
    simp only [sdTwist, one_ne_zero, ↓reduceIte, show 4 ≤ m + 1 by omega,
      show m + 1 - 2 = m - 1 by omega, Nat.cast_sub h1, Nat.cast_one]
  let f : SemidihedralGroup (m + 1) →* P :=
    { toFun := fun g => a ^ g.fst.val * b ^ g.snd.val
      map_one' := by
        change a ^ (0 : ZMod (2 ^ (m + 1 - 1))).val * b ^ (0 : ZMod 2).val = 1
        simp [ZMod.val_zero]
      map_mul' := fun g₁ g₂ => by
        change a ^ (g₁.fst + g₂.fst * sdTwist (m + 1) g₁.snd).val * b ^ (g₁.snd + g₂.snd).val =
          (a ^ g₁.fst.val * b ^ g₁.snd.val) * (a ^ g₂.fst.val * b ^ g₂.snd.val)
        have hbmod : b ^ (g₁.snd + g₂.snd).val = b ^ g₁.snd.val * b ^ g₂.snd.val := by
          rw [ZMod.val_add]; exact pow_add_mod_of_pow_eq_one_aux hb2 _ _
        rw [hbmod]
        rcases zmod_two_eq_zero_or_one g₁.snd with hs | hs
        · rw [hs]
          have htw0 : sdTwist (m + 1) 0 = 1 := by simp [sdTwist]
          rw [htw0, mul_one, ZMod.val_add, pow_add_mod_of_pow_eq_one_aux hapow, ZMod.val_zero,
            pow_zero, mul_one, one_mul, mul_assoc]
        · rw [hs, htw_eq, show (1 : ZMod 2).val = 1 from rfl, pow_one]
          have hfst : a ^ (g₁.fst + g₂.fst * ((2 ^ (m - 1) - 1 : ℕ) : ZMod (2 ^ (m + 1 - 1)))).val =
              a ^ g₁.fst.val * a ^ (g₂.fst.val * (2 ^ (m - 1) - 1)) := by
            have hcast : g₁.fst + g₂.fst * ((2 ^ (m - 1) - 1 : ℕ) : ZMod (2 ^ (m + 1 - 1))) =
                (((g₁.fst.val + g₂.fst.val * (2 ^ (m - 1) - 1) : ℕ)) : ZMod (2 ^ (m + 1 - 1))) := by
              push_cast [ZMod.natCast_zmod_val]; rfl
            rw [hcast, ZMod.val_natCast, pow_mod_of_pow_eq_one hapow, pow_add]
          rw [hfst]
          calc a ^ g₁.fst.val * a ^ (g₂.fst.val * (2 ^ (m - 1) - 1)) * (b * b ^ g₂.snd.val)
              = a ^ g₁.fst.val * (a ^ (g₂.fst.val * (2 ^ (m - 1) - 1)) * b) * b ^ g₂.snd.val := by
                group
            _ = a ^ g₁.fst.val * (b * a ^ g₂.fst.val) * b ^ g₂.snd.val := by rw [← hb_ak]
            _ = (a ^ g₁.fst.val * b) * (a ^ g₂.fst.val * b ^ g₂.snd.val) := by group }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_one']
    intro g
    constructor
    · intro hfg
      change a ^ g.fst.val * b ^ g.snd.val = 1 at hfg
      rcases zmod_two_eq_zero_or_one g.snd with hs | hs
      · rw [hs, ZMod.val_zero, pow_zero, mul_one] at hfg
        exact SemidihedralGroup.ext (zmod_eq_zero_of_pow_eq_one ha_ord' hfg) hs
      · exfalso
        rw [hs, show (1 : ZMod 2).val = 1 from rfl, pow_one] at hfg
        apply hb_not
        refine ⟨-(g.fst.val : ℤ), ?_⟩
        change a ^ (-(g.fst.val : ℤ)) = b
        rw [zpow_neg, zpow_natCast]
        calc (a ^ g.fst.val)⁻¹ = (a ^ g.fst.val)⁻¹ * (a ^ g.fst.val * b) := by rw [hfg, mul_one]
          _ = b := by group
    · intro h; rw [h, map_one]
  have hcard_eq : Fintype.card (SemidihedralGroup (m + 1)) = Fintype.card P := by
    rw [card_semidihedral (by omega), hcard]
  exact MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩)

/-- Odd `p` self-centralizing cyclic normal subgroup helper: a finite odd `p`-group with a
self-centralizing cyclic normal subgroup `A` of order `p^m` (`m ≥ 2`, `A < P`) contains a
normal `Z_p × Z_p`. -/
private theorem exists_normal_elemAb_two_of_selfCentralizing_cyclic_odd {p m : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hm2 : 2 ≤ m) {P : Type*} [Group P] [Fintype P]
    (hP : IsPGroup p P) (A : Subgroup P) [hAnorm : A.Normal]
    (hPA_nt : Nontrivial (P ⧸ A)) (a : P) (haA : a ∈ A) (ha_ord : orderOf a = p ^ m)
    (ha_gen : ∀ x ∈ A, ∃ k : ZMod (p ^ m), x = a ^ k.val)
    (rawR : P → ZMod (p ^ m)) (hrawR_pow : ∀ (g : P) (k : ℕ), g * a ^ k * g⁻¹ = a ^ (k * (rawR g).val))
    (ρ : (P ⧸ A) →* (ZMod (p ^ m))ˣ) (hρ_val : ∀ g : P, (ρ (QuotientGroup.mk' A g)).val = rawR g)
    (hρ_inj : Function.Injective ρ) (hPA_comm : IsMulCommutative (P ⧸ A)) :
    ∃ E : Subgroup P, E.Normal ∧
      Nonempty (E ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have ha_pow : a ^ (p ^ m) = 1 := by have := pow_orderOf_eq_one a; rwa [ha_ord] at this
  have hpm : p * p ^ (m - 1) = p ^ m := by rw [← pow_succ']; congr 1; omega
  obtain ⟨q, -, -, hq_ord⟩ :=
    exists_central_orderOf_prime_of_normal hp (hP.to_quotient A) ⊤ (by
      intro hbot
      have : Subsingleton (P ⧸ A) := ⟨fun x y => by
        have hx : x ∈ (⊥ : Subgroup (P ⧸ A)) := hbot ▸ trivial
        have hy : y ∈ (⊥ : Subgroup (P ⧸ A)) := hbot ▸ trivial
        rw [Subgroup.mem_bot] at hx hy; rw [hx, hy]⟩
      exact not_subsingleton (P ⧸ A) this)
  have hq_pow : q ^ p = 1 := by have h := pow_orderOf_eq_one q; rwa [hq_ord] at h
  obtain ⟨b, hbq⟩ := QuotientGroup.mk'_surjective A q
  have hb_not_A : b ∉ A := by
    intro hbA
    have hq1 : q = 1 := by rw [← hbq]; exact (QuotientGroup.eq_one_iff b).mpr hbA
    rw [hq1, orderOf_one] at hq_ord
    exact hp.ne_one hq_ord.symm
  have hrb_pow : (rawR b) ^ p = 1 := by
    have h1 := congrArg (fun u : (ZMod (p ^ m))ˣ => u.val)
      (show ρ (q ^ p) = 1 by rw [hq_pow, map_one])
    rw [map_pow, ← hbq, Units.val_pow_eq_pow_val, hρ_val b] at h1
    exact h1
  have hrb_ne1 : rawR b ≠ 1 := fun h1 => by
    have hq1 : q = 1 := hρ_inj (by
      rw [map_one, ← hbq]; exact Units.ext (by rw [hρ_val b, h1]; rfl))
    rw [hq1, orderOf_one] at hq_ord
    exact hp.ne_one hq_ord.symm
  have hdvd_r := odd_prime_pow_eq_one_sub_dvd hp hp2 hm2 hrb_pow
  set t := (rawR b - 1).val / p ^ (m - 1)
  have ht_mul : t * p ^ (m - 1) = (rawR b - 1).val := Nat.div_mul_cancel hdvd_r
  have ht_lt : t < p := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), hpm]
    exact (rawR b - 1).val_lt
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with ht0 | hpos
    · exfalso
      rw [ht0, zero_mul] at ht_mul
      exact hrb_ne1 (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp ht_mul.symm))
    · exact hpos
  have hrb_val : (rawR b).val = 1 + t * p ^ (m - 1) := by
    have hcast : rawR b = ((1 + t * p ^ (m - 1) : ℕ) : ZMod (p ^ m)) := by
      rw [Nat.cast_add, Nat.cast_one, ht_mul, ZMod.natCast_zmod_val]; ring
    have hlt : 1 + t * p ^ (m - 1) < p ^ m := by
      have h1 : t * p ^ (m - 1) ≤ (p - 1) * p ^ (m - 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (p - 1) * p ^ (m - 1) + p ^ (m - 1) = p ^ m := by
        calc (p - 1) * p ^ (m - 1) + p ^ (m - 1) = p * p ^ (m - 1) := by
              have := hp.one_le; zify [this]; ring
          _ = p ^ m := hpm
      have h3 : 2 ≤ p ^ (m - 1) := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (m - 1) := Nat.pow_le_pow_right hp.pos (by omega)
      omega
    rw [hcast, ZMod.val_natCast_of_lt hlt]
  have hbpA : b ^ p ∈ A := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' A (b ^ p) = 1
    rw [map_pow, hbq, hq_pow]
  obtain ⟨k, hk⟩ := ha_gen (b ^ p) hbpA
  have hp_dvd_k : p ∣ k.val := by
    set kv := k.val
    have hc : b * (b ^ p) * b⁻¹ = b ^ p := by group
    rw [hk, hrawR_pow b kv, hrb_val] at hc
    have h1 : a ^ (kv * (t * p ^ (m - 1))) = 1 := by
      have hmul : kv * (1 + t * p ^ (m - 1)) = kv + kv * (t * p ^ (m - 1)) := by ring
      rw [hmul, pow_add] at hc
      exact mul_left_cancel (hc.trans (mul_one _).symm)
    have hdvd : orderOf a ∣ kv * (t * p ^ (m - 1)) := orderOf_dvd_of_pow_eq_one h1
    rw [ha_ord, ← hpm, show kv * (t * p ^ (m - 1)) = (kv * t) * p ^ (m - 1) by ring] at hdvd
    have hkt : p ∣ kv * t :=
      (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos (m - 1))).mp hdvd
    exact (hp.dvd_mul.mp hkt).resolve_right (fun hpt => by have := Nat.le_of_dvd ht_pos hpt; omega)
  set c := k.val / p
  have hkc : p * c = k.val := Nat.mul_div_cancel' hp_dvd_k
  have hpow_formula : ∀ (g : P) (s : ℕ),
      (∀ i : ℕ, g * a ^ i * g⁻¹ = a ^ (i * (1 + s * p ^ (m - 1)))) →
      ∀ (i j : ℕ),
        (a ^ i * g) ^ j = a ^ (j * i + j.choose 2 * i * s * p ^ (m - 1)) * g ^ j := by
    intro g s hg i j
    have hgk : ∀ n i' : ℕ, g ^ n * a ^ i' = a ^ (i' * (1 + n * s * p ^ (m - 1))) * g ^ n := by
      intro n
      induction n with
      | zero => intro i'; simp
      | succ n ih =>
        intro i'
        have h1 : g * a ^ i' = a ^ (i' * (1 + s * p ^ (m - 1))) * g := by
          calc g * a ^ i' = (g * a ^ i' * g⁻¹) * g := by group
            _ = a ^ (i' * (1 + s * p ^ (m - 1))) * g := by rw [hg i']
        calc g ^ (n + 1) * a ^ i' = g ^ n * (g * a ^ i') := by rw [pow_succ, mul_assoc]
          _ = (g ^ n * a ^ (i' * (1 + s * p ^ (m - 1)))) * g := by rw [h1, mul_assoc]
          _ = a ^ (i' * (1 + s * p ^ (m - 1)) * (1 + n * s * p ^ (m - 1))) * g ^ (n + 1) := by
            rw [ih, mul_assoc, ← pow_succ]
          _ = a ^ (i' * (1 + (n + 1) * s * p ^ (m - 1))) * g ^ (n + 1) := by
            congr 1
            have hdiff : i' * (1 + s * p ^ (m - 1)) * (1 + n * s * p ^ (m - 1)) =
                i' * (1 + (n + 1) * s * p ^ (m - 1)) +
                  i' * n * s * s * (p ^ (m - 1) * p ^ (m - 1)) := by ring
            rw [hdiff, pow_add]
            have hsq : a ^ (i' * n * s * s * (p ^ (m - 1) * p ^ (m - 1))) = 1 := by
              rw [← pow_add]
              obtain ⟨q', hq'⟩ := Nat.pow_dvd_pow p (show m ≤ (m - 1) + (m - 1) by omega)
              rw [hq', show i' * n * s * s * (p ^ m * q') = p ^ m * (i' * n * s * s * q') by ring,
                pow_mul, ha_pow, one_pow]
            rw [hsq, mul_one]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ih]
      have hch : (j + 1).choose 2 = j.choose 2 + j := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      calc a ^ (j * i + j.choose 2 * i * s * p ^ (m - 1)) * g ^ j * (a ^ i * g)
          = a ^ (j * i + j.choose 2 * i * s * p ^ (m - 1)) * (g ^ j * a ^ i) * g := by group
        _ = a ^ (j * i + j.choose 2 * i * s * p ^ (m - 1)) *
              a ^ (i * (1 + j * s * p ^ (m - 1))) * (g ^ j * g) := by
            rw [hgk j i]; group
        _ = a ^ ((j + 1) * i + (j + 1).choose 2 * i * s * p ^ (m - 1)) * g ^ (j + 1) := by
            rw [← pow_add, ← pow_succ, hch]
            congr 2; ring
  have hch_dvd : p ∣ p.choose 2 := by
    rw [Nat.choose_two_right]
    obtain ⟨r, hr⟩ := hp.odd_of_ne_two hp2
    have h1 : p - 1 = 2 * r := by omega
    rw [h1, show p * (2 * r) = 2 * (p * r) by ring, Nat.mul_div_right _ (by decide)]
    exact dvd_mul_right p r
  have hpow_p : ∀ (g : P) (s : ℕ),
      (∀ i : ℕ, g * a ^ i * g⁻¹ = a ^ (i * (1 + s * p ^ (m - 1)))) →
      ∀ i : ℕ, (a ^ i * g) ^ p = a ^ (p * i) * g ^ p := by
    intro g s hg i
    rw [hpow_formula g s hg i p, pow_add]
    have h0 : a ^ (p.choose 2 * i * s * p ^ (m - 1)) = 1 := by
      obtain ⟨q', hq'⟩ := hch_dvd
      have hmul : p.choose 2 * i * s * p ^ (m - 1) = p ^ m * (q' * i * s) := by
        rw [hq', ← hpm]; ring
      rw [hmul, pow_mul, ha_pow, one_pow]
    rw [h0, mul_one]
  let y : P := a ^ (p ^ m - c) * b
  have hy_not_A : y ∉ A := fun hyA =>
    hb_not_A (by
      have := A.mul_mem (A.inv_mem (A.pow_mem haA (p ^ m - c))) hyA
      simpa [y] using this)
  have hy_conj : ∀ (s i : ℕ), y ^ s * a ^ i * (y ^ s)⁻¹ = a ^ (i * (1 + s * t * p ^ (m - 1))) := by
    have hy1 : ∀ i : ℕ, y * a ^ i * y⁻¹ = a ^ (i * (1 + t * p ^ (m - 1))) := by
      intro i
      calc y * a ^ i * y⁻¹ = a ^ (p ^ m - c) * (b * a ^ i * b⁻¹) * (a ^ (p ^ m - c))⁻¹ := by
            simp only [y]; group
        _ = a ^ (p ^ m - c) * a ^ (i * (1 + t * p ^ (m - 1))) * (a ^ (p ^ m - c))⁻¹ := by
            rw [hrawR_pow b i, hrb_val]
        _ = a ^ (i * (1 + t * p ^ (m - 1))) := by
            rw [← pow_add, add_comm, pow_add, mul_inv_cancel_right]
    intro s
    induction s with
    | zero => intro i; simp
    | succ s ih =>
      intro i
      calc y ^ (s + 1) * a ^ i * (y ^ (s + 1))⁻¹
          = y ^ s * (y * a ^ i * y⁻¹) * (y ^ s)⁻¹ := by rw [pow_succ]; group
        _ = y ^ s * a ^ (i * (1 + t * p ^ (m - 1))) * (y ^ s)⁻¹ := by rw [hy1]
        _ = a ^ (i * (1 + t * p ^ (m - 1)) * (1 + s * t * p ^ (m - 1))) := ih _
        _ = a ^ (i * (1 + (s + 1) * t * p ^ (m - 1))) := by
            have hdiff : i * (1 + t * p ^ (m - 1)) * (1 + s * t * p ^ (m - 1)) =
                i * (1 + (s + 1) * t * p ^ (m - 1)) +
                  i * s * t * t * (p ^ (m - 1) * p ^ (m - 1)) := by ring
            rw [hdiff, pow_add]
            have hsq : a ^ (i * s * t * t * (p ^ (m - 1) * p ^ (m - 1))) = 1 := by
              rw [← pow_add]
              obtain ⟨q', hq'⟩ := Nat.pow_dvd_pow p (show m ≤ (m - 1) + (m - 1) by omega)
              rw [hq', show i * s * t * t * (p ^ m * q') = p ^ m * (i * s * t * t * q') by ring,
                pow_mul, ha_pow, one_pow]
            rw [hsq, mul_one]
  have hy_pow : y ^ p = 1 := by
    have hb_conj : ∀ i : ℕ, b * a ^ i * b⁻¹ = a ^ (i * (1 + t * p ^ (m - 1))) := fun i => by
      rw [hrawR_pow b i, hrb_val]
    rw [show y = a ^ (p ^ m - c) * b from rfl, hpow_p b t hb_conj (p ^ m - c), hk, ← hkc,
      ← pow_add]
    have hc_le : c ≤ p ^ m := by have := k.val_lt; have := hp.pos; nlinarith
    have heq : p * (p ^ m - c) + p * c = p ^ m * p := by zify [hc_le]; ring
    rw [heq, pow_mul, ha_pow, one_pow]
  let B : Subgroup P := (Subgroup.zpowers q).comap (QuotientGroup.mk' A)
  have hBnorm : B.Normal := by
    have hzp : (Subgroup.zpowers q).Normal := by
      constructor
      intro n hn g
      rw [hPA_comm.is_comm.comm g n, mul_inv_cancel_right]
      exact hn
    exact Subgroup.Normal.comap hzp (QuotientGroup.mk' A)
  have hqy : QuotientGroup.mk' A y = q := by
    have h1 : QuotientGroup.mk' A (a ^ (p ^ m - c)) = 1 :=
      (QuotientGroup.eq_one_iff (a ^ (p ^ m - c))).mpr (A.pow_mem haA _)
    change QuotientGroup.mk' A (a ^ (p ^ m - c) * b) = q
    rw [map_mul, h1, one_mul, hbq]
  have hB_mem : ∀ x ∈ B, ∃ (i : ZMod (p ^ m)) (s : ZMod p), x = a ^ i.val * y ^ s.val := by
    intro x hxB
    obtain ⟨j, hj⟩ := hxB
    change q ^ j = QuotientGroup.mk' A x at hj
    rw [zpow_eq_pow_zmod_val_aux hq_pow j] at hj
    set s : ZMod p := (j : ZMod p)
    have hxys : x * (y ^ s.val)⁻¹ ∈ A := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' A (x * (y ^ s.val)⁻¹) = 1
      rw [map_mul, map_inv, map_pow, hqy, ← hj, mul_inv_cancel]
    obtain ⟨i, hi⟩ := ha_gen (x * (y ^ s.val)⁻¹) hxys
    exact ⟨i, s, by rw [← hi]; group⟩
  let z : P := a ^ (p ^ (m - 1))
  have hz_pow : z ^ p = 1 := by
    dsimp only [z]; rw [← pow_mul, mul_comm, hpm, ha_pow]
  have hz_ord : orderOf z = p := orderOf_pow_prime_pred_aux hp (by omega) ha_ord
  have hzy : y * z = z * y := by
    have h1 := hy_conj 1 (p ^ (m - 1))
    simp only [pow_one, one_mul] at h1
    have hpow : a ^ (p ^ (m - 1) * (1 + t * p ^ (m - 1))) = z := by
      dsimp only [z]
      rw [mul_add, mul_one, pow_add]
      have h0 : a ^ (p ^ (m - 1) * (t * p ^ (m - 1))) = 1 := by
        have : p ^ (m - 1) * (t * p ^ (m - 1)) = t * (p ^ (m - 1) * p ^ (m - 1)) := by ring
        rw [this, ← pow_add]
        obtain ⟨q', hq'⟩ := Nat.pow_dvd_pow p (show m ≤ (m - 1) + (m - 1) by omega)
        rw [hq', show t * (p ^ m * q') = p ^ m * (t * q') by ring, pow_mul, ha_pow, one_pow]
      rw [h0, mul_one]
    rw [hpow] at h1
    calc y * z = (y * z * y⁻¹) * y := by group
      _ = z * y := by rw [h1]
  have hB_powp_iff : ∀ x ∈ B, x ^ p = 1 ↔ ∃ (u v : ZMod p), x = z ^ u.val * y ^ v.val := by
    intro x hxB
    constructor
    · intro hxp
      obtain ⟨i, s, rfl⟩ := hB_mem x hxB
      set iv := i.val
      have hlt : iv < p ^ m := i.val_lt
      have hys_p : (y ^ s.val) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hy_pow, one_pow]
      rw [hpow_p (y ^ s.val) (s.val * t) (fun r => by
        simpa [mul_assoc] using hy_conj s.val r) iv, hys_p, mul_one] at hxp
      have hdvd : orderOf a ∣ p * iv := orderOf_dvd_of_pow_eq_one hxp
      rw [ha_ord, ← hpm] at hdvd
      have hdvd' : p ^ (m - 1) ∣ iv := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
      obtain ⟨u, hu⟩ := hdvd'
      have hu_lt : u < p := by
        rw [hu, ← hpm] at hlt
        have hpos : 0 < p ^ (m - 1) := pow_pos hp.pos _
        nlinarith
      refine ⟨(u : ZMod p), s, ?_⟩
      rw [ZMod.val_natCast_of_lt hu_lt]
      dsimp only [z]
      rw [← pow_mul, ← hu]
    · rintro ⟨u, v, rfl⟩
      rw [Commute.mul_pow (Commute.pow_pow hzy.symm u.val v.val) p,
        ← pow_mul, mul_comm u.val p, pow_mul, hz_pow, one_pow,
        ← pow_mul, mul_comm v.val p, pow_mul, hy_pow, one_pow, one_mul]
  let E : Subgroup P :=
    { carrier := {x : P | x ∈ B ∧ x ^ p = 1}
      one_mem' := ⟨B.one_mem, one_pow p⟩
      mul_mem' := fun {x₁ x₂} h₁ h₂ => by
        refine ⟨B.mul_mem h₁.1 h₂.1, ?_⟩
        obtain ⟨u₁, v₁, rfl⟩ := (hB_powp_iff x₁ h₁.1).mp h₁.2
        obtain ⟨u₂, v₂, rfl⟩ := (hB_powp_iff x₂ h₂.1).mp h₂.2
        rw [hB_powp_iff _ (B.mul_mem h₁.1 h₂.1)]
        refine ⟨u₁ + u₂, v₁ + v₂, ?_⟩
        rw [ZMod.val_add, ZMod.val_add, pow_add_mod_of_pow_eq_one_aux hz_pow,
          pow_add_mod_of_pow_eq_one_aux hy_pow]
        have hc : z ^ u₂.val * y ^ v₁.val = y ^ v₁.val * z ^ u₂.val :=
          Commute.pow_pow hzy.symm _ _
        calc z ^ u₁.val * y ^ v₁.val * (z ^ u₂.val * y ^ v₂.val)
            = z ^ u₁.val * (y ^ v₁.val * z ^ u₂.val) * y ^ v₂.val := by group
          _ = z ^ u₁.val * (z ^ u₂.val * y ^ v₁.val) * y ^ v₂.val := by rw [← hc]
          _ = _ := by group
      inv_mem' := fun {x} hx => ⟨B.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  have hEnorm : E.Normal := by
    constructor
    intro x hx g
    exact ⟨hBnorm.conj_mem x hx.1 g, by rw [conj_pow, hx.2, mul_one, mul_inv_cancel]⟩
  have hzB : z ∈ B := by
    have h1 : QuotientGroup.mk' A z = 1 := (QuotientGroup.eq_one_iff z).mpr (A.pow_mem haA _)
    change QuotientGroup.mk' A z ∈ Subgroup.zpowers q
    rw [h1]; exact (Subgroup.zpowers q).one_mem
  have hyB : y ∈ B := by
    change QuotientGroup.mk' A y ∈ Subgroup.zpowers q
    rw [hqy]; exact Subgroup.mem_zpowers q
  have hE_card : Nat.card E = p ^ 2 := by
    let φ : ZMod p × ZMod p → E := fun r =>
      ⟨z ^ r.1.val * y ^ r.2.val,
        B.mul_mem (B.pow_mem hzB _) (B.pow_mem hyB _),
        (hB_powp_iff _ (B.mul_mem (B.pow_mem hzB _) (B.pow_mem hyB _))).mpr ⟨r.1, r.2, rfl⟩⟩
    have hsurj : Function.Surjective φ := by
      rintro ⟨x, hxB, hxp⟩
      obtain ⟨u, v, rfl⟩ := (hB_powp_iff x hxB).mp hxp
      exact ⟨(u, v), rfl⟩
    have hinj : Function.Injective φ := by
      rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
      have h1 : z ^ u₁.val * y ^ v₁.val = z ^ u₂.val * y ^ v₂.val := congrArg Subtype.val h
      have hv : v₁ = v₂ := by
        have hz1A : QuotientGroup.mk' A z = 1 := (QuotientGroup.eq_one_iff z).mpr (A.pow_mem haA _)
        have hq1 := congrArg (QuotientGroup.mk' A) h1
        simp only [map_mul, map_pow, hz1A, one_pow, one_mul, hqy] at hq1
        exact zmod_eq_of_pow_eq hq_ord hq1
      subst hv
      exact Prod.ext (zmod_eq_of_pow_eq hz_ord (mul_right_cancel h1)) rfl
    rw [← Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card,
      Fintype.card_prod, ZMod.card, sq]
  have hE_iso : Multiplicative (ZMod p) × Multiplicative (ZMod p) ≃* E :=
    mulEquivElemAbTwo hp hE_card ⟨z, hzB, hz_pow⟩ ⟨y, hyB, hy_pow⟩
      (Subtype.ext hz_pow) (Subtype.ext hy_pow) (Subtype.ext hzy.symm)
      (fun h => by
        have hz1 : z = 1 := congrArg Subtype.val h
        rw [hz1, orderOf_one] at hz_ord
        exact hp.ne_one hz_ord.symm)
      (by rintro ⟨j, hj⟩
          exact hy_not_A (by
            have h1 : z ^ j = y := congrArg Subtype.val hj
            rw [← h1]; exact A.zpow_mem (A.pow_mem haA _) j))
  exact ⟨E, hEnorm, ⟨hE_iso.symm⟩⟩

/-- `p = 2, m ≥ 3` automorphism exclusion helper: rules out `α₁ = 1 + 2^(m-1)` via a normal `V_4`. -/
private theorem not_mem_alpha_one_of_no_normal_kleinFour {m : ℕ} (hm3 : 3 ≤ m)
    {P : Type*} [Group P] [Fintype P] (A : Subgroup P) [hAnorm : A.Normal]
    (a : P) (haA : a ∈ A) (ha_ord : orderOf a = 2 ^ m)
    (ha_gen : ∀ x ∈ A, ∃ k : ZMod (2 ^ m), x = a ^ k.val)
    (rawR : P → ZMod (2 ^ m)) (hrawR_pow : ∀ (g : P) (k : ℕ), g * a ^ k * g⁻¹ = a ^ (k * (rawR g).val))
    (ρ : (P ⧸ A) →* (ZMod (2 ^ m))ˣ) (hρ_val : ∀ g : P, (ρ (QuotientGroup.mk' A g)).val = rawR g)
    (hρ_inj : Function.Injective ρ) (hPA_comm : IsMulCommutative (P ⧸ A))
    (hno : ∀ E : Subgroup P, E.Normal →
      ¬ Nonempty (E ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))
    (g : P) :
    rawR g ≠ 1 + ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have ha_pow : a ^ (2 ^ m) = 1 := by have := pow_orderOf_eq_one a; rwa [ha_ord] at this
  have h2m : 2 * 2 ^ (m - 1) = 2 ^ m := by rw [← pow_succ']; congr 1; omega
  have h2m2 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
  let α₁ : ZMod (2 ^ m) := 1 + ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m))
  intro hrg
  let q : P ⧸ A := QuotientGroup.mk' A g
  have hα₁_sq : α₁ ^ 2 = 1 := by
    dsimp only [α₁]
    have hsq : ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) * ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← pow_add]
      exact Nat.pow_dvd_pow 2 (by omega)
    have h2h : (2 : ZMod (2 ^ m)) * ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0 := by
      have hcast : (2 : ZMod (2 ^ m)) * ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) =
          ((2 * 2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) := by push_cast; rfl
      rw [hcast, h2m, ZMod.natCast_self]
    calc (1 + ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m))) ^ 2
        = 1 + (2 : ZMod (2 ^ m)) * ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) +
          ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) * ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) := by ring
      _ = 1 := by rw [h2h, hsq]; ring
  have hq2 : q ^ 2 = 1 := hρ_inj (by
    rw [map_pow, map_one]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, hρ_val g, hrg, hα₁_sq])
  have hα₁_ne1 : α₁ ≠ 1 := by
    intro h1
    have h0 : ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0 := by linear_combination h1
    have hdvd : 2 ^ m ∣ 2 ^ (m - 1) := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
    omega
  have hg_not_A : g ∉ A := by
    intro hgA
    have hq1 : q = 1 := (QuotientGroup.eq_one_iff g).mpr hgA
    have h1 : rawR g = 1 := by
      have h' := congrArg Units.val (congrArg ρ hq1)
      rw [map_one, Units.val_one] at h'
      rw [← hρ_val g]
      exact h'
    exact hα₁_ne1 (hrg.symm.trans h1)
  have hα₁_val : α₁.val = 1 + 2 ^ (m - 1) := by
    dsimp only [α₁]
    have hlt : 1 + 2 ^ (m - 1) < 2 ^ m := by
      have : 2 ≤ 2 ^ (m - 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hcast : 1 + ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) =
        ((1 + 2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) := by push_cast; rfl
    rw [hcast, ZMod.val_natCast_of_lt hlt]
  have hg2A : g ^ 2 ∈ A := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' A (g ^ 2) = 1
    rw [map_pow]; exact hq2
  obtain ⟨k, hk⟩ := ha_gen (g ^ 2) hg2A
  have hk_even : 2 ∣ k.val := by
    set kv := k.val
    have hc : g * (g ^ 2) * g⁻¹ = g ^ 2 := by group
    rw [hk, hrawR_pow g kv, hrg, hα₁_val] at hc
    have h1 : a ^ (kv * 2 ^ (m - 1)) = 1 := by
      have hmul : kv * (1 + 2 ^ (m - 1)) = kv + kv * 2 ^ (m - 1) := by ring
      rw [hmul, pow_add] at hc
      exact mul_left_cancel (hc.trans (mul_one _).symm)
    have hdvd : orderOf a ∣ kv * 2 ^ (m - 1) := orderOf_dvd_of_pow_eq_one h1
    rw [ha_ord, ← h2m] at hdvd
    exact (Nat.mul_dvd_mul_iff_right (pow_pos (by decide : 0 < 2) (m - 1))).mp hdvd
  set c : ℕ := k.val / 2
  have hkc : k = ((2 * c : ℕ) : ZMod (2 ^ m)) := by
    rw [Nat.mul_div_cancel' hk_even, ZMod.natCast_zmod_val]
  let d : ZMod (2 ^ m) :=
    if 2 ∣ c then -((c : ℕ) : ZMod (2 ^ m))
    else ((2 ^ (m - 2) : ℕ) : ZMod (2 ^ m)) - ((c : ℕ) : ZMod (2 ^ m))
  have hd_eq : (2 : ZMod (2 ^ m)) * d + d * ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) + k = 0 := by
    rw [hkc, Nat.cast_mul, Nat.cast_ofNat]
    have h2h : (2 : ZMod (2 ^ m)) * ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0 := by
      have hcast : (2 : ZMod (2 ^ m)) * ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) =
          ((2 * 2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) := by push_cast; rfl
      rw [hcast, h2m, ZMod.natCast_self]
    have h2q : (2 : ZMod (2 ^ m)) * ((2 ^ (m - 2) : ℕ) : ZMod (2 ^ m)) =
        ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) := by
      have hcast : (2 : ZMod (2 ^ m)) * ((2 ^ (m - 2) : ℕ) : ZMod (2 ^ m)) =
          ((2 * 2 ^ (m - 2) : ℕ) : ZMod (2 ^ m)) := by push_cast; rfl
      rw [hcast, h2m2]
    have hqh : ((2 ^ (m - 2) : ℕ) : ZMod (2 ^ m)) * ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← pow_add]
      exact Nat.pow_dvd_pow 2 (by omega)
    dsimp only [d]
    split_ifs with hc2
    · obtain ⟨c', hc'⟩ := hc2
      rw [hc']
      push_cast at h2h ⊢
      linear_combination -((c' : ℕ) : ZMod (2 ^ m)) * h2h
    · set c' := c / 2
      have hc_eq : c = 2 * c' + 1 := by omega
      rw [hc_eq]
      push_cast at h2h h2q hqh ⊢
      linear_combination h2q + hqh - ((c' : ℕ) : ZMod (2 ^ m)) * h2h
  let y : P := a ^ d.val * g
  have hy_not_A : y ∉ A := fun hyA =>
    hg_not_A (by
      have h1 := A.mul_mem (A.inv_mem (A.pow_mem haA d.val)) hyA
      simpa [y] using h1)
  have hy_conj : ∀ i : ℕ, y * a ^ i * y⁻¹ = a ^ (i * (1 + 2 ^ (m - 1))) := by
    intro i
    calc y * a ^ i * y⁻¹ = a ^ d.val * (g * a ^ i * g⁻¹) * (a ^ d.val)⁻¹ := by
          simp only [y]; group
      _ = a ^ d.val * a ^ (i * (1 + 2 ^ (m - 1))) * (a ^ d.val)⁻¹ := by
          rw [hrawR_pow g i, hrg, hα₁_val]
      _ = a ^ (i * (1 + 2 ^ (m - 1))) := by
          rw [← pow_add, add_comm, pow_add, mul_inv_cancel_right]
  have hy2 : y ^ 2 = 1 := by
    calc y ^ 2 = a ^ d.val * (g * a ^ d.val * g⁻¹) * g ^ 2 := by
          simp only [sq, y]; group
      _ = a ^ d.val * a ^ (d.val * (1 + 2 ^ (m - 1))) * a ^ k.val := by
          rw [hrawR_pow g d.val, hrg, hα₁_val, hk]
      _ = a ^ (d.val + d.val * (1 + 2 ^ (m - 1)) + k.val) := by
          rw [pow_add, pow_add]
      _ = a ^ ((2 : ZMod (2 ^ m)) * d + d * ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) + k).val := by
          have hcast : (2 : ZMod (2 ^ m)) * d + d * ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) + k =
              (((d.val + d.val * (1 + 2 ^ (m - 1)) + k.val : ℕ)) : ZMod (2 ^ m)) := by
            push_cast [ZMod.natCast_zmod_val]; ring
          rw [hcast, ZMod.val_natCast, pow_mod_of_pow_eq_one ha_pow]
      _ = 1 := by rw [hd_eq, ZMod.val_zero, pow_zero]
  let B : Subgroup P := (Subgroup.zpowers q).comap (QuotientGroup.mk' A)
  have hBnorm : B.Normal := by
    have hzp : (Subgroup.zpowers q).Normal := by
      constructor
      intro n hn h
      rw [hPA_comm.is_comm.comm h n, mul_inv_cancel_right]
      exact hn
    exact Subgroup.Normal.comap hzp (QuotientGroup.mk' A)
  have hqy : QuotientGroup.mk' A y = q := by
    have h1 : QuotientGroup.mk' A (a ^ d.val) = 1 :=
      (QuotientGroup.eq_one_iff (a ^ d.val)).mpr (A.pow_mem haA d.val)
    change QuotientGroup.mk' A (a ^ d.val * g) = QuotientGroup.mk' A g
    rw [map_mul, h1, one_mul]
  have hB_mem : ∀ x ∈ B, (∃ i : ZMod (2 ^ m), x = a ^ i.val) ∨
      (∃ i : ZMod (2 ^ m), x = a ^ i.val * y) := by
    intro x hxB
    obtain ⟨j, hj⟩ := hxB
    change q ^ j = QuotientGroup.mk' A x at hj
    rw [zpow_eq_pow_zmod_val_aux hq2 j] at hj
    rcases zmod_two_eq_zero_or_one (j : ZMod 2) with hs | hs
    · left
      rw [hs, ZMod.val_zero, pow_zero] at hj
      exact ha_gen x ((QuotientGroup.eq_one_iff x).mp hj.symm)
    · right
      rw [hs, show (1 : ZMod 2).val = 1 from rfl, pow_one] at hj
      have hxyA : x * y⁻¹ ∈ A := by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' A (x * y⁻¹) = 1
        rw [map_mul, map_inv, ← hj, hqy, mul_inv_cancel]
      obtain ⟨i, hi⟩ := ha_gen (x * y⁻¹) hxyA
      exact ⟨i, by rw [← hi]; group⟩
  let z : P := a ^ (2 ^ (m - 1))
  have hz2 : z ^ 2 = 1 := by dsimp only [z]; rw [← pow_mul, mul_comm, h2m, ha_pow]
  have hz_ord : orderOf z = 2 := orderOf_pow_prime_pred_aux Nat.prime_two (by omega) ha_ord
  have hzy : y * z = z * y := by
    have h1 := hy_conj (2 ^ (m - 1))
    have hpow : a ^ (2 ^ (m - 1) * (1 + 2 ^ (m - 1))) = z := by
      dsimp only [z]
      rw [mul_add, mul_one, pow_add]
      have h0 : a ^ (2 ^ (m - 1) * 2 ^ (m - 1)) = 1 := by
        rw [← pow_add]
        obtain ⟨t, ht⟩ := Nat.pow_dvd_pow 2 (show m ≤ (m - 1) + (m - 1) by omega)
        rw [ht, pow_mul, ha_pow, one_pow]
      rw [h0, mul_one]
    rw [hpow] at h1
    calc y * z = (y * z * y⁻¹) * y := by group
      _ = z * y := by rw [h1]
  have hB_sq_iff : ∀ x ∈ B, x ^ 2 = 1 ↔ x = 1 ∨ x = z ∨ x = y ∨ x = z * y := by
    intro x hxB
    constructor
    · intro hx2
      rcases hB_mem x hxB with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · set v := i.val
        have hlt : v < 2 ^ m := i.val_lt
        rw [← pow_mul] at hx2
        have hdvd : orderOf a ∣ v * 2 := orderOf_dvd_of_pow_eq_one hx2
        rw [ha_ord, ← h2m, mul_comm (2 : ℕ)] at hdvd
        have hdvd' : 2 ^ (m - 1) ∣ v :=
          (Nat.mul_dvd_mul_iff_right (by decide : 0 < 2)).mp hdvd
        obtain ⟨t, ht⟩ := hdvd'
        have ht_lt : t < 2 := by
          rw [ht, ← h2m] at hlt
          have hpos : 0 < 2 ^ (m - 1) := pow_pos (by decide) _
          nlinarith
        interval_cases t
        · left; rw [ht, mul_zero, pow_zero]
        · right; left; rw [ht, mul_one]
      · set v := i.val
        have hlt : v < 2 ^ m := i.val_lt
        have hsq : (a ^ v * y) ^ 2 = a ^ (v * (2 + 2 ^ (m - 1))) := by
          calc (a ^ v * y) ^ 2 = a ^ v * (y * a ^ v * y⁻¹) * y ^ 2 := by
                simp only [sq]; group
            _ = a ^ v * a ^ (v * (1 + 2 ^ (m - 1))) * 1 := by rw [hy_conj, hy2]
            _ = a ^ (v * (2 + 2 ^ (m - 1))) := by rw [mul_one, ← pow_add]; congr 1; ring
        rw [hsq] at hx2
        have hdvd : orderOf a ∣ v * (2 + 2 ^ (m - 1)) := orderOf_dvd_of_pow_eq_one hx2
        have hfac : 2 + 2 ^ (m - 1) = 2 * (1 + 2 ^ (m - 2)) := by rw [← h2m2]; ring
        rw [ha_ord, hfac, ← h2m, ← mul_assoc, mul_comm v 2, mul_assoc] at hdvd
        have hdvd' : 2 ^ (m - 1) ∣ v * (1 + 2 ^ (m - 2)) :=
          (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
        have hcop : Nat.Coprime (2 ^ (m - 1)) (1 + 2 ^ (m - 2)) := by
          refine Nat.Coprime.pow_left (m - 1) ?_
          rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
          intro h2
          have h2d : 2 ∣ 2 ^ (m - 2) := dvd_pow_self 2 (by omega)
          exact absurd ((Nat.dvd_add_left h2d).mp h2) (by decide)
        obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_right hdvd'
        have ht_lt : t < 2 := by
          rw [ht, ← h2m] at hlt
          have hpos : 0 < 2 ^ (m - 1) := pow_pos (by decide) _
          nlinarith
        interval_cases t
        · right; right; left; rw [ht]; simp
        · right; right; right; rw [ht, mul_one]
    · rintro (rfl | rfl | rfl | rfl)
      · exact one_pow 2
      · exact hz2
      · exact hy2
      · rw [Commute.mul_pow hzy.symm 2, hz2, hy2, one_mul]
  let E : Subgroup P :=
    { carrier := {x : P | x ∈ B ∧ x ^ 2 = 1}
      one_mem' := ⟨B.one_mem, one_pow 2⟩
      mul_mem' := fun {x₁ x₂} h₁ h₂ => by
        refine ⟨B.mul_mem h₁.1 h₂.1, ?_⟩
        have h1 := (hB_sq_iff x₁ h₁.1).mp h₁.2
        have h2 := (hB_sq_iff x₂ h₂.1).mp h₂.2
        have hcomm : Commute x₁ x₂ := by
          change x₁ * x₂ = x₂ * x₁
          rcases h1 with rfl | rfl | rfl | rfl <;>
          rcases h2 with rfl | rfl | rfl | rfl <;>
          try simp
          all_goals first
            | exact hzy.symm
            | exact hzy
            | (calc z * (z * y) = z * (y * z) := by rw [hzy]
                _ = (z * y) * z := by group)
            | (calc (z * y) * z = z * (y * z) := by group
                _ = z * (z * y) := by rw [hzy])
            | (calc y * (z * y) = (y * z) * y := by group
                _ = (z * y) * y := by rw [hzy])
            | (calc (z * y) * y = (y * z) * y := by rw [← hzy]
                _ = y * (z * y) := by group)
        rw [Commute.mul_pow hcomm 2, h₁.2, h₂.2, one_mul]
      inv_mem' := fun {x} hx => ⟨B.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  have hEnorm : E.Normal := by
    constructor
    intro x hx h
    exact ⟨hBnorm.conj_mem x hx.1 h, by rw [conj_pow, hx.2, mul_one, mul_inv_cancel]⟩
  have hzB : z ∈ B := by
    have h1 : QuotientGroup.mk' A z = 1 := (QuotientGroup.eq_one_iff z).mpr (A.pow_mem haA _)
    change QuotientGroup.mk' A z ∈ Subgroup.zpowers q
    rw [h1]; exact (Subgroup.zpowers q).one_mem
  have hyB : y ∈ B := by
    change QuotientGroup.mk' A y ∈ Subgroup.zpowers q
    rw [hqy]; exact Subgroup.mem_zpowers q
  have hE_card : Nat.card E = 4 := by
    let φ : Fin 4 → E :=
      ![⟨1, B.one_mem, one_pow 2⟩, ⟨z, hzB, hz2⟩, ⟨y, hyB, hy2⟩,
        ⟨z * y, B.mul_mem hzB hyB,
          (hB_sq_iff _ (B.mul_mem hzB hyB)).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩]
    have hz1 : z ≠ 1 := fun h => by rw [h, orderOf_one] at hz_ord; omega
    have hzA : z ∈ A := A.pow_mem haA _
    have hzy_not_A : z * y ∉ A := fun h =>
      hy_not_A (by have := A.mul_mem (A.inv_mem hzA) h; simpa using this)
    have hne_y : ∀ x ∈ A, x ≠ y := fun x hx h => hy_not_A (h ▸ hx)
    have hne_zy : ∀ x ∈ A, x ≠ z * y := fun x hx h => hzy_not_A (h ▸ hx)
    have hφ_inj : Function.Injective φ := by
      intro i j hij
      have hv := congrArg (fun x : E => x.1) hij
      fin_cases i <;> fin_cases j <;> simp [φ] at hv ⊢
      all_goals first
        | exact absurd hv.symm hz1
        | exact absurd hv hz1
        | exact absurd hv (hne_y 1 A.one_mem)
        | exact absurd hv.symm (hne_y 1 A.one_mem)
        | exact absurd hv (hne_zy 1 A.one_mem)
        | exact absurd hv.symm (hne_zy 1 A.one_mem)
        | exact absurd hv (hne_y z hzA)
        | exact absurd hv.symm (hne_y z hzA)
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨x, hxB, hx2⟩
      rcases (hB_sq_iff x hxB).mp hx2 with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hE_iso : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ≃* E :=
    mulEquivElemAbTwo Nat.prime_two hE_card ⟨z, hzB, hz2⟩ ⟨y, hyB, hy2⟩
      (Subtype.ext hz2) (Subtype.ext hy2) (Subtype.ext hzy.symm)
      (fun h => by
        have hz1 : z = 1 := congrArg Subtype.val h
        rw [hz1, orderOf_one] at hz_ord; omega)
      (by rintro ⟨k', hk'⟩
          exact hy_not_A (by
            have h1 : z ^ k' = y := congrArg Subtype.val hk'
            rw [← h1]; exact A.zpow_mem (A.pow_mem haA _) k'))
  exact hno E hEnorm ⟨hE_iso.symm⟩

/-- **Normal `Z_p × Z_p` Existence / Classification Without Normal `Z_p × Z_p`.**
If `P` is a noncyclic finite `p`-group with no normal subgroup isomorphic to `Z_p × Z_p`,
then `p = 2` and `P` is isomorphic to a dihedral, generalized quaternion, or semidihedral
`2`-group. -/
theorem exists_normal_elemAb_two_or_dihedral_quaternion_semidihedral {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P) (hnc : ¬ IsCyclic P)
    (hno : ∀ E : Subgroup P, E.Normal →
      ¬ Nonempty (E ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))) :
    p = 2 ∧ ∃ n ≥ 3,
      Nonempty (P ≃* DihedralGroup (2 ^ (n - 1))) ∨
      Nonempty (P ≃* QuaternionGroup (2 ^ (n - 2))) ∨
      (4 ≤ n ∧ Nonempty (P ≃* SemidihedralGroup n)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  -- Pick a maximal normal abelian subgroup `A ◁ P`.
  let S : Finset (Subgroup P) :=
    Finset.univ.filter (fun H : Subgroup P => H.Normal ∧ IsMulCommutative H)
  have hbotS : (⊥ : Subgroup P) ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, inferInstance, ⟨⟨fun x y => ?_⟩⟩⟩
    exact Subsingleton.elim _ _
  obtain ⟨A, hAS, hAmax⟩ := S.exists_max_image (fun H => Nat.card H) ⟨⊥, hbotS⟩
  rw [Finset.mem_filter] at hAS
  have hAnorm : A.Normal := hAS.2.1
  have hAcomm : IsMulCommutative A := hAS.2.2
  -- Step 1: `C_P(A) = A`.
  have hCA : Subgroup.centralizer (A : Set P) = A := by
    refine le_antisymm ?_
      (fun x hx y hy => congrArg Subtype.val (hAcomm.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩))
    by_contra hnot
    let C := Subgroup.centralizer (A : Set P)
    have hAC : A ≤ C := fun x hx y hy => congrArg Subtype.val (hAcomm.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩)
    have hCnorm : C.Normal := inferInstance
    let Q : Subgroup (P ⧸ A) := C.map (QuotientGroup.mk' A)
    have hQnorm : Q.Normal :=
      Subgroup.Normal.map hCnorm (QuotientGroup.mk' A) (QuotientGroup.mk'_surjective A)
    have hQne : Q ≠ ⊥ := by
      intro hQbot
      apply hnot
      intro x hxC
      have hmem : QuotientGroup.mk' A x ∈ Q := ⟨x, hxC, rfl⟩
      rw [hQbot, Subgroup.mem_bot] at hmem
      exact (QuotientGroup.eq_one_iff x).mp hmem
    obtain ⟨q, hqQ, hqZ, hq_ord⟩ :=
      exists_central_orderOf_prime_of_normal hp (hP.to_quotient A) Q hQne
    obtain ⟨b, hbC, hbq⟩ := hqQ
    let B : Subgroup P := (Subgroup.zpowers q).comap (QuotientGroup.mk' A)
    have hzp_norm : (Subgroup.zpowers q).Normal := by
      constructor
      intro n hn g
      obtain ⟨k, rfl⟩ := hn
      have hc : g * q = q * g := Subgroup.mem_center_iff.mp hqZ g
      have hcz : g * q ^ k * g⁻¹ = q ^ k := by
        calc g * q ^ k * g⁻¹ = (q ^ k * g) * g⁻¹ := by rw [(Commute.zpow_right hc k).eq]
          _ = q ^ k := by group
      rw [hcz]
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
    have hBnorm : B.Normal := Subgroup.Normal.comap hzp_norm (QuotientGroup.mk' A)
    have hB_mem : ∀ x ∈ B, ∃ a ∈ A, ∃ k : ℤ, x = a * b ^ k := by
      intro x hxB
      obtain ⟨k, hk⟩ := hxB
      change q ^ k = QuotientGroup.mk' A x at hk
      rw [← hbq, ← map_zpow] at hk
      have ha : x * (b ^ k)⁻¹ ∈ A := by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' A (x * (b ^ k)⁻¹) = 1
        rw [map_mul, map_inv, ← hk, mul_inv_cancel]
      exact ⟨x * (b ^ k)⁻¹, ha, k, by group⟩
    have hBcomm : IsMulCommutative B := by
      refine ⟨⟨fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ => Subtype.ext ?_⟩⟩
      obtain ⟨a₁, ha₁, k₁, rfl⟩ := hB_mem x₁ hx₁
      obtain ⟨a₂, ha₂, k₂, rfl⟩ := hB_mem x₂ hx₂
      have ha₁a₂ : a₁ * a₂ = a₂ * a₁ :=
        congrArg Subtype.val (hAcomm.is_comm.comm ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩)
      have hba₁ : a₁ * b = b * a₁ := hbC a₁ ha₁
      have hba₂ : a₂ * b = b * a₂ := hbC a₂ ha₂
      have hc1 : b ^ k₁ * a₂ = a₂ * b ^ k₁ := (Commute.zpow_right hba₂ k₁).eq.symm
      have hc2 : b ^ k₂ * a₁ = a₁ * b ^ k₂ := (Commute.zpow_right hba₁ k₂).eq.symm
      have hbk : b ^ k₁ * b ^ k₂ = b ^ k₂ * b ^ k₁ := by rw [← zpow_add, add_comm, zpow_add]
      calc (a₁ * b ^ k₁) * (a₂ * b ^ k₂) = a₁ * (b ^ k₁ * a₂) * b ^ k₂ := by group
        _ = (a₁ * a₂) * (b ^ k₁ * b ^ k₂) := by rw [hc1]; group
        _ = (a₂ * a₁) * (b ^ k₂ * b ^ k₁) := by rw [ha₁a₂, hbk]
        _ = a₂ * (a₁ * b ^ k₂) * b ^ k₁ := by group
        _ = (a₂ * b ^ k₂) * (a₁ * b ^ k₁) := by rw [← hc2]; group
    have hBS : B ∈ S := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hBnorm, hBcomm⟩
    have hle_max := hAmax B hBS
    have hAB : A ≤ B := fun a ha => by
      change QuotientGroup.mk' A a ∈ Subgroup.zpowers q
      rw [show QuotientGroup.mk' A a = 1 from (QuotientGroup.eq_one_iff a).mpr ha]
      exact (Subgroup.zpowers q).one_mem
    have hbB : b ∈ B := by
      change QuotientGroup.mk' A b ∈ Subgroup.zpowers q
      rw [hbq]; exact Subgroup.mem_zpowers q
    have hb_not_A : b ∉ A := by
      intro hbA
      have hq1 : q = 1 := by rw [← hbq]; exact (QuotientGroup.eq_one_iff b).mpr hbA
      rw [hq1, orderOf_one] at hq_ord
      exact hp.ne_one hq_ord.symm
    have hlt_card : Nat.card A < Nat.card B := by
      have hne : A ≠ B := fun h => hb_not_A (h ▸ hbB)
      have hle' := Subgroup.card_le_of_le hAB
      by_contra hge
      have heq : Nat.card A = Nat.card B := by omega
      exact hne (Subgroup.eq_of_le_of_card_ge hAB heq.ge)
    omega
  -- Step 2: `A` is cyclic.
  have hAcyc : IsCyclic A := by
    by_contra hAnc
    let Ω : Subgroup P :=
      { carrier := {x : P | x ∈ A ∧ x ^ p = 1}
        one_mem' := ⟨A.one_mem, one_pow p⟩
        mul_mem' := fun {x y} hx hy => by
          refine ⟨A.mul_mem hx.1 hy.1, ?_⟩
          have hc : x * y = y * x := congrArg Subtype.val (hAcomm.is_comm.comm ⟨x, hx.1⟩ ⟨y, hy.1⟩)
          rw [Commute.mul_pow hc p, hx.2, hy.2, one_mul]
        inv_mem' := fun {x} hx => ⟨A.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
    have hΩnorm : Ω.Normal := by
      constructor
      intro x hx g
      refine ⟨hAnorm.conj_mem x hx.1 g, ?_⟩
      rw [conj_pow, hx.2, mul_one, mul_inv_cancel]
    have hΩ_card : p ^ 2 ≤ Nat.card Ω := by
      have hge :=
        prime_sq_le_card_pow_p_eq_one_of_abelian_not_isCyclic hp (hP.to_subgroup A) hAcomm hAnc
      let eΩ : {x : A // x ^ p = 1} ≃ Ω :=
        { toFun := fun x => ⟨x.1.1, x.1.2, by simpa using congrArg Subtype.val x.2⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, Subtype.ext (by simpa using y.2.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rwa [Nat.card_congr eΩ] at hge
    have hΩne : Ω ≠ ⊥ := by
      intro hbot
      rw [hbot, Subgroup.card_bot] at hΩ_card
      have : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
      omega
    obtain ⟨z, hzΩ, hzZ, hz_ord⟩ := exists_central_orderOf_prime_of_normal hp hP Ω hΩne
    let Z₀ : Subgroup P := Subgroup.zpowers z
    have hZ₀norm : Z₀.Normal := by
      constructor
      intro n hn g
      obtain ⟨k, rfl⟩ := hn
      have hc : g * z = z * g := Subgroup.mem_center_iff.mp hzZ g
      rw [show g * z ^ k * g⁻¹ = z ^ k by
        calc g * z ^ k * g⁻¹ = (z ^ k * g) * g⁻¹ := by rw [(Commute.zpow_right hc k).eq]
          _ = z ^ k := by group]
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
    have hZ₀_le : Z₀ ≤ Ω := Subgroup.zpowers_le.mpr hzΩ
    let QΩ : Subgroup (P ⧸ Z₀) := Ω.map (QuotientGroup.mk' Z₀)
    have hQΩnorm : QΩ.Normal :=
      Subgroup.Normal.map hΩnorm (QuotientGroup.mk' Z₀) (QuotientGroup.mk'_surjective Z₀)
    have hQΩne : QΩ ≠ ⊥ := by
      intro hbot
      have hle : Ω ≤ Z₀ := by
        intro x hx
        have hmem : QuotientGroup.mk' Z₀ x ∈ QΩ := ⟨x, hx, rfl⟩
        rw [hbot, Subgroup.mem_bot] at hmem
        exact (QuotientGroup.eq_one_iff x).mp hmem
      have hcard := Subgroup.card_le_of_le hle
      rw [show Nat.card Z₀ = p from by rw [Nat.card_zpowers, hz_ord]] at hcard
      have : p < p ^ 2 := by nlinarith [hp.two_le]
      omega
    obtain ⟨q, hqQΩ, hqZ, hq_ord⟩ :=
      exists_central_orderOf_prime_of_normal hp (hP.to_quotient Z₀) QΩ hQΩne
    obtain ⟨w, hwΩ, hwq⟩ := hqQΩ
    let E : Subgroup P := (Subgroup.zpowers q).comap (QuotientGroup.mk' Z₀)
    have hzp_norm : (Subgroup.zpowers q).Normal := by
      constructor
      intro n hn g
      obtain ⟨k, rfl⟩ := hn
      have hc : g * q = q * g := Subgroup.mem_center_iff.mp hqZ g
      rw [show g * q ^ k * g⁻¹ = q ^ k by
        calc g * q ^ k * g⁻¹ = (q ^ k * g) * g⁻¹ := by rw [(Commute.zpow_right hc k).eq]
          _ = q ^ k := by group]
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
    have hEnorm : E.Normal := Subgroup.Normal.comap hzp_norm (QuotientGroup.mk' Z₀)
    have hE_card : Nat.card E = p ^ 2 := by
      let ψ : E →* Subgroup.zpowers q :=
        ((QuotientGroup.mk' Z₀).comp E.subtype).codRestrict (Subgroup.zpowers q) (fun x => x.2)
      have hψ_surj : Function.Surjective ψ := by
        rintro ⟨y, hy⟩
        obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective Z₀ y
        refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
        change QuotientGroup.mk' Z₀ x ∈ Subgroup.zpowers q
        rw [hx]; exact hy
      have hker_card : Nat.card ψ.ker = p := by
        let eK : Z₀ ≃ ψ.ker :=
          { toFun := fun x =>
              have hq1 : QuotientGroup.mk' Z₀ x.1 = 1 := (QuotientGroup.eq_one_iff x.1).mpr x.2
              ⟨⟨x.1, by
                change QuotientGroup.mk' Z₀ x.1 ∈ Subgroup.zpowers q
                rw [hq1]; exact (Subgroup.zpowers q).one_mem⟩,
               Subtype.ext hq1⟩
            invFun := fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff x.1.1).mp (congrArg Subtype.val x.2)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Nat.card_congr eK, Nat.card_zpowers, hz_ord]
      have hcard_mul := Subgroup.card_mul_index ψ.ker
      rw [Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv,
        Nat.card_zpowers, hq_ord, hker_card, ← sq] at hcard_mul
      exact hcard_mul.symm
    have hzE : z ∈ E := by
      have h1 : QuotientGroup.mk' Z₀ z = 1 :=
        (QuotientGroup.eq_one_iff z).mpr (Subgroup.mem_zpowers z)
      change QuotientGroup.mk' Z₀ z ∈ Subgroup.zpowers q
      rw [h1]; exact (Subgroup.zpowers q).one_mem
    have hwE : w ∈ E := by
      change QuotientGroup.mk' Z₀ w ∈ Subgroup.zpowers q
      rw [hwq]; exact Subgroup.mem_zpowers q
    have hw_not_z : w ∉ Z₀ := by
      intro hwZ
      have hq1 : q = 1 := by rw [← hwq]; exact (QuotientGroup.eq_one_iff w).mpr hwZ
      rw [hq1, orderOf_one] at hq_ord
      exact hp.ne_one hq_ord.symm
    have hE_iso : Multiplicative (ZMod p) × Multiplicative (ZMod p) ≃* E :=
      mulEquivElemAbTwo hp hE_card ⟨z, hzE⟩ ⟨w, hwE⟩
        (Subtype.ext (by change z ^ p = 1; exact hzΩ.2))
        (Subtype.ext (by change w ^ p = 1; exact hwΩ.2))
        (Subtype.ext ((Subgroup.mem_center_iff.mp hzZ w).symm))
        (fun h => by
          have hz1 : z = 1 := congrArg Subtype.val h
          rw [hz1, orderOf_one] at hz_ord
          exact hp.ne_one hz_ord.symm)
        (by rintro ⟨k, hk⟩; exact hw_not_z ⟨k, congrArg Subtype.val hk⟩)
    exact hno E hEnorm ⟨hE_iso.symm⟩
  -- Step 3: `A = ⟨a⟩ ≃* Z_{p^m}` with `m ≥ 2`, and `P ⧸ A ↪ (ZMod (p^m))ˣ`.
  obtain ⟨m, hm_card⟩ := IsPGroup.iff_card.mp (hP.to_subgroup A)
  have hPA_nt : Nontrivial (P ⧸ A) := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have hAtop : A = ⊤ := by
      refine eq_top_iff.mpr fun x _ => ?_
      rw [← QuotientGroup.eq_one_iff]
      exact Subsingleton.elim _ _
    exact hnc ((isCyclic_iff_of_mulEquiv ((MulEquiv.subgroupCongr hAtop).trans Subgroup.topEquiv)).mp hAcyc)
  have hPA_card_gt1 : 1 < Nat.card (P ⧸ A) := Finite.one_lt_card_iff_nontrivial.mpr hPA_nt
  have hPA_dvd_aut : Nat.card (P ⧸ A) ∣ Nat.card (MulAut A) := by
    have h1 := index_centralizer_dvd_card_mulAut A
    rwa [hCA, Subgroup.index_eq_card] at h1
  have haut_eq : Nat.card (MulAut A) = Nat.totient (p ^ m) := by
    rw [IsCyclic.card_mulAut A, hm_card]
  have hm2 : 2 ≤ m := by
    by_contra hlt2
    have hPA_pg : IsPGroup p (P ⧸ A) := hP.to_quotient A
    obtain ⟨k, hkpos, hPA_card⟩ := (IsPGroup.nontrivial_iff_card (hG := hPA_pg)).mp hPA_nt
    have hp_dvd : p ∣ Nat.totient (p ^ m) := by
      rw [← haut_eq]
      exact (dvd_pow_self p (by omega)).trans (hPA_card ▸ hPA_dvd_aut)
    interval_cases m
    · simp at hp_dvd; exact hp.ne_one hp_dvd
    · rw [pow_one, Nat.totient_prime hp] at hp_dvd
      have := Nat.le_of_dvd (by have := hp.two_le; omega) hp_dvd
      have := hp.two_le
      omega
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  obtain ⟨aSub, haSub_gen⟩ := hAcyc.exists_generator
  let a : P := aSub.1
  have haA : a ∈ A := aSub.2
  have ha_ord : orderOf a = p ^ m := by
    have htop : Subgroup.zpowers aSub = ⊤ := by ext x; simp [haSub_gen x]
    have h1 : orderOf aSub = Nat.card A := by rw [← Nat.card_zpowers, htop, Subgroup.card_top]
    rw [← hm_card, ← h1, Subgroup.orderOf_coe]
  have ha_pow : a ^ (p ^ m) = 1 := by have h := pow_orderOf_eq_one a; rwa [ha_ord] at h
  have ha_gen : ∀ x ∈ A, ∃ k : ZMod (p ^ m), x = a ^ k.val := by
    intro x hx
    obtain ⟨k, hk⟩ := haSub_gen ⟨x, hx⟩
    have hx_eq : a ^ k = x := by simpa [a] using congrArg Subtype.val hk
    exact ⟨(k : ZMod (p ^ m)), by rw [← hx_eq, zpow_eq_pow_zmod_val_aux ha_pow]⟩
  have hconj_ex : ∀ g : P, ∃ r : ZMod (p ^ m), g * a * g⁻¹ = a ^ r.val := fun g =>
    ha_gen (g * a * g⁻¹) (hAnorm.conj_mem a haA g)
  let rawR : P → ZMod (p ^ m) := fun g => Classical.choose (hconj_ex g)
  have hrawR : ∀ g : P, g * a * g⁻¹ = a ^ (rawR g).val := fun g => Classical.choose_spec (hconj_ex g)
  have hrawR_pow : ∀ (g : P) (k : ℕ), g * a ^ k * g⁻¹ = a ^ (k * (rawR g).val) := by
    intro g k; rw [← conj_pow, hrawR g, ← pow_mul, mul_comm]
  have hrawR_unique : ∀ (g : P) (r : ZMod (p ^ m)), g * a * g⁻¹ = a ^ r.val → rawR g = r :=
    fun g r hr => zmod_eq_of_pow_eq ha_ord ((hrawR g).symm.trans hr)
  have hrawR_one : rawR 1 = 1 := by
    apply hrawR_unique 1 1
    have : Fact (1 < p ^ m) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
    simp [ZMod.val_one]
  have hrawR_mul : ∀ g₁ g₂ : P, rawR (g₁ * g₂) = rawR g₁ * rawR g₂ := by
    intro g₁ g₂
    apply hrawR_unique (g₁ * g₂) (rawR g₁ * rawR g₂)
    calc (g₁ * g₂) * a * (g₁ * g₂)⁻¹ = g₁ * (g₂ * a * g₂⁻¹) * g₁⁻¹ := by group
      _ = g₁ * a ^ (rawR g₂).val * g₁⁻¹ := by rw [hrawR g₂]
      _ = a ^ ((rawR g₂).val * (rawR g₁).val) := hrawR_pow g₁ _
      _ = a ^ (rawR g₁ * rawR g₂).val := by rw [ZMod.val_mul, pow_mod_of_pow_eq_one ha_pow, mul_comm]
  let ρP : P →* (ZMod (p ^ m))ˣ :=
    { toFun := fun g =>
        ⟨rawR g, rawR g⁻¹,
          by rw [← hrawR_mul, mul_inv_cancel, hrawR_one],
          by rw [← hrawR_mul, inv_mul_cancel, hrawR_one]⟩
      map_one' := Units.ext hrawR_one
      map_mul' := fun g₁ g₂ => Units.ext (hrawR_mul g₁ g₂) }
  have hρP_ker : ρP.ker = A := by
    ext g
    rw [MonoidHom.mem_ker, Units.ext_iff, Units.val_one]
    change rawR g = 1 ↔ g ∈ A
    constructor
    · intro h1
      rw [← hCA]
      intro x hxA
      obtain ⟨k, rfl⟩ := ha_gen x hxA
      have hga : g * a * g⁻¹ = a := by
        have : Fact (1 < p ^ m) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
        rw [hrawR g, h1, ZMod.val_one, pow_one]
      have hgk : g * a ^ k.val * g⁻¹ = a ^ k.val := by rw [← conj_pow, hga]
      calc a ^ k.val * g = (g * a ^ k.val * g⁻¹) * g := by rw [hgk]
        _ = g * a ^ k.val := by group
    · intro hgA
      apply hrawR_unique g 1
      have : Fact (1 < p ^ m) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
      have hcomm : g * a = a * g := congrArg Subtype.val (hAcomm.is_comm.comm ⟨g, hgA⟩ ⟨a, haA⟩)
      rw [ZMod.val_one, pow_one, hcomm, mul_inv_cancel_right]
  let ρ : (P ⧸ A) →* (ZMod (p ^ m))ˣ :=
    QuotientGroup.lift A ρP (fun g hg => hρP_ker.symm ▸ hg)
  have hρ_val : ∀ g : P, (ρ (QuotientGroup.mk' A g)).val = rawR g := fun _ => rfl
  have hρ_inj : Function.Injective ρ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change ρP g = 1 ↔ QuotientGroup.mk g = (1 : P ⧸ A)
    rw [← MonoidHom.mem_ker, hρP_ker, QuotientGroup.eq_one_iff]
  have hPA_comm : IsMulCommutative (P ⧸ A) := ⟨⟨fun x y => hρ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
  -- Step 4: Split `p = 2` vs `p` odd.
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨rfl, ?_⟩
    by_cases hm2_eq : m = 2
    · subst hm2_eq
      have hPA_card2 : Nat.card (P ⧸ A) = 2 := by
        have hle := Nat.card_le_card_of_injective ρ hρ_inj
        have hcard4 : Nat.card (ZMod (2 ^ 2))ˣ = 2 := by
          rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
        omega
      have hP_card : Fintype.card P = 2 ^ 3 := by
        rw [← Nat.card_eq_fintype_card, ← Subgroup.card_mul_index A, Subgroup.index_eq_card,
          hm_card, hPA_card2]
        norm_num
      obtain ⟨q, hq1⟩ := exists_ne (1 : P ⧸ A)
      obtain ⟨b, hbq⟩ := QuotientGroup.mk'_surjective A q
      have hb_not : b ∉ Subgroup.zpowers a := by
        intro hb
        exact hq1 (hbq ▸ (QuotientGroup.eq_one_iff b).mpr ((Subgroup.zpowers_le.mpr haA) hb))
      have hraw_b : rawR b = 3 := by
        have hne1 : rawR b ≠ 1 := fun h1 =>
          hb_not (by
            have hbA : b ∈ A := hρP_ker ▸ (MonoidHom.mem_ker.mpr (Units.ext h1))
            obtain ⟨k, hk⟩ := ha_gen b hbA
            exact ⟨(k.val : ℤ), by change a ^ (k.val : ℤ) = b; rw [zpow_natCast]; exact hk.symm⟩)
        have hunit : IsUnit (rawR b) := (ρP b).isUnit
        have h4 : ∀ x : ZMod 4, IsUnit x → x ≠ 1 → x = 3 := by
          have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
          intro x hx h1
          fin_cases x
          · exact absurd hx not_isUnit_zero
          · exact absurd rfl h1
          · exfalso
            have h20 : (2 : ZMod 4) * (2 : ZMod 4) = 0 := by decide
            have h2ne : (2 : ZMod 4) ≠ 0 := by decide
            exact h2ne (hx.mul_left_eq_zero.mp h20)
          · rfl
        exact h4 (rawR b) hunit hne1
      have hconj : b * a * b⁻¹ = a⁻¹ := by
        rw [hrawR b, hraw_b]
        show a ^ (3 : ZMod 4).val = a⁻¹
        rw [show (3 : ZMod 4).val = 3 from rfl]
        apply eq_inv_of_mul_eq_one_left
        calc a ^ 3 * a = a ^ 4 := by group
          _ = 1 := ha_pow
      have hb2A : b ^ 2 ∈ A := by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' A (b ^ 2) = 1
        rw [map_pow, hbq]
        have h := pow_card_eq_one (x := q)
        have hc : Fintype.card (P ⧸ A) = 2 := by rw [← Nat.card_eq_fintype_card]; exact hPA_card2
        rwa [hc] at h
      obtain ⟨k, hk⟩ := ha_gen (b ^ 2) hb2A
      have hb2_comm : b * (b ^ 2) * b⁻¹ = b ^ 2 := by group
      rw [hk, hrawR_pow b k.val, hraw_b, show (3 : ZMod 4).val = 3 from rfl] at hb2_comm
      have hk_cases : k = 0 ∨ k = 2 := by
        have h2k : a ^ (2 * k.val) = 1 := by
          have h1 : a ^ (k.val * 3) * a ^ k.val = a ^ (2 * k.val) := by
            rw [hb2_comm, ← pow_add, two_mul]
          have h4k : a ^ (k.val * 3) * a ^ k.val = 1 := by
            rw [← pow_add, show k.val * 3 + k.val = 2 ^ 2 * k.val by ring, pow_mul, ha_pow, one_pow]
          exact h1.symm.trans h4k
        have hdvd : orderOf a ∣ 2 * k.val := orderOf_dvd_of_pow_eq_one h2k
        rw [ha_ord] at hdvd
        have hlt := k.val_lt
        have hv : k.val = 0 ∨ k.val = 2 := by omega
        rcases hv with hv0 | hv2
        · left; exact (ZMod.val_eq_zero k).mp hv0
        · right; rw [← ZMod.natCast_zmod_val k, hv2]; rfl
      refine ⟨3, le_rfl, ?_⟩
      rcases hk_cases with rfl | rfl
      · left
        have hb2_1 : b ^ 2 = 1 := by simpa [ZMod.val_zero] using hk
        exact ⟨(mulEquivDihedralTwoPow (m := 2) le_rfl hP_card a b ha_ord hb_not hb2_1 hconj).symm⟩
      · right; left
        have hb2_a2 : b ^ 2 = a ^ 2 := by
          rw [show (2 : ZMod (2 ^ 2)).val = 2 from rfl] at hk; exact hk
        exact ⟨(mulEquivQuaternionTwoPow (m := 2) le_rfl hP_card a b ha_ord hb_not hb2_a2 hconj).symm⟩
    · -- Subcase `p = 2, m ≥ 3`:
      have hm3 : 3 ≤ m := by omega
      have h2m : 2 * 2 ^ (m - 1) = 2 ^ m := by rw [← pow_succ']; congr 1; omega
      have h2m2 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
      let α₁ : ZMod (2 ^ m) := 1 + ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m))
      have hno_α₁ : ∀ g : P, rawR g ≠ α₁ := fun g =>
        not_mem_alpha_one_of_no_normal_kleinFour hm3 A a haA ha_ord ha_gen rawR hrawR_pow
          ρ hρ_val hρ_inj hPA_comm hno g
      have hPA_sq1 : ∀ q : P ⧸ A, q ^ 2 = 1 := by
        intro q
        by_contra hq2_ne
        obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp (hP.to_quotient A) q
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hle : k ≤ 1 := by omega
          interval_cases k
          · rw [pow_zero] at hk
            exact hq2_ne (by rw [orderOf_eq_one_iff.mp hk, one_pow])
          · rw [pow_one] at hk
            have h := pow_orderOf_eq_one q; rw [hk] at h; exact hq2_ne h
        let q₀ : P ⧸ A := q ^ (2 ^ (k - 1))
        have hq₀_ord : orderOf q₀ = 2 := orderOf_pow_prime_pred_aux Nat.prime_two (by omega) hk
        have hq₀_sq : q₀ ^ 2 = 1 := by have h := pow_orderOf_eq_one q₀; rwa [hq₀_ord] at h
        have hq₀_ne1 : q₀ ≠ 1 := fun h => by rw [h, orderOf_one] at hq₀_ord; omega
        have hq₀_is_sq : q₀ = (q ^ (2 ^ (k - 2))) ^ 2 := by
          dsimp only [q₀]; rw [← pow_mul, mul_comm, ← pow_succ']; congr 2; omega
        obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk'_surjective A q₀
        obtain ⟨g₁, hg₁⟩ := QuotientGroup.mk'_surjective A (q ^ (2 ^ (k - 2)))
        have hrg₀_sq : (rawR g₀) ^ 2 = 1 := by
          have h1 := congrArg (fun u : (ZMod (2 ^ m))ˣ => u.val)
            (show ρ (q₀ ^ 2) = 1 by rw [hq₀_sq, map_one])
          rw [map_pow, ← hg₀, Units.val_pow_eq_pow_val, hρ_val g₀] at h1
          exact h1
        have hrg₀_is_sq : rawR g₀ = (rawR g₁) ^ 2 := by
          have h1 := congrArg (fun u : (ZMod (2 ^ m))ˣ => u.val) (congrArg ρ hq₀_is_sq)
          rw [← hg₀, ← hg₁, map_pow, Units.val_pow_eq_pow_val, hρ_val g₀, hρ_val g₁] at h1
          exact h1
        have hrg₀_ne1 : rawR g₀ ≠ 1 := fun h1 =>
          hq₀_ne1 (hρ_inj (by rw [map_one, ← hg₀]; exact Units.ext (by rw [hρ_val g₀, h1]; rfl)))
        have hnot := zmod_two_pow_not_sq_neg_one hm3 (rawR g₁)
        rcases zmod_two_pow_sq_eq_one_cases hm3 hrg₀_sq with h1 | hα₁ | hneg | hnegα
        · exact hrg₀_ne1 h1
        · exact hno_α₁ g₀ hα₁
        · exact hnot.1 (hrg₀_is_sq.symm.trans hneg)
        · exact hnot.2 (hrg₀_is_sq.symm.trans hnegα)
      obtain ⟨q, hq_ne1⟩ := exists_ne (1 : P ⧸ A)
      obtain ⟨b, hbq⟩ := QuotientGroup.mk'_surjective A q
      have hb_not : b ∉ Subgroup.zpowers a := fun hb =>
        hq_ne1 (hbq ▸ (QuotientGroup.eq_one_iff b).mpr ((Subgroup.zpowers_le.mpr haA) hb))
      have hrb_sq : (rawR b) ^ 2 = 1 := by
        have h1 := congrArg (fun u : (ZMod (2 ^ m))ˣ => u.val)
          (show ρ (q ^ 2) = 1 by rw [hPA_sq1 q, map_one])
        rw [map_pow, ← hbq, Units.val_pow_eq_pow_val, hρ_val b] at h1
        exact h1
      have hrb_ne1 : rawR b ≠ 1 := fun h1 =>
        hq_ne1 (hρ_inj (by rw [map_one, ← hbq]; exact Units.ext (by rw [hρ_val b, h1]; rfl)))
      have hrb_cases : rawR b = -1 ∨ rawR b = -1 + ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) := by
        rcases zmod_two_pow_sq_eq_one_cases hm3 hrb_sq with h1 | hα₁ | hneg | hnegα
        · exact absurd h1 hrb_ne1
        · exact absurd hα₁ (hno_α₁ b)
        · exact Or.inl hneg
        · exact Or.inr hnegα
      have hPA_eq2 : Nat.card (P ⧸ A) = 2 := by
        have hall : ∀ x : P ⧸ A, x = 1 ∨ x = q := by
          intro x
          by_cases hx1 : x = 1
          · exact Or.inl hx1
          right
          obtain ⟨g, hgx⟩ := QuotientGroup.mk'_surjective A x
          have hrg_sq : (rawR g) ^ 2 = 1 := by
            have h1 := congrArg (fun u : (ZMod (2 ^ m))ˣ => u.val)
              (show ρ (x ^ 2) = 1 by rw [hPA_sq1 x, map_one])
            rw [map_pow, ← hgx, Units.val_pow_eq_pow_val, hρ_val g] at h1
            exact h1
          have hrg_ne1 : rawR g ≠ 1 := fun h1 =>
            hx1 (hρ_inj (by rw [map_one, ← hgx]; exact Units.ext (by rw [hρ_val g, h1]; rfl)))
          have hrg_cases : rawR g = -1 ∨ rawR g = -1 + ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) := by
            rcases zmod_two_pow_sq_eq_one_cases hm3 hrg_sq with h1 | hα₁ | hneg | hnegα
            · exact absurd h1 hrg_ne1
            · exact absurd hα₁ (hno_α₁ g)
            · exact Or.inl hneg
            · exact Or.inr hnegα
          have hprod_ne : (-1 : ZMod (2 ^ m)) * (-1 + ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m))) = α₁ := by
            have h2h : (2 : ZMod (2 ^ m)) * ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0 := by
              have hcast : (2 : ZMod (2 ^ m)) * ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) =
                  ((2 * 2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) := by push_cast; rfl
              rw [hcast, h2m, ZMod.natCast_self]
            dsimp only [α₁]; linear_combination -h2h
          rcases hrg_cases with hrg | hrg <;> rcases hrb_cases with hrb | hrb
          · exact hρ_inj (Units.ext (by rw [← hgx, ← hbq, hρ_val g, hρ_val b, hrg, hrb]))
          · exfalso; apply hno_α₁ (g * b); rw [hrawR_mul, hrg, hrb, hprod_ne]
          · exfalso; apply hno_α₁ (b * g); rw [hrawR_mul, hrb, hrg, hprod_ne]
          · exact hρ_inj (Units.ext (by rw [← hgx, ← hbq, hρ_val g, hρ_val b, hrg, hrb]))
        let e2 : Fin 2 ≃ P ⧸ A :=
          Equiv.ofBijective ![1, q] ⟨by
            intro i j hij
            fin_cases i <;> fin_cases j <;> simp at hij ⊢
            · exact absurd hij.symm hq_ne1
            · exact absurd hij hq_ne1,
            fun x => (hall x).elim (fun h => ⟨0, h.symm⟩) (fun h => ⟨1, h.symm⟩)⟩
        rw [← Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hP_card : Fintype.card P = 2 ^ (m + 1) := by
        rw [← Nat.card_eq_fintype_card, ← Subgroup.card_mul_index A, Subgroup.index_eq_card,
          hm_card, hPA_eq2, pow_succ]
      have hb2A : b ^ 2 ∈ A := by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' A (b ^ 2) = 1
        rw [map_pow, hbq]; exact hPA_sq1 q
      obtain ⟨k, hk⟩ := ha_gen (b ^ 2) hb2A
      refine ⟨m + 1, by omega, ?_⟩
      rcases hrb_cases with hrb | hrb
      · have hconj : b * a * b⁻¹ = a⁻¹ := by
          rw [hrawR b, hrb]
          apply eq_inv_of_mul_eq_one_left
          rw [← pow_succ, show (-1 : ZMod (2 ^ m)).val + 1 = 2 ^ m by
            have h1 : (-1 : ZMod (2 ^ m)) = ((2 ^ m - 1 : ℕ) : ZMod (2 ^ m)) := by
              rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), ZMod.natCast_self, Nat.cast_one,
                zero_sub]
            rw [h1, ZMod.val_natCast_of_lt (Nat.sub_lt (pow_pos (by decide) m) (by decide))]
            have := Nat.one_le_pow m 2 (by decide); omega]
          exact ha_pow
        have hk_cases : k.val = 0 ∨ k.val = 2 ^ (m - 1) := by
          set v := k.val
          have hlt : v < 2 ^ m := k.val_lt
          have hc : b * (b ^ 2) * b⁻¹ = b ^ 2 := by group
          rw [hk, ← conj_pow, hconj, inv_pow] at hc
          have hsq : a ^ (2 * v) = 1 := by
            rw [two_mul, pow_add]
            calc a ^ v * a ^ v = (a ^ v)⁻¹ * a ^ v := by rw [hc]
              _ = 1 := inv_mul_cancel _
          have hdvd : orderOf a ∣ 2 * v := orderOf_dvd_of_pow_eq_one hsq
          rw [ha_ord, ← h2m] at hdvd
          obtain ⟨t, ht⟩ := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
          have ht_lt : t < 2 := by
            rw [ht, ← h2m] at hlt
            have hpos : 0 < 2 ^ (m - 1) := pow_pos (by decide) _
            nlinarith
          interval_cases t
          · left; omega
          · right; omega
        rcases hk_cases with h0 | hh
        · left
          have hb2_1 : b ^ 2 = 1 := by rw [hk, h0, pow_zero]
          simpa [Nat.add_sub_cancel] using
            (⟨(mulEquivDihedralTwoPow (by omega) hP_card a b ha_ord hb_not hb2_1 hconj).symm⟩ :
              Nonempty (P ≃* DihedralGroup (2 ^ m)))
        · right; left
          have hb2_z : b ^ 2 = a ^ (2 ^ (m - 1)) := by rw [hk, hh]
          have hsub : m + 1 - 2 = m - 1 := by omega
          rw [hsub]
          exact ⟨(mulEquivQuaternionTwoPow (by omega) hP_card a b ha_ord hb_not hb2_z hconj).symm⟩
      · have hrb_val : (rawR b).val = 2 ^ (m - 1) - 1 := by
          rw [hrb]
          have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
          have hcast : (-1 : ZMod (2 ^ m)) + ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) =
              ((2 ^ (m - 1) - 1 : ℕ) : ZMod (2 ^ m)) := by
            rw [Nat.cast_sub h1, Nat.cast_one]; ring
          have hlt : 2 ^ (m - 1) - 1 < 2 ^ m := by
            have := pow_pos (by decide : 0 < 2) (m - 1); omega
          rw [hcast, ZMod.val_natCast_of_lt hlt]
        have hconj : b * a * b⁻¹ = a ^ (2 ^ (m - 1) - 1) := by rw [hrawR b, hrb_val]
        have hk_cases : k.val = 0 ∨ k.val = 2 ^ (m - 1) := by
          set v := k.val
          have hlt : v < 2 ^ m := k.val_lt
          have hc : b * (b ^ 2) * b⁻¹ = b ^ 2 := by group
          rw [hk, hrawR_pow b v, hrb_val] at hc
          have hmul : a ^ (v * (2 ^ (m - 1) - 1) + v) = a ^ (2 * v) := by
            rw [pow_add, hc, two_mul, pow_add]
          have h2eq : v * (2 ^ (m - 1) - 1) + v = v * 2 ^ (m - 1) := by
            have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
            zify [h1]; ring
          rw [h2eq] at hmul
          have hdiff : a ^ (v * (2 ^ (m - 1) - 2)) = 1 := by
            have h2le : 2 ≤ 2 ^ (m - 1) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            have hadd : v * (2 ^ (m - 1) - 2) + 2 * v = v * 2 ^ (m - 1) := by
              zify [h2le]; ring
            have h1 : a ^ (v * (2 ^ (m - 1) - 2)) * a ^ (2 * v) = 1 * a ^ (2 * v) := by
              rw [← pow_add, hadd, hmul, one_mul]
            exact mul_right_cancel h1
          have hdvd : orderOf a ∣ v * (2 ^ (m - 1) - 2) := orderOf_dvd_of_pow_eq_one hdiff
          have hfac : 2 ^ (m - 1) - 2 = 2 * (2 ^ (m - 2) - 1) := by
            have h1 : 1 ≤ 2 ^ (m - 2) := Nat.one_le_pow _ _ (by decide)
            omega
          rw [ha_ord, hfac, ← h2m, ← mul_assoc, mul_comm v 2, mul_assoc] at hdvd
          have hdvd' : 2 ^ (m - 1) ∣ v * (2 ^ (m - 2) - 1) :=
            (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
          have hcop : Nat.Coprime (2 ^ (m - 1)) (2 ^ (m - 2) - 1) := by
            refine Nat.Coprime.pow_left (m - 1) ?_
            rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
            intro h2
            have h2d : 2 ∣ 2 ^ (m - 2) := dvd_pow_self 2 (by omega)
            have h1 : 1 ≤ 2 ^ (m - 2) := Nat.one_le_pow _ _ (by decide)
            have h1dvd : 2 ∣ 1 := by
              have hsum := Nat.dvd_sub h2d h2
              have heq : 2 ^ (m - 2) - (2 ^ (m - 2) - 1) = 1 := by omega
              rwa [heq] at hsum
            exact absurd h1dvd (by decide)
          obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_right hdvd'
          have ht_lt : t < 2 := by
            rw [ht, ← h2m] at hlt
            have hpos : 0 < 2 ^ (m - 1) := pow_pos (by decide) _
            nlinarith
          interval_cases t
          · left; omega
          · right; omega
        right; right
        refine ⟨by omega, ?_⟩
        rcases hk_cases with h0 | hh
        · have hb2_1 : b ^ 2 = 1 := by rw [hk, h0, pow_zero]
          exact ⟨(mulEquivSemidihedralTwoPow hm3 hP_card a b ha_ord hb_not hb2_1 hconj).symm⟩
        · let b' : P := a * b
          have hb'_not : b' ∉ Subgroup.zpowers a := fun h =>
            hb_not (by
              have := (Subgroup.zpowers a).mul_mem
                ((Subgroup.zpowers a).inv_mem (Subgroup.mem_zpowers a)) h
              simpa [b'] using this)
          have hb'_conj : b' * a * b'⁻¹ = a ^ (2 ^ (m - 1) - 1) := by
            calc b' * a * b'⁻¹ = a * (b * a * b⁻¹) * a⁻¹ := by simp only [b']; group
              _ = a * a ^ (2 ^ (m - 1) - 1) * a⁻¹ := by rw [hconj]
              _ = a ^ (2 ^ (m - 1) - 1) := by rw [← pow_succ', pow_succ, mul_inv_cancel_right]
          have hb'2 : b' ^ 2 = 1 := by
            have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
            calc b' ^ 2 = a * (b * a * b⁻¹) * b ^ 2 := by simp only [sq, b']; group
              _ = a * a ^ (2 ^ (m - 1) - 1) * a ^ (2 ^ (m - 1)) := by rw [hconj, hk, hh]
              _ = a ^ (1 + (2 ^ (m - 1) - 1)) * a ^ (2 ^ (m - 1)) := by rw [pow_add, pow_one]
              _ = a ^ (1 + (2 ^ (m - 1) - 1) + 2 ^ (m - 1)) := by rw [← pow_add]
              _ = a ^ (2 ^ m) := by congr 1; omega
              _ = 1 := ha_pow
          exact ⟨(mulEquivSemidihedralTwoPow hm3 hP_card a b' ha_ord hb'_not hb'2 hb'_conj).symm⟩
  · exfalso
    obtain ⟨E, hEnorm, hEiso⟩ := exists_normal_elemAb_two_of_selfCentralizing_cyclic_odd
      hp hp2 hm2 hP A hPA_nt a haA ha_ord ha_gen rawR hrawR_pow ρ hρ_val hρ_inj hPA_comm
    exact hno E hEnorm hEiso

/-! ### Reusable embedding constructors for `Z_{p^c} × Z_p` and `ModularPGroup p (c + 1)` -/

private theorem not_isCyclic_zmod_pow_mul_zmod {p c : ℕ} (hp : p.Prime) (hc : 1 ≤ c) :
    ¬ IsCyclic (Multiplicative (ZMod (p ^ c)) × Multiplicative (ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ c) := ⟨pow_ne_zero c hp.ne_zero⟩
  intro hcyc
  have hle : Fintype.card {x : Multiplicative (ZMod (p ^ c)) × Multiplicative (ZMod p) //
      x ^ p = 1} ≤ p := by
    have := IsCyclic.card_pow_eq_one_le
      (α := Multiplicative (ZMod (p ^ c)) × Multiplicative (ZMod p)) hp.pos
    simpa [Fintype.card_subtype] using this
  have hge : p ^ 2 ≤ Nat.card {x : Multiplicative (ZMod (p ^ c)) × Multiplicative (ZMod p) //
      x ^ p = 1} := by
    have hmul : p * p ^ (c - 1) = p ^ c := by rw [← pow_succ', Nat.sub_add_cancel hc]
    let emb : ZMod p × ZMod p →
        {x : Multiplicative (ZMod (p ^ c)) × Multiplicative (ZMod p) // x ^ p = 1} := fun q =>
      ⟨(Multiplicative.ofAdd ((q.1.val * p ^ (c - 1) : ℕ) : ZMod (p ^ c)),
        Multiplicative.ofAdd q.2), by
        apply Prod.ext
        · apply Multiplicative.toAdd.injective
          change (p : ℕ) • ((q.1.val * p ^ (c - 1) : ℕ) : ZMod (p ^ c)) = 0
          rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
          have : p * (q.1.val * p ^ (c - 1)) = p ^ c * q.1.val := by rw [← hmul]; ring
          rw [this]; exact dvd_mul_right _ _
        · apply Multiplicative.toAdd.injective
          change (p : ℕ) • q.2 = 0
          rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
    have hinj : Function.Injective emb := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have h1 := congrArg (fun x => (Multiplicative.toAdd x.1.1).val) h
      have h2 := congrArg (fun x => Multiplicative.toAdd x.1.2) h
      have hlt : ∀ a : ZMod p, a.val * p ^ (c - 1) < p ^ c := fun a => by
        rw [← hmul]; exact Nat.mul_lt_mul_of_pos_right a.val_lt (pow_pos hp.pos _)
      simp only [emb, toAdd_ofAdd, ZMod.val_natCast_of_lt (hlt _)] at h1 h2
      exact Prod.ext (ZMod.val_injective p (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) h1)) h2
    have hle' := Nat.card_le_card_of_injective emb hinj
    rw [Nat.card_eq_fintype_card (α := ZMod p × ZMod p), Fintype.card_prod, ZMod.card, ← sq] at hle'
    exact hle'
  rw [Nat.card_eq_fintype_card] at hge
  have hlt : p < p ^ 2 := by nlinarith [hp.two_le]
  omega

/-- Construct an injective homomorphism `Z_{p^c} × Z_p →* G` sending `(1, 0) ↦ u` and
`(0, 1) ↦ z`, given `orderOf u = p^c`, `orderOf z = p`, `u * z = z * u`, and
`u^(p^(c-1)) ∉ ⟨z⟩`. -/
private def mkZModPowMulZModHom {p c : ℕ} (hp : p.Prime) (hc : 1 ≤ c) {G : Type*} [Group G]
    (u z : G) (hu_ord : orderOf u = p ^ c) (hz_ord : orderOf z = p)
    (hcomm : u * z = z * u) (hdisj : u ^ (p ^ (c - 1)) ∉ Subgroup.zpowers z) :
    {f : (Multiplicative (ZMod (p ^ c)) × Multiplicative (ZMod p)) →* G // Function.Injective f} := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ c) := ⟨pow_ne_zero c hp.ne_zero⟩
  have hu_pow : u ^ (p ^ c) = 1 := by have h := pow_orderOf_eq_one u; rwa [hu_ord] at h
  have hz_pow : z ^ p = 1 := by have h := pow_orderOf_eq_one z; rwa [hz_ord] at h
  let f : (Multiplicative (ZMod (p ^ c)) × Multiplicative (ZMod p)) →* G :=
    { toFun := fun g => u ^ (Multiplicative.toAdd g.1).val * z ^ (Multiplicative.toAdd g.2).val
      map_one' := by simp [ZMod.val_zero]
      map_mul' := fun g₁ g₂ => by
        have hx : u ^ (Multiplicative.toAdd (g₁.1 * g₂.1)).val =
            u ^ (Multiplicative.toAdd g₁.1).val * u ^ (Multiplicative.toAdd g₂.1).val := by
          change u ^ (Multiplicative.toAdd g₁.1 + Multiplicative.toAdd g₂.1).val = _
          rw [ZMod.val_add]; exact pow_add_mod_of_pow_eq_one_aux hu_pow _ _
        have hy : z ^ (Multiplicative.toAdd (g₁.2 * g₂.2)).val =
            z ^ (Multiplicative.toAdd g₁.2).val * z ^ (Multiplicative.toAdd g₂.2).val := by
          change z ^ (Multiplicative.toAdd g₁.2 + Multiplicative.toAdd g₂.2).val = _
          rw [ZMod.val_add]; exact pow_add_mod_of_pow_eq_one_aux hz_pow _ _
        have hcp := Commute.pow_pow hcomm (Multiplicative.toAdd g₂.1).val (Multiplicative.toAdd g₁.2).val
        change u ^ (Multiplicative.toAdd (g₁.1 * g₂.1)).val *
            z ^ (Multiplicative.toAdd (g₁.2 * g₂.2)).val = _
        rw [hx, hy]
        calc u ^ (Multiplicative.toAdd g₁.1).val * u ^ (Multiplicative.toAdd g₂.1).val *
              (z ^ (Multiplicative.toAdd g₁.2).val * z ^ (Multiplicative.toAdd g₂.2).val)
            = u ^ (Multiplicative.toAdd g₁.1).val *
              (u ^ (Multiplicative.toAdd g₂.1).val * z ^ (Multiplicative.toAdd g₁.2).val) *
              z ^ (Multiplicative.toAdd g₂.2).val := by group
          _ = u ^ (Multiplicative.toAdd g₁.1).val *
              (z ^ (Multiplicative.toAdd g₁.2).val * u ^ (Multiplicative.toAdd g₂.1).val) *
              z ^ (Multiplicative.toAdd g₂.2).val := by rw [hcp.eq]
          _ = _ := by group }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_one']
    intro g
    constructor
    · intro hfg
      by_contra hg1
      have hHpg : IsPGroup p (Multiplicative (ZMod (p ^ c)) × Multiplicative (ZMod p)) := by
        refine IsPGroup.of_card (n := c + 1) ?_
        rw [Nat.card_eq_fintype_card]; simp [ZMod.card, pow_succ]
      obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hHpg g
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero] at hk
        exact hg1 (orderOf_eq_one_iff.mp hk)
      let g' := g ^ (p ^ (k - 1))
      have hg'_ord : orderOf g' = p := orderOf_pow_prime_pred_aux hp hk1 hk
      have hg'_ne : g' ≠ 1 := fun h => by rw [h, orderOf_one] at hg'_ord; exact hp.ne_one hg'_ord.symm
      have hg'_pow : g' ^ p = 1 := by have h := pow_orderOf_eq_one g'; rwa [hg'_ord] at h
      have hfg' : f g' = 1 := by rw [map_pow, hfg, one_pow]
      have hx'_dvd : p ^ (c - 1) ∣ (Multiplicative.toAdd g'.1).val := by
        set v := (Multiplicative.toAdd g'.1).val
        have hx'_pow : g'.1 ^ p = 1 := congrArg Prod.fst hg'_pow
        have h0 : (p : ℕ) • Multiplicative.toAdd g'.1 = 0 := by
          simpa using congrArg Multiplicative.toAdd hx'_pow
        rw [nsmul_eq_mul] at h0
        have hval : ((p : ℕ) : ZMod (p ^ c)) * Multiplicative.toAdd g'.1 =
            ((p * v : ℕ) : ZMod (p ^ c)) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        rw [hval, ZMod.natCast_eq_zero_iff] at h0
        have hmul : p * p ^ (c - 1) = p ^ c := by rw [← pow_succ', Nat.sub_add_cancel hc]
        rw [← hmul] at h0
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp h0
      let a := (Multiplicative.toAdd g'.1).val / p ^ (c - 1)
      have ha_mul : a * p ^ (c - 1) = (Multiplicative.toAdd g'.1).val := Nat.div_mul_cancel hx'_dvd
      have ha_lt : a < p := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos (c - 1))]
        have hmul : p * p ^ (c - 1) = p ^ c := by rw [← pow_succ', Nat.sub_add_cancel hc]
        rw [hmul]; exact (Multiplicative.toAdd g'.1).val_lt
      have heq : (u ^ (p ^ (c - 1))) ^ a * z ^ (Multiplicative.toAdd g'.2).val = 1 := by
        have hux : u ^ (Multiplicative.toAdd g'.1).val = (u ^ (p ^ (c - 1))) ^ a := by
          rw [← ha_mul, mul_comm, pow_mul]
        simpa [f, hux] using hfg'
      rcases Nat.eq_zero_or_pos a with ha0 | hapos
      · rw [ha0, pow_zero, one_mul] at heq
        have hy1 : g'.2 = 1 :=
          Multiplicative.toAdd.injective (zmod_eq_zero_of_pow_eq_one hz_ord heq)
        have hx1 : g'.1 = 1 :=
          Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp (by rw [← ha_mul, ha0, zero_mul]))
        exact hg'_ne (Prod.ext hx1 hy1)
      · exfalso
        apply hdisj
        have hw_pow : (u ^ (p ^ (c - 1))) ^ p = 1 := by
          rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hc, hu_pow]
        have hwa : (u ^ (p ^ (c - 1))) ^ a = z ^ (-((Multiplicative.toAdd g'.2).val : ℤ)) := by
          rw [zpow_neg, zpow_natCast]
          exact eq_inv_of_mul_eq_one_left heq
        have ha_ne : (a : ZMod p) ≠ 0 := by
          intro h0
          have := (ZMod.natCast_eq_zero_iff a p).mp h0
          have := Nat.le_of_dvd hapos this
          omega
        let t := ((a : ZMod p)⁻¹).val
        have hta : (t * a) % p = 1 := by
          have h1 : (a : ZMod p)⁻¹ * (a : ZMod p) = 1 := inv_mul_cancel₀ ha_ne
          have hv := congrArg ZMod.val h1
          rw [ZMod.val_mul, ZMod.val_natCast_of_lt ha_lt, ZMod.val_one] at hv
          exact hv
        have hw_eq : u ^ (p ^ (c - 1)) = ((u ^ (p ^ (c - 1))) ^ a) ^ t := by
          rw [← pow_mul, mul_comm, ← pow_mod_of_pow_eq_one hw_pow (t * a), hta, pow_one]
        refine ⟨-((Multiplicative.toAdd g'.2).val : ℤ) * (t : ℤ), ?_⟩
        change z ^ (-((Multiplicative.toAdd g'.2).val : ℤ) * (t : ℤ)) = u ^ (p ^ (c - 1))
        rw [zpow_mul, zpow_natCast, ← hwa, ← hw_eq]
    · intro h; rw [h, map_one]
  exact ⟨f, hfinj⟩

private theorem mkZModPowMulZModHom_apply_left {p c : ℕ} (hp : p.Prime) (hc : 1 ≤ c)
    {G : Type*} [Group G] (u z : G) (hu_ord : orderOf u = p ^ c) (hz_ord : orderOf z = p)
    (hcomm : u * z = z * u) (hdisj : u ^ (p ^ (c - 1)) ∉ Subgroup.zpowers z) :
    (mkZModPowMulZModHom hp hc u z hu_ord hz_ord hcomm hdisj).1
      (Multiplicative.ofAdd 1, 1) = u := by
  have : Fact (1 < p ^ c) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
  change u ^ (1 : ZMod (p ^ c)).val * z ^ (0 : ZMod p).val = u
  rw [ZMod.val_one, ZMod.val_zero, pow_one, pow_zero, mul_one]

private theorem mkZModPowMulZModHom_apply_right {p c : ℕ} (hp : p.Prime) (hc : 1 ≤ c)
    {G : Type*} [Group G] (u z : G) (hu_ord : orderOf u = p ^ c) (hz_ord : orderOf z = p)
    (hcomm : u * z = z * u) (hdisj : u ^ (p ^ (c - 1)) ∉ Subgroup.zpowers z) :
    (mkZModPowMulZModHom hp hc u z hu_ord hz_ord hcomm hdisj).1
      (1, Multiplicative.ofAdd 1) = z := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  change u ^ (0 : ZMod (p ^ c)).val * z ^ (1 : ZMod p).val = z
  rw [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul]

/-- Construct an injective homomorphism `ModularPGroup p (c + 1) →* G` sending `⟨1, 0⟩ ↦ u` and
`⟨0, 1⟩ ↦ e`, given `orderOf u = p^c` (`c ≥ 2`), `e^p = 1`, and `e * u * e⁻¹ = u * u^(p^(c-1))`. -/
private def mkModularPGroupHom {p c : ℕ} (hp : p.Prime) (hc : 2 ≤ c) {G : Type*} [Group G]
    (u e : G) (hu_ord : orderOf u = p ^ c) (hep : e ^ p = 1)
    (hconj : e * u * e⁻¹ = u * u ^ (p ^ (c - 1))) :
    {f : ModularPGroup p (c + 1) →* G // Function.Injective f} := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hc_eq : c + 1 - 1 = c := Nat.add_sub_cancel c 1
  have : NeZero (p ^ (c + 1 - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hu_ord' : orderOf u = p ^ (c + 1 - 1) := by rw [hc_eq, hu_ord]
  have hu_pow : u ^ (p ^ (c + 1 - 1)) = 1 := by have h := pow_orderOf_eq_one u; rwa [hu_ord'] at h
  have hu_pow_c : u ^ (p ^ c) = 1 := by rwa [hc_eq] at hu_pow
  have heu : e * u = u ^ (1 + p ^ (c - 1)) * e := by
    rw [pow_add, pow_one]
    calc e * u = (e * u * e⁻¹) * e := by group
      _ = u * u ^ (p ^ (c - 1)) * e := by rw [hconj]
  have he_uk : ∀ k : ℕ, e * u ^ k = u ^ (k * (1 + p ^ (c - 1))) * e := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc e * u ^ (k + 1) = (e * u ^ k) * u := by rw [pow_succ, mul_assoc]
        _ = u ^ (k * (1 + p ^ (c - 1))) * (e * u) := by rw [ih, mul_assoc]
        _ = u ^ (k * (1 + p ^ (c - 1))) * (u ^ (1 + p ^ (c - 1)) * e) := by rw [heu]
        _ = u ^ ((k + 1) * (1 + p ^ (c - 1))) * e := by
          rw [← mul_assoc, ← pow_add, add_mul, one_mul]
  have hem_uk : ∀ m k : ℕ, e ^ m * u ^ k = u ^ (k * (1 + m * p ^ (c - 1))) * e ^ m := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      calc e ^ (m + 1) * u ^ k = e ^ m * (e * u ^ k) := by rw [pow_succ, mul_assoc]
        _ = (e ^ m * u ^ (k * (1 + p ^ (c - 1)))) * e := by rw [he_uk, mul_assoc]
        _ = u ^ (k * (1 + p ^ (c - 1)) * (1 + m * p ^ (c - 1))) * e ^ (m + 1) := by
          rw [ih, mul_assoc, ← pow_succ]
        _ = u ^ (k * (1 + (m + 1) * p ^ (c - 1))) * e ^ (m + 1) := by
          congr 1
          have hdiff : k * (1 + p ^ (c - 1)) * (1 + m * p ^ (c - 1)) =
              k * (1 + (m + 1) * p ^ (c - 1)) + k * m * (p ^ (c - 1) * p ^ (c - 1)) := by ring
          rw [hdiff, pow_add]
          have h0 : u ^ (k * m * (p ^ (c - 1) * p ^ (c - 1))) = 1 := by
            rw [← pow_add]
            obtain ⟨q, hq⟩ := Nat.pow_dvd_pow p (show c ≤ (c - 1) + (c - 1) by omega)
            rw [hq, show k * m * (p ^ c * q) = p ^ c * (k * m * q) by ring, pow_mul, hu_pow_c,
              one_pow]
          rw [h0, mul_one]
  let f : ModularPGroup p (c + 1) →* G :=
    { toFun := fun g => u ^ g.fst.val * e ^ g.snd.val
      map_one' := by
        change u ^ (0 : ZMod (p ^ (c + 1 - 1))).val * e ^ (0 : ZMod p).val = 1
        simp [ZMod.val_zero]
      map_mul' := fun g₁ g₂ => by
        change u ^ (g₁.fst + g₂.fst * modTwist p (c + 1) g₁.snd).val * e ^ (g₁.snd + g₂.snd).val =
          (u ^ g₁.fst.val * e ^ g₁.snd.val) * (u ^ g₂.fst.val * e ^ g₂.snd.val)
        have htw : g₁.fst + g₂.fst * modTwist p (c + 1) g₁.snd =
            (((g₁.fst.val + g₂.fst.val * (1 + g₁.snd.val * p ^ (c - 1)) : ℕ)) :
              ZMod (p ^ (c + 1 - 1))) := by
          simp only [modTwist, show 3 ≤ c + 1 by omega, hp.pos, and_self, ↓reduceIte,
            show c + 1 - 2 = c - 1 by omega]
          push_cast [ZMod.natCast_zmod_val]; ring
        have he_mul : e ^ (g₁.snd + g₂.snd).val = e ^ g₁.snd.val * e ^ g₂.snd.val := by
          rw [ZMod.val_add]; exact pow_add_mod_of_pow_eq_one_aux hep _ _
        rw [htw, ZMod.val_natCast, pow_mod_of_pow_eq_one hu_pow, pow_add, he_mul]
        calc u ^ g₁.fst.val * u ^ (g₂.fst.val * (1 + g₁.snd.val * p ^ (c - 1))) *
              (e ^ g₁.snd.val * e ^ g₂.snd.val)
            = u ^ g₁.fst.val *
              (u ^ (g₂.fst.val * (1 + g₁.snd.val * p ^ (c - 1))) * e ^ g₁.snd.val) *
              e ^ g₂.snd.val := by group
          _ = u ^ g₁.fst.val * (e ^ g₁.snd.val * u ^ g₂.fst.val) * e ^ g₂.snd.val := by
              rw [← hem_uk]
          _ = (u ^ g₁.fst.val * e ^ g₁.snd.val) * (u ^ g₂.fst.val * e ^ g₂.snd.val) := by group }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_one']
    intro g
    constructor
    · intro hfg
      change u ^ g.fst.val * e ^ g.snd.val = 1 at hfg
      have hb0 : g.snd = 0 := by
        by_contra hbne
        have heb : e ^ g.snd.val = (u ^ g.fst.val)⁻¹ := by
          calc e ^ g.snd.val = (u ^ g.fst.val)⁻¹ * (u ^ g.fst.val * e ^ g.snd.val) := by group
            _ = (u ^ g.fst.val)⁻¹ := by rw [hfg, mul_one]
        have hcomm_eb : e ^ g.snd.val * u = u * e ^ g.snd.val := by
          rw [heb]
          calc (u ^ g.fst.val)⁻¹ * u = (u ^ g.fst.val)⁻¹ * (u * u ^ g.fst.val) * (u ^ g.fst.val)⁻¹ := by
                group
            _ = (u ^ g.fst.val)⁻¹ * (u ^ g.fst.val * u) * (u ^ g.fst.val)⁻¹ := by
                rw [← pow_succ', pow_succ]
            _ = u * (u ^ g.fst.val)⁻¹ := by group
        let t := (g.snd⁻¹).val
        have htb : (t * g.snd.val) % p = 1 := by
          have h1 : g.snd⁻¹ * g.snd = 1 := inv_mul_cancel₀ hbne
          have hv := congrArg ZMod.val h1
          rw [ZMod.val_mul, ZMod.val_one] at hv
          exact hv
        have he_eq : e = (e ^ g.snd.val) ^ t := by
          rw [← pow_mul, mul_comm, ← pow_mod_of_pow_eq_one hep (t * g.snd.val), htb, pow_one]
        have hcomm_e : e * u = u * e := by
          rw [he_eq]; exact (Commute.pow_left hcomm_eb t).eq
        have hzu1 : u ^ (p ^ (c - 1)) = 1 := by
          have h1 : u * u ^ (p ^ (c - 1)) = u * 1 := by
            rw [← hconj, hcomm_e, mul_inv_cancel_right, mul_one]
          exact mul_left_cancel h1
        have hord := orderOf_pow_prime_pred_aux hp (by omega) hu_ord
        rw [hzu1, orderOf_one] at hord
        exact hp.ne_one hord.symm
      rw [hb0, ZMod.val_zero, pow_zero, mul_one] at hfg
      exact ModularPGroup.ext (zmod_eq_zero_of_pow_eq_one hu_ord' hfg) hb0
    · intro h; rw [h, map_one]
  exact ⟨f, hfinj⟩

private theorem mkModularPGroupHom_apply_fst {p c : ℕ} (hp : p.Prime) (hc : 2 ≤ c)
    {G : Type*} [Group G] (u e : G) (hu_ord : orderOf u = p ^ c) (hep : e ^ p = 1)
    (hconj : e * u * e⁻¹ = u * u ^ (p ^ (c - 1))) :
    (mkModularPGroupHom hp hc u e hu_ord hep hconj).1 ⟨1, 0⟩ = u := by
  have : Fact (1 < p ^ (c + 1 - 1)) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
  change u ^ (1 : ZMod (p ^ (c + 1 - 1))).val * e ^ (0 : ZMod p).val = u
  rw [ZMod.val_one, ZMod.val_zero, pow_one, pow_zero, mul_one]

private theorem mkModularPGroupHom_apply_snd {p c : ℕ} (hp : p.Prime) (hc : 2 ≤ c)
    {G : Type*} [Group G] (u e : G) (hu_ord : orderOf u = p ^ c) (hep : e ^ p = 1)
    (hconj : e * u * e⁻¹ = u * u ^ (p ^ (c - 1))) :
    (mkModularPGroupHom hp hc u e hu_ord hep hconj).1 ⟨0, 1⟩ = e := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  change u ^ (0 : ZMod (p ^ (c + 1 - 1))).val * e ^ (1 : ZMod p).val = e
  rw [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul]

/-! ### Sharp odd `p`-group lower bound -/

/-- Sharp lower bound for every noncyclic finite odd `p`-group:
`2 * p - 2 + 1 / p^2 ≤ gaussFun P`. -/
theorem odd_pgroup_noncyclic_gaussFun_ge_sharp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P) (hnc : ¬ IsCyclic P) :
    2 * (p : ℚ) - 2 + 1 / (p : ℚ) ^ 2 ≤ gaussFun P := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  -- Every noncyclic odd `p`-group has a normal subgroup `E ≃* Z_p × Z_p`.
  have hexE : ∃ E : Subgroup P, E.Normal ∧
      Nonempty (E ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
    by_contra hno
    exact hp2 (exists_normal_elemAb_two_or_dihedral_quaternion_semidihedral hp hP hnc
      (fun E hEn hne => hno ⟨E, hEn, hne⟩)).1
  obtain ⟨E, hEnorm, ⟨eE⟩⟩ := hexE
  let C : Subgroup P := Subgroup.centralizer (E : Set P)
  have hEcomm : IsMulCommutative E := isMulCommutative_of_mulEquiv eE.symm inferInstance
  have hEC : E ≤ C := fun x hx y hy => congrArg Subtype.val (hEcomm.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩)
  have hEcard : Nat.card E = p ^ 2 := by
    rw [Nat.card_congr eE.toEquiv, Nat.card_eq_fintype_card]; simp [ZMod.card, sq]
  -- `[P : C] ∈ {1, p}` since `|GL_2(F_p)| = (p^2 - 1)(p^2 - p)` has `p`-part `p`.
  have hidx_cases : C.index = 1 ∨ C.index = p := by
    have hdvd_aut : C.index ∣ Nat.card (MulAut E) := index_centralizer_dvd_card_mulAut E
    let eFin2 : (Fin 2 → Multiplicative (ZMod p)) ≃*
        Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
      { toFun := fun f => (f 0, f 1)
        invFun := fun q i => if i = 0 then q.1 else q.2
        left_inv := fun f => funext fun i => by fin_cases i <;> rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    have haut : Nat.card (MulAut E) = (p ^ 2 - 1) * (p ^ 2 - p) := by
      rw [card_mulAut_congr (eE.trans eFin2.symm), card_mulAut_fin_zmod (r := 2) hp]
      rw [Finset.prod_range_succ, Finset.prod_range_one]
      simp
    rw [haut] at hdvd_aut
    obtain ⟨k, hk⟩ := hP.index C
    have hk_le1 : k ≤ 1 := by
      by_contra hge2
      have hk2 : 2 ≤ k := by omega
      have hp2_dvd : p ^ 2 ∣ (p ^ 2 - 1) * (p ^ 2 - p) :=
        (Nat.pow_dvd_pow p hk2).trans (hk ▸ hdvd_aut)
      have hfac : p ^ 2 - p = p * (p - 1) := by
        have := hp.one_le; zify [this, show p ≤ p ^ 2 by nlinarith]; ring
      have hp2_dvd' : p * p ∣ p * ((p ^ 2 - 1) * (p - 1)) := by
        rw [← sq]
        calc p ^ 2 ∣ (p ^ 2 - 1) * (p ^ 2 - p) := hp2_dvd
          _ = p * ((p ^ 2 - 1) * (p - 1)) := by rw [hfac]; ring
      have hp_dvd : p ∣ (p ^ 2 - 1) * (p - 1) := (Nat.mul_dvd_mul_iff_left hp.pos).mp hp2_dvd'
      rcases hp.dvd_mul.mp hp_dvd with h1 | h2
      · have h1' : p ∣ 1 := by
          have hsub := Nat.dvd_sub (dvd_pow_self p (by decide : 2 ≠ 0)) h1
          have hge1 : 1 ≤ p ^ 2 := by nlinarith [hp.two_le]
          have : p ^ 2 - (p ^ 2 - 1) = 1 := by omega
          rwa [this] at hsub
        exact hp.not_dvd_one h1'
      · have h1' : p ∣ 1 := by
          have hsub := Nat.dvd_sub (dvd_refl p) h2
          have : p - (p - 1) = 1 := by have := hp.one_le; omega
          rwa [this] at hsub
        exact hp.not_dvd_one h1'
    interval_cases k
    · left; simpa using hk
    · right; simpa using hk
  rcases hidx_cases with hidx1 | hidxp
  · -- Case `C = ⊤`: `E ≤ Z(P)`.
    have hEZ : E ≤ Subgroup.center P := by
      have hCtop : C = ⊤ := Subgroup.index_eq_one.mp hidx1
      intro x hx
      rw [Subgroup.mem_center_iff]
      intro g
      have hgC : g ∈ C := hCtop ▸ trivial
      exact (hgC x hx).symm
    have hnc_ge := noncyclicGaussSum_ge_of_central_rank_two hp hP E hEZ ⟨eE.symm⟩
    have hP_ge : p ^ 2 ≤ Fintype.card P := by
      rw [← Nat.card_eq_fintype_card, ← hEcard]
      exact (Subgroup.card_le_of_le (le_top : E ≤ ⊤)).trans_eq Subgroup.card_top
    rw [gaussFun_eq_one_add]
    have hP_pos : (0 : ℚ) < (Fintype.card P : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
    have hP_ge_q : (p : ℚ) ^ 2 ≤ (Fintype.card P : ℚ) := by exact_mod_cast hP_ge
    have hp3_q : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
    have hnc_q : ((p : ℚ) ^ 2 - (p : ℚ)) * ((Fintype.card P : ℚ) - 1) ≤ (noncyclicGaussSum P : ℚ) := by
      have h1 : 1 ≤ Fintype.card P := Fintype.card_pos
      have h2 : p ≤ p ^ 2 := by nlinarith
      have hcast := Nat.cast_le (α := ℚ).mpr hnc_ge
      rw [Nat.cast_mul, Nat.cast_sub h2, Nat.cast_sub h1] at hcast
      simpa using hcast
    have hdiv : (2 * (p : ℚ) - 3 + 1 / (p : ℚ) ^ 2) * (Fintype.card P : ℚ) ≤
        (noncyclicGaussSum P : ℚ) := by
      have hmul : (2 * (p : ℚ) - 3 + 1 / (p : ℚ) ^ 2) * (Fintype.card P : ℚ) ≤
          ((p : ℚ) ^ 2 - (p : ℚ)) * ((Fintype.card P : ℚ) - 1) := by
        have hquad : (3 : ℚ) ≤ (p : ℚ) ^ 2 - 3 * (p : ℚ) + 3 := by nlinarith
        have hc_ge : (p : ℚ) ^ 2 - (p : ℚ) ≤
            ((p : ℚ) ^ 2 - 3 * (p : ℚ) + 3) * (p : ℚ) ^ 2 - 1 := by
          have hp2_ge : (9 : ℚ) ≤ (p : ℚ) ^ 2 := by nlinarith
          nlinarith
        have hc_nn : (0 : ℚ) ≤ ((p : ℚ) ^ 2 - 3 * (p : ℚ) + 3) * (p : ℚ) ^ 2 - 1 := by nlinarith
        have hstep1 : (((p : ℚ) ^ 2 - 3 * (p : ℚ) + 3) * (p : ℚ) ^ 2 - 1) * (p : ℚ) ^ 2 ≤
            (((p : ℚ) ^ 2 - 3 * (p : ℚ) + 3) * (p : ℚ) ^ 2 - 1) * (Fintype.card P : ℚ) :=
          mul_le_mul_of_nonneg_left hP_ge_q hc_nn
        have hstep2 : ((p : ℚ) ^ 2 - (p : ℚ)) * (p : ℚ) ^ 2 ≤
            (((p : ℚ) ^ 2 - 3 * (p : ℚ) + 3) * (p : ℚ) ^ 2 - 1) * (p : ℚ) ^ 2 :=
          mul_le_mul_of_nonneg_right hc_ge (by positivity)
        have hstep : 0 ≤ (((p : ℚ) ^ 2 - 3 * (p : ℚ) + 3) * (p : ℚ) ^ 2 - 1) * (Fintype.card P : ℚ) -
            ((p : ℚ) ^ 2 - (p : ℚ)) * (p : ℚ) ^ 2 := by linarith
        have hdivp2 : 0 ≤ (((p : ℚ) ^ 2 - 3 * (p : ℚ) + 3) * (p : ℚ) ^ 2 - 1) * (Fintype.card P : ℚ) /
            (p : ℚ) ^ 2 - ((p : ℚ) ^ 2 - (p : ℚ)) := by
          rw [sub_nonneg, le_div_iff₀ (by positivity)]
          linarith
        have hid : (((p : ℚ) ^ 2 - 3 * (p : ℚ) + 3) * (p : ℚ) ^ 2 - 1) * (Fintype.card P : ℚ) /
            (p : ℚ) ^ 2 - ((p : ℚ) ^ 2 - (p : ℚ)) =
            ((p : ℚ) ^ 2 - (p : ℚ)) * ((Fintype.card P : ℚ) - 1) -
            (2 * (p : ℚ) - 3 + 1 / (p : ℚ) ^ 2) * (Fintype.card P : ℚ) := by
          field_simp [hp_pos.ne']
          ring
        linarith
      linarith
    have hdiv' : 2 * (p : ℚ) - 3 + 1 / (p : ℚ) ^ 2 ≤ (noncyclicGaussSum P : ℚ) / (Fintype.card P : ℚ) :=
      (le_div_iff₀ hP_pos).mpr hdiv
    linarith
  · -- Case `[P : C] = p`: split `noncyclicGaussSum P` into inside `C` and outside `C`.
    have hP_eq : Fintype.card P = Fintype.card C * p := by
      rw [← Nat.card_eq_fintype_card (α := P), ← Nat.card_eq_fintype_card (α := C),
        ← hidxp, Subgroup.card_mul_index C]
    have hC_ge : p ^ 2 ≤ Fintype.card C := by
      rw [← Nat.card_eq_fintype_card, ← hEcard]
      exact Subgroup.card_le_of_le hEC
    -- Inside `C`: `E ≤ Z(C)` gives `(p^2 - p) * (|C| - 1) ≤ noncyclicGaussSum C`.
    let EC : Subgroup C := E.subgroupOf C
    have hEC_cent : EC ≤ Subgroup.center C := by
      rintro ⟨x, hxC⟩ hxEC
      rw [Subgroup.mem_center_iff]
      rintro ⟨c, hcC⟩
      exact Subtype.ext (hcC x hxEC).symm
    have hC_nc : (p ^ 2 - p) * (Fintype.card C - 1) ≤ noncyclicGaussSum C :=
      noncyclicGaussSum_ge_of_central_rank_two hp (hP.to_subgroup C) EC hEC_cent
        ⟨eE.symm.trans (Subgroup.subgroupOfEquivOfLe hEC).symm⟩
    -- Pick `z ∈ E ∩ Z(P)` of order `p` and `e ∈ E \ ⟨z⟩`.
    have hEne : E ≠ ⊥ := by
      intro hbot; rw [hbot, Subgroup.card_bot] at hEcard
      have : 9 ≤ p ^ 2 := by nlinarith
      omega
    obtain ⟨z, hzE, hzZ, hz_ord⟩ := exists_central_orderOf_prime_of_normal hp hP E hEne
    have hz_pow : z ^ p = 1 := by have h := pow_orderOf_eq_one z; rwa [hz_ord] at h
    have hex_e : ∃ e ∈ E, e ∉ Subgroup.zpowers z := by
      by_contra hall
      push Not at hall
      have hle : E ≤ Subgroup.zpowers z := hall
      have hcard := Subgroup.card_le_of_le hle
      rw [hEcard, Nat.card_zpowers, hz_ord] at hcard
      have : p < p ^ 2 := by nlinarith
      omega
    obtain ⟨e, heE, he_not_z⟩ := hex_e
    have hE_powp : ∀ x ∈ E, x ^ p = 1 := by
      intro x hx
      have h1 : (eE ⟨x, hx⟩) ^ p = 1 := by
        apply Prod.ext <;>
        · apply Multiplicative.toAdd.injective
          simp [nsmul_eq_mul]
      have h2 : (⟨x, hx⟩ : E) ^ p = 1 := eE.injective (by rw [map_pow, h1, map_one])
      exact congrArg Subtype.val h2
    have he_pow : e ^ p = 1 := hE_powp e heE
    have hez : e * z = z * e := Subgroup.mem_center_iff.mp hzZ e
    -- Every `x ∈ E` is uniquely `e^i.val * z^j.val`.
    have hE_repr : ∀ x ∈ E, ∃ i j : ZMod p, x = e ^ i.val * z ^ j.val := by
      let φ : ZMod p × ZMod p → E := fun q =>
        ⟨e ^ q.1.val * z ^ q.2.val, E.mul_mem (E.pow_mem heE _) (E.pow_mem hzE _)⟩
      have hinj : Function.Injective φ := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
        have h1 : e ^ i₁.val * z ^ j₁.val = e ^ i₂.val * z ^ j₂.val := congrArg Subtype.val h
        have hdiff : e ^ (i₁ - i₂).val * z ^ (j₁ - j₂).val = 1 := by
          have hea : e ^ (i₁ - i₂).val = e ^ i₁.val * (e ^ i₂.val)⁻¹ := by
            rw [sub_eq_add_neg, ZMod.val_add, pow_add_mod_of_pow_eq_one_aux he_pow]
            congr 1; apply eq_inv_of_mul_eq_one_left
            rw [← pow_add, ← pow_mod_of_pow_eq_one he_pow, ← ZMod.val_add, neg_add_cancel,
              ZMod.val_zero, pow_zero]
          have hzb : z ^ (j₁ - j₂).val = z ^ j₁.val * (z ^ j₂.val)⁻¹ := by
            rw [sub_eq_add_neg, ZMod.val_add, pow_add_mod_of_pow_eq_one_aux hz_pow]
            congr 1; apply eq_inv_of_mul_eq_one_left
            rw [← pow_add, ← pow_mod_of_pow_eq_one hz_pow, ← ZMod.val_add, neg_add_cancel,
              ZMod.val_zero, pow_zero]
          rw [hea, hzb]
          have hc := (Commute.pow_pow hez i₂.val j₁.val).inv_left.eq
          calc e ^ i₁.val * (e ^ i₂.val)⁻¹ * (z ^ j₁.val * (z ^ j₂.val)⁻¹)
              = e ^ i₁.val * ((e ^ i₂.val)⁻¹ * z ^ j₁.val) * (z ^ j₂.val)⁻¹ := by group
            _ = (e ^ i₁.val * z ^ j₁.val) * (e ^ i₂.val)⁻¹ * (z ^ j₂.val)⁻¹ := by rw [hc]; group
            _ = (e ^ i₂.val * z ^ j₂.val) * (e ^ i₂.val)⁻¹ * (z ^ j₂.val)⁻¹ := by rw [h1]
            _ = e ^ i₂.val * (z ^ j₂.val * (e ^ i₂.val)⁻¹) * (z ^ j₂.val)⁻¹ := by group
            _ = e ^ i₂.val * ((e ^ i₂.val)⁻¹ * z ^ j₂.val) * (z ^ j₂.val)⁻¹ := by
                rw [(Commute.pow_pow hez i₂.val j₂.val).inv_left.eq]
            _ = 1 := by group
        have hi : i₁ = i₂ := by
          by_contra hne
          have hsub : i₁ - i₂ ≠ 0 := sub_ne_zero.mpr hne
          have heb : e ^ (i₁ - i₂).val = z ^ (-((j₁ - j₂).val : ℤ)) := by
            rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left hdiff
          let t := ((i₁ - i₂)⁻¹).val
          have hti : (t * (i₁ - i₂).val) % p = 1 := by
            have hinv : (i₁ - i₂)⁻¹ * (i₁ - i₂) = 1 := inv_mul_cancel₀ hsub
            have hv := congrArg ZMod.val hinv
            rw [ZMod.val_mul, ZMod.val_one] at hv; exact hv
          have he_eq : e = (e ^ (i₁ - i₂).val) ^ t := by
            rw [← pow_mul, mul_comm, ← pow_mod_of_pow_eq_one he_pow (t * (i₁ - i₂).val), hti, pow_one]
          apply he_not_z
          refine ⟨-((j₁ - j₂).val : ℤ) * (t : ℤ), ?_⟩
          change z ^ (-((j₁ - j₂).val : ℤ) * (t : ℤ)) = e
          rw [zpow_mul, zpow_natCast, ← heb, ← he_eq]
        rw [hi, sub_self, ZMod.val_zero, pow_zero, one_mul] at hdiff
        exact Prod.ext hi (sub_eq_zero.mp (zmod_eq_zero_of_pow_eq_one hz_ord hdiff))
      have hcard_eq : Fintype.card (ZMod p × ZMod p) = Fintype.card E := by
        rw [← Nat.card_eq_fintype_card (α := E), hEcard, Fintype.card_prod, ZMod.card, sq]
      have hsurj := ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_eq⟩).2
      intro x hx
      obtain ⟨⟨i, j⟩, hij⟩ := hsurj ⟨x, hx⟩
      exact ⟨i, j, (congrArg Subtype.val hij).symm⟩
    have hE_unique : ∀ i₁ j₁ i₂ j₂ : ZMod p,
        e ^ i₁.val * z ^ j₁.val = e ^ i₂.val * z ^ j₂.val → i₁ = i₂ ∧ j₁ = j₂ := by
      intro i₁ j₁ i₂ j₂ h
      have hdiff : e ^ (i₁ - i₂).val * z ^ (j₁ - j₂).val = 1 := by
        have hea : e ^ (i₁ - i₂).val = e ^ i₁.val * (e ^ i₂.val)⁻¹ := by
          rw [sub_eq_add_neg, ZMod.val_add, pow_add_mod_of_pow_eq_one_aux he_pow]
          congr 1; apply eq_inv_of_mul_eq_one_left
          rw [← pow_add, ← pow_mod_of_pow_eq_one he_pow, ← ZMod.val_add, neg_add_cancel,
            ZMod.val_zero, pow_zero]
        have hzb : z ^ (j₁ - j₂).val = z ^ j₁.val * (z ^ j₂.val)⁻¹ := by
          rw [sub_eq_add_neg, ZMod.val_add, pow_add_mod_of_pow_eq_one_aux hz_pow]
          congr 1; apply eq_inv_of_mul_eq_one_left
          rw [← pow_add, ← pow_mod_of_pow_eq_one hz_pow, ← ZMod.val_add, neg_add_cancel,
            ZMod.val_zero, pow_zero]
        rw [hea, hzb]
        have hc := (Commute.pow_pow hez i₂.val j₁.val).inv_left.eq
        calc e ^ i₁.val * (e ^ i₂.val)⁻¹ * (z ^ j₁.val * (z ^ j₂.val)⁻¹)
            = e ^ i₁.val * ((e ^ i₂.val)⁻¹ * z ^ j₁.val) * (z ^ j₂.val)⁻¹ := by group
          _ = (e ^ i₁.val * z ^ j₁.val) * (e ^ i₂.val)⁻¹ * (z ^ j₂.val)⁻¹ := by rw [hc]; group
          _ = (e ^ i₂.val * z ^ j₂.val) * (e ^ i₂.val)⁻¹ * (z ^ j₂.val)⁻¹ := by rw [h]
          _ = e ^ i₂.val * (z ^ j₂.val * (e ^ i₂.val)⁻¹) * (z ^ j₂.val)⁻¹ := by group
          _ = e ^ i₂.val * ((e ^ i₂.val)⁻¹ * z ^ j₂.val) * (z ^ j₂.val)⁻¹ := by
              rw [(Commute.pow_pow hez i₂.val j₂.val).inv_left.eq]
          _ = 1 := by group
      have hi : i₁ = i₂ := by
        by_contra hne
        have hsub : i₁ - i₂ ≠ 0 := sub_ne_zero.mpr hne
        have heb : e ^ (i₁ - i₂).val = z ^ (-((j₁ - j₂).val : ℤ)) := by
          rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left hdiff
        let t := ((i₁ - i₂)⁻¹).val
        have hti : (t * (i₁ - i₂).val) % p = 1 := by
          have hinv : (i₁ - i₂)⁻¹ * (i₁ - i₂) = 1 := inv_mul_cancel₀ hsub
          have hv := congrArg ZMod.val hinv
          rw [ZMod.val_mul, ZMod.val_one] at hv; exact hv
        have he_eq : e = (e ^ (i₁ - i₂).val) ^ t := by
          rw [← pow_mul, mul_comm, ← pow_mod_of_pow_eq_one he_pow (t * (i₁ - i₂).val), hti, pow_one]
        apply he_not_z
        refine ⟨-((j₁ - j₂).val : ℤ) * (t : ℤ), ?_⟩
        change z ^ (-((j₁ - j₂).val : ℤ) * (t : ℤ)) = e
        rw [zpow_mul, zpow_natCast, ← heb, ← he_eq]
      rw [hi, sub_self, ZMod.val_zero, pow_zero, one_mul] at hdiff
      exact ⟨hi, sub_eq_zero.mp (zmod_eq_zero_of_pow_eq_one hz_ord hdiff)⟩
    -- Every `u ∈ P \ C` satisfies `u * e * u⁻¹ = e * z ^ r.val` for some `r ≠ 0`.
    have hconj_out : ∀ u : P, u ∉ C → ∃ r : ZMod p, r ≠ 0 ∧ u * e * u⁻¹ = e * z ^ r.val := by
      intro u huC
      obtain ⟨a, r, har⟩ := hE_repr (u * e * u⁻¹) (hEnorm.conj_mem e heE u)
      have hpow_conj : ∀ m : ℕ, ∃ s : ZMod p, u ^ m * e * (u ^ m)⁻¹ = e ^ (a ^ m).val * z ^ s.val := by
        intro m
        induction m with
        | zero => exact ⟨0, by simp [ZMod.val_one, ZMod.val_zero]⟩
        | succ m ih =>
          obtain ⟨s, hs⟩ := ih
          refine ⟨a ^ m * r + s, ?_⟩
          have hzu : u * z ^ s.val * u⁻¹ = z ^ s.val := by
            have h1 : u * z = z * u := Subgroup.mem_center_iff.mp hzZ u
            calc u * z ^ s.val * u⁻¹ = (z ^ s.val * u) * u⁻¹ := by rw [(Commute.pow_right h1 s.val).eq]
              _ = z ^ s.val := by group
          have h1 : u ^ (m + 1) * e * (u ^ (m + 1))⁻¹ =
              (u * e * u⁻¹) ^ (a ^ m).val * z ^ s.val := by
            calc u ^ (m + 1) * e * (u ^ (m + 1))⁻¹ = u * (u ^ m * e * (u ^ m)⁻¹) * u⁻¹ := by
                  rw [pow_succ']; group
              _ = u * (e ^ (a ^ m).val * z ^ s.val) * u⁻¹ := by rw [hs]
              _ = (u * e ^ (a ^ m).val * u⁻¹) * (u * z ^ s.val * u⁻¹) := by group
              _ = (u * e * u⁻¹) ^ (a ^ m).val * z ^ s.val := by rw [conj_pow, hzu]
          rw [h1, har, Commute.mul_pow (Commute.pow_pow hez a.val r.val) (a ^ m).val,
            ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
          congr 1
          · rw [← pow_mod_of_pow_eq_one he_pow, mul_comm, ← ZMod.val_mul, ← pow_succ]
          · have hcast : (((a ^ m).val * r.val + s.val : ℕ) : ZMod p) = a ^ m * r + s := by
              push_cast [ZMod.natCast_zmod_val]; rfl
            rw [mul_comm r.val, ← pow_mod_of_pow_eq_one hz_pow, ← ZMod.val_natCast, hcast]
      obtain ⟨s, hs⟩ := hpow_conj p
      have hupC : u ^ p ∈ C := by
        have hq : (QuotientGroup.mk' C u) ^ p = 1 := by
          have h := pow_card_eq_one (x := QuotientGroup.mk' C u)
          have hcard : Fintype.card (P ⧸ C) = p := by
            rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]; exact hidxp
          rwa [hcard] at h
        rw [← map_pow] at hq
        exact (QuotientGroup.eq_one_iff (u ^ p)).mp hq
      have hup_e : u ^ p * e * (u ^ p)⁻¹ = e := by
        have hc : e * u ^ p = u ^ p * e := hupC e heE
        calc u ^ p * e * (u ^ p)⁻¹ = (e * u ^ p) * (u ^ p)⁻¹ := by rw [hc]
          _ = e := by group
      rw [hup_e] at hs
      have h10 : e ^ (1 : ZMod p).val * z ^ (0 : ZMod p).val = e ^ (a ^ p).val * z ^ s.val := by
        simpa [ZMod.val_one, ZMod.val_zero] using hs
      have hap : a ^ p = 1 := (hE_unique 1 0 (a ^ p) s h10).1.symm
      have ha_ne0 : a ≠ 0 := fun h0 => by rw [h0, zero_pow hp.ne_zero] at hap; exact zero_ne_one hap
      let ua : (ZMod p)ˣ := Units.mk0 a ha_ne0
      have hua_p : ua ^ p = 1 := Units.ext (by simpa [ua] using hap)
      have hua_pm1 : ua ^ (p - 1) = 1 := by
        have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
          rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
        simpa [hcard] using pow_card_eq_one (x := ua)
      have hua_one : ua = 1 := by
        have hd1 : orderOf ua ∣ p := orderOf_dvd_of_pow_eq_one hua_p
        have hd2 : orderOf ua ∣ p - 1 := orderOf_dvd_of_pow_eq_one hua_pm1
        have hcop : Nat.Coprime p (p - 1) := by
          have : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
          rw [← this, Nat.coprime_comm]
          exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
        exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
      have ha1 : a = 1 := congrArg Units.val hua_one
      rw [ha1, ZMod.val_one, pow_one] at har
      refine ⟨r, ?_, har⟩
      intro hr0
      rw [hr0, ZMod.val_zero, pow_zero, mul_one] at har
      apply huC
      intro x hxE
      obtain ⟨i, j, rfl⟩ := hE_repr x hxE
      have hue : u * e = e * u := by
        calc u * e = (u * e * u⁻¹) * u := by group
          _ = e * u := by rw [har]
      have huz : u * z = z * u := Subgroup.mem_center_iff.mp hzZ u
      have hce := (Commute.pow_left hue.symm i.val).eq
      have hcz := (Commute.pow_left huz.symm j.val).eq
      calc e ^ i.val * z ^ j.val * u = e ^ i.val * (z ^ j.val * u) := by group
        _ = e ^ i.val * (u * z ^ j.val) := by rw [hcz]
        _ = (e ^ i.val * u) * z ^ j.val := by group
        _ = u * (e ^ i.val * z ^ j.val) := by rw [hce]; group
    -- Count outside-`C` embeddings across `Z_{p^c} × Z_p` (`1 ≤ c ≤ n`) and `M_{p^(c+1)}` (`2 ≤ c ≤ n`).
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
    rw [Nat.card_eq_fintype_card] at hn
    let Fam : Bool × ℕ → Type := fun
      | (false, c) => Multiplicative (ZMod (p ^ c)) × Multiplicative (ZMod p)
      | (true, c) => ModularPGroup p (c + 1)
    let : ∀ q : Bool × ℕ, Group (Fam q) := fun
      | (false, _) => inferInstance
      | (true, _) => inferInstance
    let : ∀ q : Bool × ℕ, Fintype (Fam q) := fun
      | (false, c) =>
        have : NeZero (p ^ c) := ⟨pow_ne_zero c hp.ne_zero⟩
        inferInstance
      | (true, _) => inferInstance
    let s1 : Finset (Bool × ℕ) := (Finset.Icc 1 n).image (fun c => (false, c))
    let s2 : Finset (Bool × ℕ) := (Finset.Icc 2 n).image (fun c => (true, c))
    have hdisj_s : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx1 hx2
      obtain ⟨_, _, rfl⟩ := hx1
      obtain ⟨_, _, h⟩ := hx2
      cases h
    have hout_ge : ∑ q ∈ s1 ∪ s2,
        Nat.card {f : Fam q →* P // Function.Injective f ∧ ¬ f.range ≤ C} ≤
        ∑ K ∈ Finset.univ.filter (fun K : Subgroup P => ¬ IsCyclic K ∧ ¬ K ≤ C),
          Nat.card (MulAut K) := by
      refine sum_subgroup_ge_sum_inj_and (s1 ∪ s2) Fam
        (fun K : Subgroup P => ¬ IsCyclic K ∧ ¬ K ≤ C) (fun K : Subgroup P => ¬ K ≤ C) ?_ ?_
      · intro ⟨tag, c⟩ hmem K ⟨eK⟩ hKnot
        refine ⟨fun hcyc => ?_, hKnot⟩
        rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
        rcases hmem with ⟨c', hc', hEq⟩ | ⟨c', hc', hEq⟩
        · cases hEq; rw [Finset.mem_Icc] at hc'
          exact not_isCyclic_zmod_pow_mul_zmod hp hc'.1 ((isCyclic_iff_of_mulEquiv eK).mpr hcyc)
        · cases hEq; rw [Finset.mem_Icc] at hc'
          have : IsCyclic (ModularPGroup p (c + 1)) := (isCyclic_iff_of_mulEquiv eK).mpr hcyc
          exact not_commutative_modularPGroup hp (by omega : 3 ≤ c + 1) inferInstance
      · intro ⟨t₁, c₁⟩ h₁ ⟨t₂, c₂⟩ h₂ hne ⟨eIso⟩
        have hinfo : ∀ t c, (t, c) ∈ s1 ∪ s2 → (t = false ∧ 1 ≤ c) ∨ (t = true ∧ 2 ≤ c) := by
          intro t c hm
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hm
          rcases hm with ⟨c', hc', hEq⟩ | ⟨c', hc', hEq⟩
          · cases hEq; rw [Finset.mem_Icc] at hc'; exact Or.inl ⟨rfl, hc'.1⟩
          · cases hEq; rw [Finset.mem_Icc] at hc'; exact Or.inr ⟨rfl, hc'.1⟩
        have hcard_eq := Fintype.card_congr eIso.toEquiv
        rcases hinfo t₁ c₁ h₁ with ⟨rfl, hc1⟩ | ⟨rfl, hc1⟩ <;>
        rcases hinfo t₂ c₂ h₂ with ⟨rfl, hc2⟩ | ⟨rfl, hc2⟩
        · have : NeZero (p ^ c₁) := ⟨pow_ne_zero c₁ hp.ne_zero⟩
          have : NeZero (p ^ c₂) := ⟨pow_ne_zero c₂ hp.ne_zero⟩
          simp only [Fam, Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, ← pow_succ] at hcard_eq
          have := Nat.pow_right_injective hp.two_le hcard_eq
          exact hne (by congr 1; omega)
        · exact not_commutative_modularPGroup hp (by omega : 3 ≤ c₂ + 1)
            (isMulCommutative_of_mulEquiv eIso inferInstance)
        · exact not_commutative_modularPGroup hp (by omega : 3 ≤ c₁ + 1)
            (isMulCommutative_of_mulEquiv eIso.symm inferInstance)
        · simp only [Fam, card_modularPGroup (by omega : 1 ≤ c₁ + 1),
            card_modularPGroup (by omega : 1 ≤ c₂ + 1)] at hcard_eq
          have := Nat.pow_right_injective hp.two_le hcard_eq
          exact hne (by congr 1; omega)
    -- Lower bound each `c ∈ Icc 1 n` for `s1` (`U₁`) and `s2` (`U₂`).
    let U₁ : ℕ → Type _ := fun c =>
      {u : P // u ∉ C ∧ orderOf u = p ^ c ∧ u ^ (p ^ (c - 1)) ∉ Subgroup.zpowers z}
    let U₂ : ℕ → Type _ := fun c =>
      {u : P // u ∉ C ∧ orderOf u = p ^ c ∧ u ^ (p ^ (c - 1)) ∈ Subgroup.zpowers z}
    have hU₁_ge : ∀ c ∈ Finset.Icc 1 n,
        Nat.card (U₁ c) * (p - 1) ≤
          Nat.card {f : Fam (false, c) →* P // Function.Injective f ∧ ¬ f.range ≤ C} := by
      intro c hc
      rw [Finset.mem_Icc] at hc
      have : NeZero (p ^ c) := ⟨pow_ne_zero c hp.ne_zero⟩
      let build : U₁ c × (ZMod p)ˣ →
          {f : (Multiplicative (ZMod (p ^ c)) × Multiplicative (ZMod p)) →* P //
            Function.Injective f ∧ ¬ f.range ≤ C} := fun ⟨u, k⟩ =>
        have hk_ord : orderOf (z ^ k.val.val) = p := by
          have hk_ne0 : k.val ≠ 0 := k.ne_zero
          have hk_pos : 0 < k.val.val := Nat.pos_of_ne_zero fun h => hk_ne0 ((ZMod.val_eq_zero _).mp h)
          have hcop : Nat.Coprime p k.val.val :=
            hp.coprime_iff_not_dvd.mpr fun hdvd => by
              have := Nat.le_of_dvd hk_pos hdvd; have := k.val.val_lt; omega
          rw [orderOf_pow' z hk_pos.ne', hz_ord, hcop.gcd_eq_one, Nat.div_one]
        have hdisj_k : u.1 ^ (p ^ (c - 1)) ∉ Subgroup.zpowers (z ^ k.val.val) := fun hm =>
          u.2.2.2 (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers z) k.val.val) hm)
        let fh := mkZModPowMulZModHom hp hc.1 u.1 (z ^ k.val.val) u.2.2.1 hk_ord
          (Commute.pow_right (Subgroup.mem_center_iff.mp hzZ u.1) k.val.val).eq hdisj_k
        ⟨fh.1, fh.2, fun hle => u.2.1 (hle ⟨(Multiplicative.ofAdd 1, 1),
          mkZModPowMulZModHom_apply_left hp hc.1 u.1 (z ^ k.val.val) u.2.2.1 hk_ord _ hdisj_k⟩)⟩
      have hbuild_inj : Function.Injective build := by
        rintro ⟨u₁, k₁⟩ ⟨u₂, k₂⟩ h
        have hfun := congrArg (fun x => x.1) h
        have hu_eq : u₁ = u₂ := by
          apply Subtype.ext
          have h1 := congrArg (fun φ => φ (Multiplicative.ofAdd 1, 1)) hfun
          simpa only [build, mkZModPowMulZModHom_apply_left] using h1
        have hk_eq : k₁ = k₂ := by
          apply Units.ext
          have h2 := congrArg (fun φ => φ (1, Multiplicative.ofAdd 1)) hfun
          simp only [build, mkZModPowMulZModHom_apply_right] at h2
          exact zmod_eq_of_pow_eq hz_ord h2
        exact Prod.ext hu_eq hk_eq
      have : Finite ((Multiplicative (ZMod (p ^ c)) × Multiplicative (ZMod p)) →* P) :=
        Finite.of_injective (fun f => (f : _ → P)) DFunLike.coe_injective
      have hle := Nat.card_le_card_of_injective build hbuild_inj
      have hdom : Nat.card (U₁ c × (ZMod p)ˣ) = Nat.card (U₁ c) * (p - 1) := by
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := (ZMod p)ˣ),
          ZMod.card_units_eq_totient, Nat.totient_prime hp]
      rwa [hdom] at hle
    have hU₂_ge : ∀ c ∈ Finset.Icc 2 n,
        Nat.card (U₂ c) * (p - 1) ≤
          Nat.card {f : Fam (true, c) →* P // Function.Injective f ∧ ¬ f.range ≤ C} := by
      intro c hc
      rw [Finset.mem_Icc] at hc
      have hzu_ex : ∀ u : U₂ c, ∃ s : ZMod p, s ≠ 0 ∧ z ^ s.val = u.1 ^ (p ^ (c - 1)) := by
        intro u
        obtain ⟨m, hm⟩ := u.2.2.2
        change z ^ m = u.1 ^ (p ^ (c - 1)) at hm
        rw [zpow_eq_pow_zmod_val_aux hz_pow m] at hm
        refine ⟨(m : ZMod p), ?_, hm⟩
        intro h0
        rw [h0, ZMod.val_zero, pow_zero] at hm
        have hord := orderOf_pow_prime_pred_aux hp (by omega) u.2.2.1
        rw [← hm, orderOf_one] at hord
        exact hp.ne_one hord.symm
      let build : U₂ c × ZMod p →
          {f : ModularPGroup p (c + 1) →* P // Function.Injective f ∧ ¬ f.range ≤ C} := fun ⟨u, j⟩ =>
        let r := Classical.choose (hconj_out u.1 u.2.1)
        have hr_spec : r ≠ 0 ∧ u.1 * e * u.1⁻¹ = e * z ^ r.val := Classical.choose_spec (hconj_out u.1 u.2.1)
        let s := Classical.choose (hzu_ex u)
        have hs_spec : s ≠ 0 ∧ z ^ s.val = u.1 ^ (p ^ (c - 1)) := Classical.choose_spec (hzu_ex u)
        let k : ZMod p := -(s * r⁻¹)
        let e' : P := e ^ k.val * z ^ j.val
        have he'_pow : e' ^ p = 1 := hE_powp e' (E.mul_mem (E.pow_mem heE _) (E.pow_mem hzE _))
        have he'_conj : e' * u.1 * e'⁻¹ = u.1 * u.1 ^ (p ^ (c - 1)) := by
          have he_u : e * u.1 * e⁻¹ = u.1 * z ^ (-r).val := by
            have h1 : u.1 * e = e * u.1 * z ^ r.val := by
              calc u.1 * e = (u.1 * e * u.1⁻¹) * u.1 := by group
                _ = e * z ^ r.val * u.1 := by rw [hr_spec.2]
                _ = e * u.1 * z ^ r.val := by
                  rw [mul_assoc, (Commute.pow_left (Subgroup.mem_center_iff.mp hzZ u.1).symm r.val).eq,
                    ← mul_assoc]
            have h2 : e * u.1 * e⁻¹ = u.1 * (z ^ r.val)⁻¹ := by
              calc e * u.1 * e⁻¹ = (e * u.1 * z ^ r.val) * (z ^ r.val)⁻¹ * e⁻¹ := by group
                _ = (u.1 * e) * (z ^ r.val)⁻¹ * e⁻¹ := by rw [← h1]
                _ = u.1 * (e * (z ^ r.val)⁻¹) * e⁻¹ := by group
                _ = u.1 * ((z ^ r.val)⁻¹ * e) * e⁻¹ := by
                  rw [(Commute.pow_right hez r.val).inv_right.eq]
                _ = u.1 * (z ^ r.val)⁻¹ := by group
            rw [h2]
            congr 1
            symm
            apply eq_inv_of_mul_eq_one_left
            rw [← pow_add, ← pow_mod_of_pow_eq_one hz_pow, ← ZMod.val_add, neg_add_cancel,
              ZMod.val_zero, pow_zero]
          have hek_u : ∀ m : ℕ, e ^ m * u.1 * (e ^ m)⁻¹ = u.1 * z ^ (m * (-r).val) := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              have hzu := (Commute.pow_right (Subgroup.mem_center_iff.mp hzZ e) (m * (-r).val)).eq
              calc e ^ (m + 1) * u.1 * (e ^ (m + 1))⁻¹
                  = e * (e ^ m * u.1 * (e ^ m)⁻¹) * e⁻¹ := by rw [pow_succ']; group
                _ = e * (u.1 * z ^ (m * (-r).val)) * e⁻¹ := by rw [ih]
                _ = (e * u.1 * e⁻¹) * (e * z ^ (m * (-r).val) * e⁻¹) := by group
                _ = (u.1 * z ^ (-r).val) * z ^ (m * (-r).val) := by
                    rw [he_u, hzu, mul_inv_cancel_right]
                _ = u.1 * z ^ ((m + 1) * (-r).val) := by
                    rw [mul_assoc, ← pow_add]; congr 2; ring
          have hzu_j : z ^ j.val * u.1 * (z ^ j.val)⁻¹ = u.1 := by
            rw [(Commute.pow_left (Subgroup.mem_center_iff.mp hzZ u.1).symm j.val).eq,
              mul_inv_cancel_right]
          have hkr : k * (-r) = s := by
            dsimp only [k]
            calc -(s * r⁻¹) * (-r) = s * (r⁻¹ * r) := by ring
              _ = s := by rw [inv_mul_cancel₀ hr_spec.1, mul_one]
          calc e' * u.1 * e'⁻¹ = e ^ k.val * (z ^ j.val * u.1 * (z ^ j.val)⁻¹) * (e ^ k.val)⁻¹ := by
                simp only [e']; group
            _ = e ^ k.val * u.1 * (e ^ k.val)⁻¹ := by rw [hzu_j]
            _ = u.1 * z ^ (k.val * (-r).val) := hek_u k.val
            _ = u.1 * z ^ s.val := by
                rw [← pow_mod_of_pow_eq_one hz_pow, ← ZMod.val_mul, hkr]
            _ = u.1 * u.1 ^ (p ^ (c - 1)) := by rw [hs_spec.2]
        let fh := mkModularPGroupHom hp hc.1 u.1 e' u.2.2.1 he'_pow he'_conj
        ⟨fh.1, fh.2, fun hle => u.2.1 (hle ⟨⟨1, 0⟩,
          mkModularPGroupHom_apply_fst hp hc.1 u.1 e' u.2.2.1 he'_pow he'_conj⟩)⟩
      have hbuild_inj : Function.Injective build := by
        rintro ⟨u₁, j₁⟩ ⟨u₂, j₂⟩ h
        have hfun := congrArg (fun x => x.1) h
        have hu_eq : u₁ = u₂ := by
          apply Subtype.ext
          have h1 := congrArg (fun φ => φ ⟨1, 0⟩) hfun
          simpa only [build, mkModularPGroupHom_apply_fst] using h1
        subst hu_eq
        have hj_eq : j₁ = j₂ := by
          have h2 := congrArg (fun φ => φ ⟨0, 1⟩) hfun
          simp only [build, mkModularPGroupHom_apply_snd] at h2
          exact zmod_eq_of_pow_eq hz_ord (mul_left_cancel h2)
        exact Prod.ext rfl hj_eq
      have : Finite (ModularPGroup p (c + 1) →* P) :=
        Finite.of_injective (fun f => (f : _ → P)) DFunLike.coe_injective
      have hle := Nat.card_le_card_of_injective build hbuild_inj
      have hdom : Nat.card (U₂ c × ZMod p) = Nat.card (U₂ c) * p := by
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod p), ZMod.card]
      rw [hdom] at hle
      exact (Nat.mul_le_mul_left _ (Nat.sub_le p 1)).trans hle
    have hU₂_one_zero : Nat.card (U₂ 1) = 0 := by
      rw [Nat.card_eq_zero]
      left
      refine ⟨fun u => ?_⟩
      apply u.2.1
      have hmem : u.1 ∈ Subgroup.zpowers z := by simpa using u.2.2.2
      exact hEC (Subgroup.zpowers_le.mpr hzE hmem)
    -- Sum `|U₁(c)| + |U₂(c)|` over `c ∈ Icc 1 n` to get `|P \ C| = (p - 1) * |C|`.
    have hsum_out_card :
        ∑ c ∈ Finset.Icc 1 n, (Nat.card (U₁ c) + Nat.card (U₂ c)) = (p - 1) * Fintype.card C := by
      let S := Finset.univ.filter (fun u : P => u ∉ C)
      have hS_card : S.card = (p - 1) * Fintype.card C := by
        have hC_card : (Finset.univ.filter (fun u : P => u ∈ C)).card = Fintype.card C := by
          rw [← Fintype.card_subtype]
        have hadd : (Finset.univ.filter (fun u : P => u ∈ C)).card +
            (Finset.univ.filter (fun u : P => u ∉ C)).card = Fintype.card P := by
          have h := Finset.sum_filter_add_sum_filter_not
            (s := (Finset.univ : Finset P)) (p := fun u : P => u ∈ C) (f := fun _ => (1 : ℕ))
          simpa [Finset.sum_const, smul_eq_mul, Finset.card_univ] using h
        rw [hC_card, hP_eq] at hadd
        have h1 : 1 ≤ p := hp.one_le
        have hmul : (p - 1) * Fintype.card C + Fintype.card C = Fintype.card C * p := by
          zify [h1]; ring
        change (Finset.univ.filter (fun u : P => u ∉ C)).card = _
        omega
      rw [← hS_card]
      have hmap : ∀ u ∈ S, Nat.log p (orderOf u) ∈ Finset.Icc 1 n := by
        intro u hu
        rw [Finset.mem_filter] at hu
        have hu1 : u ≠ 1 := fun h => hu.2 (h ▸ C.one_mem)
        obtain ⟨c, hc⟩ := IsPGroup.iff_orderOf.mp hP u
        have hc1 : 1 ≤ c := by
          by_contra h0; have hc0 : c = 0 := by omega
          rw [hc0, pow_zero] at hc; exact hu1 (orderOf_eq_one_iff.mp hc)
        have hcn : c ≤ n := by
          have hdvd : orderOf u ∣ Fintype.card P := orderOf_dvd_card
          rw [hc, hn] at hdvd
          exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
        rw [hc, Nat.log_pow hp.one_lt, Finset.mem_Icc]
        exact ⟨hc1, hcn⟩
      rw [Finset.card_eq_sum_card_fiberwise hmap]
      refine Finset.sum_congr rfl ?_
      intro c hc
      rw [Finset.mem_Icc] at hc
      have hfib : (S.filter (fun u => Nat.log p (orderOf u) = c)).card =
          (Finset.univ.filter (fun u : P => u ∉ C ∧ orderOf u = p ^ c)).card := by
        congr 1; ext u
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨huC, hlog⟩
          obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hP u
          rw [hk, Nat.log_pow hp.one_lt] at hlog
          exact ⟨huC, hlog ▸ hk⟩
        · rintro ⟨huC, hord⟩
          exact ⟨huC, by rw [hord, Nat.log_pow hp.one_lt]⟩
      rw [hfib, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Fintype.card_subtype]
      have hsplit : ((Finset.univ.filter (fun u : P => u ∉ C ∧ orderOf u = p ^ c)).filter
            (fun u : P => u ^ (p ^ (c - 1)) ∈ Subgroup.zpowers z)).card +
          ((Finset.univ.filter (fun u : P => u ∉ C ∧ orderOf u = p ^ c)).filter
            (fun u : P => u ^ (p ^ (c - 1)) ∉ Subgroup.zpowers z)).card =
          (Finset.univ.filter (fun u : P => u ∉ C ∧ orderOf u = p ^ c)).card := by
        have h := Finset.sum_filter_add_sum_filter_not
          (s := Finset.univ.filter (fun u : P => u ∉ C ∧ orderOf u = p ^ c))
          (p := fun u : P => u ^ (p ^ (c - 1)) ∈ Subgroup.zpowers z) (f := fun _ => (1 : ℕ))
        simpa [Finset.sum_const, smul_eq_mul] using h
      rw [← hsplit, add_comm]
      congr 1
      · congr 1; ext u; simp [and_assoc]
      · congr 1; ext u; simp [and_assoc]
    -- Combine `s1` and `s2` bounds.
    rw [Finset.sum_union hdisj_s,
      Finset.sum_image (by intro x _ y _ h; cases h; rfl),
      Finset.sum_image (by intro x _ y _ h; cases h; rfl)] at hout_ge
    have hs1_le : ∑ c ∈ Finset.Icc 1 n, Nat.card (U₁ c) * (p - 1) ≤
        ∑ c ∈ Finset.Icc 1 n,
          Nat.card {f : Fam (false, c) →* P // Function.Injective f ∧ ¬ f.range ≤ C} :=
      Finset.sum_le_sum hU₁_ge
    have hs2_le : ∑ c ∈ Finset.Icc 1 n, Nat.card (U₂ c) * (p - 1) ≤
        ∑ c ∈ Finset.Icc 2 n,
          Nat.card {f : Fam (true, c) →* P // Function.Injective f ∧ ¬ f.range ≤ C} := by
      have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]
        have hn1 : 1 ≤ n := by
          have : p ^ 2 ≤ p ^ n := by rw [← hn, hP_eq]; nlinarith
          have := (Nat.pow_le_pow_iff_right hp.one_lt).mp this
          omega
        omega
      rw [hIcc, Finset.sum_insert (by simp), hU₂_one_zero, zero_mul, zero_add]
      exact Finset.sum_le_sum hU₂_ge
    have hout_final : (p - 1) * (p - 1) * Fintype.card C ≤
        ∑ K ∈ Finset.univ.filter (fun K : Subgroup P => ¬ IsCyclic K ∧ ¬ K ≤ C),
          Nat.card (MulAut K) := by
      have h1 : (p - 1) * (p - 1) * Fintype.card C =
          ∑ c ∈ Finset.Icc 1 n, Nat.card (U₁ c) * (p - 1) +
          ∑ c ∈ Finset.Icc 1 n, Nat.card (U₂ c) * (p - 1) := by
        rw [← Finset.sum_add_distrib]
        simp_rw [← add_mul]
        rw [← Finset.sum_mul, hsum_out_card]
        ring
      rw [h1]
      exact (Nat.add_le_add hs1_le hs2_le).trans hout_ge
    have htotal : (p ^ 2 - p) * (Fintype.card C - 1) + (p - 1) * (p - 1) * Fintype.card C ≤
        noncyclicGaussSum P := by
      rw [noncyclicGaussSum_eq_subgroup_add_not_le C]
      exact Nat.add_le_add hC_nc hout_final
    -- Final rational bound: `2*p - 2 + 1/p^2 ≤ gaussFun P`.
    rw [gaussFun_eq_one_add, hP_eq]
    have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
    have hC_pos : (0 : ℚ) < (Fintype.card C : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    have hC_ge_q : (p : ℚ) ^ 2 ≤ (Fintype.card C : ℚ) := by exact_mod_cast hC_ge
    have htot_q : ((p : ℚ) ^ 2 - (p : ℚ)) * ((Fintype.card C : ℚ) - 1) +
        ((p : ℚ) - 1) * ((p : ℚ) - 1) * (Fintype.card C : ℚ) ≤ (noncyclicGaussSum P : ℚ) := by
      have h1 : 1 ≤ Fintype.card C := Fintype.card_pos
      have h2 : p ≤ p ^ 2 := by nlinarith
      have h3 : 1 ≤ p := hp.one_le
      have hcast := Nat.cast_le (α := ℚ).mpr htotal
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2,
        Nat.cast_sub h1, Nat.cast_sub h3] at hcast
      simpa using hcast
    have hdiv : (2 * (p : ℚ) - 3 + 1 / (p : ℚ) ^ 2) * ((Fintype.card C : ℚ) * (p : ℚ)) ≤
        (noncyclicGaussSum P : ℚ) := by
      have hstep : (2 * (p : ℚ) - 3 + 1 / (p : ℚ) ^ 2) * ((Fintype.card C : ℚ) * (p : ℚ)) ≤
          ((p : ℚ) ^ 2 - (p : ℚ)) * ((Fintype.card C : ℚ) - 1) +
          ((p : ℚ) - 1) * ((p : ℚ) - 1) * (Fintype.card C : ℚ) := by
        have hdiff : ((p : ℚ) ^ 2 - (p : ℚ)) * ((Fintype.card C : ℚ) - 1) +
            ((p : ℚ) - 1) * ((p : ℚ) - 1) * (Fintype.card C : ℚ) -
            (2 * (p : ℚ) - 3 + 1 / (p : ℚ) ^ 2) * ((Fintype.card C : ℚ) * (p : ℚ)) =
            ((p : ℚ) - 1) * ((Fintype.card C : ℚ) - (p : ℚ) ^ 2) / (p : ℚ) := by
          field_simp [hp_pos.ne']
          ring
        have hnn : (0 : ℚ) ≤ ((p : ℚ) - 1) * ((Fintype.card C : ℚ) - (p : ℚ) ^ 2) / (p : ℚ) := by
          have hp1_q : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.one_le
          have hp1 : (0 : ℚ) ≤ (p : ℚ) - 1 := by linarith
          exact div_nonneg (mul_nonneg hp1 (by linarith)) hp_pos.le
        linarith
      linarith
    have hdiv' : 2 * (p : ℚ) - 3 + 1 / (p : ℚ) ^ 2 ≤
        (noncyclicGaussSum P : ℚ) / ((Fintype.card C : ℚ) * (p : ℚ)) :=
      (le_div_iff₀ (mul_pos hC_pos hp_pos)).mpr hdiv
    rw [Nat.cast_mul]
    linarith

/-- Every noncyclic finite odd `p`-group satisfies `37 / 9 ≤ gaussFun P`. -/
theorem odd_pgroup_noncyclic_gaussFun_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P) (hnc : ¬ IsCyclic P) :
    (37 : ℚ) / 9 ≤ gaussFun P := by
  have hsharp := odd_pgroup_noncyclic_gaussFun_ge_sharp hp hp2 hP hnc
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp3_q : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
  by_cases hp_eq3 : p = 3
  · subst hp_eq3
    norm_num at hsharp ⊢
    exact hsharp
  · have hp4 : (4 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (show 4 ≤ p by omega)
    have hpos : (0 : ℚ) ≤ 1 / (p : ℚ) ^ 2 := by positivity
    linarith

/-! ### Semidirect group `V_4 ⋊ Z_{2^c}` and `D_8` embedding constructor -/

/-- The nonabelian `2`-group `T_{2^(c+2)} = V_4 ⋊ Z_{2^c}` of order `2^(c+2)` (`c ≥ 2`) with
exponent `2^c`, represented on `ZMod (2^c) × ZMod 2 × ZMod 2` via `y x = x y z`. -/
@[ext]
private structure KleinSemidirectTwoPow (c : ℕ) where
  fst : ZMod (2 ^ c)
  snd : ZMod 2
  thd : ZMod 2
  deriving DecidableEq

private def zmodTwoPowParity (c : ℕ) (a : ZMod (2 ^ c)) : ZMod 2 :=
  if hc : 0 < c then ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) a else 0

private theorem zmodTwoPowParity_zero (c : ℕ) : zmodTwoPowParity c 0 = 0 := by
  unfold zmodTwoPowParity
  split_ifs <;> simp

private theorem zmodTwoPowParity_add (c : ℕ) (a b : ZMod (2 ^ c)) :
    zmodTwoPowParity c (a + b) = zmodTwoPowParity c a + zmodTwoPowParity c b := by
  unfold zmodTwoPowParity
  split_ifs
  · exact map_add _ a b
  · simp

private theorem zmodTwoPowParity_one {c : ℕ} (hc : 0 < c) : zmodTwoPowParity c 1 = 1 := by
  unfold zmodTwoPowParity
  simp only [hc, ↓reduceDIte, map_one]

private theorem zmodTwoPowParity_natCast {c : ℕ} (hc : 0 < c) (k : ℕ) :
    zmodTwoPowParity c (k : ZMod (2 ^ c)) = (k : ZMod 2) := by
  unfold zmodTwoPowParity
  simp only [hc, ↓reduceDIte, map_natCast]

private instance (c : ℕ) : Group (KleinSemidirectTwoPow c) where
  one := ⟨0, 0, 0⟩
  mul g₁ g₂ :=
    ⟨g₁.fst + g₂.fst, g₁.snd + g₂.snd, g₁.thd + g₂.thd + g₁.snd * zmodTwoPowParity c g₂.fst⟩
  inv g := ⟨-g.fst, g.snd, g.thd + g.snd * zmodTwoPowParity c g.fst⟩
  mul_assoc g₁ g₂ g₃ := by
    apply KleinSemidirectTwoPow.ext
    · exact add_assoc g₁.fst g₂.fst g₃.fst
    · exact add_assoc g₁.snd g₂.snd g₃.snd
    · change (g₁.thd + g₂.thd + g₁.snd * zmodTwoPowParity c g₂.fst) + g₃.thd +
          (g₁.snd + g₂.snd) * zmodTwoPowParity c g₃.fst =
        g₁.thd + (g₂.thd + g₃.thd + g₂.snd * zmodTwoPowParity c g₃.fst) +
          g₁.snd * zmodTwoPowParity c (g₂.fst + g₃.fst)
      rw [zmodTwoPowParity_add]
      ring
  one_mul g := by
    apply KleinSemidirectTwoPow.ext
    · exact zero_add g.fst
    · exact zero_add g.snd
    · change 0 + g.thd + 0 * zmodTwoPowParity c g.fst = g.thd; ring
  mul_one g := by
    apply KleinSemidirectTwoPow.ext
    · exact add_zero g.fst
    · exact add_zero g.snd
    · change g.thd + 0 + g.snd * zmodTwoPowParity c 0 = g.thd
      rw [zmodTwoPowParity_zero]; ring
  inv_mul_cancel g := by
    apply KleinSemidirectTwoPow.ext
    · exact neg_add_cancel g.fst
    · exact zmod_two_add_self g.snd
    · change (g.thd + g.snd * zmodTwoPowParity c g.fst) + g.thd +
          g.snd * zmodTwoPowParity c g.fst = 0
      rw [show (g.thd + g.snd * zmodTwoPowParity c g.fst) + g.thd +
            g.snd * zmodTwoPowParity c g.fst =
          (g.thd + g.thd) + (g.snd * zmodTwoPowParity c g.fst +
            g.snd * zmodTwoPowParity c g.fst) by ring,
        zmod_two_add_self, zmod_two_add_self, add_zero]

private def kleinSemidirectTwoPowEquivProd (c : ℕ) :
    KleinSemidirectTwoPow c ≃ ZMod (2 ^ c) × ZMod 2 × ZMod 2 where
  toFun g := (g.fst, g.snd, g.thd)
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance (c : ℕ) : Fintype (KleinSemidirectTwoPow c) :=
  have : NeZero (2 ^ c) := ⟨pow_ne_zero c (by decide)⟩
  Fintype.ofEquiv (ZMod (2 ^ c) × ZMod 2 × ZMod 2) (kleinSemidirectTwoPowEquivProd c).symm

private theorem card_kleinSemidirectTwoPow (c : ℕ) :
    Fintype.card (KleinSemidirectTwoPow c) = 2 ^ (c + 2) := by
  have : NeZero (2 ^ c) := ⟨pow_ne_zero c (by decide)⟩
  rw [Fintype.card_congr (kleinSemidirectTwoPowEquivProd c), Fintype.card_prod, Fintype.card_prod,
    ZMod.card, ZMod.card, pow_add]
  ring

private theorem not_commutative_kleinSemidirectTwoPow {c : ℕ} (hc : 1 ≤ c) :
    ¬ IsMulCommutative (KleinSemidirectTwoPow c) := by
  intro hcomm
  have h := congrArg KleinSemidirectTwoPow.thd
    (hcomm.is_comm.comm (⟨0, 1, 0⟩ : KleinSemidirectTwoPow c) ⟨1, 0, 0⟩)
  change (0 + 0 + 1 * zmodTwoPowParity c 1 : ZMod 2) = 0 + 0 + 0 * zmodTwoPowParity c 0 at h
  rw [zmodTwoPowParity_one (by omega), zmodTwoPowParity_zero] at h
  norm_num at h

private theorem kleinSemidirectTwoPow_pow_two_pow {c : ℕ} (hc : 2 ≤ c)
    (g : KleinSemidirectTwoPow c) : g ^ (2 ^ c) = 1 := by
  have hsq : g ^ 2 = ⟨g.fst + g.fst, 0, g.snd * zmodTwoPowParity c g.fst⟩ := by
    rw [sq]
    apply KleinSemidirectTwoPow.ext
    · rfl
    · exact zmod_two_add_self g.snd
    · change g.thd + g.thd + g.snd * zmodTwoPowParity c g.fst = g.snd * zmodTwoPowParity c g.fst
      rw [zmod_two_add_self, zero_add]
  have h4 : g ^ 4 = ⟨((4 : ℕ) : ZMod (2 ^ c)) * g.fst, 0, 0⟩ := by
    change g ^ (2 * 2) = _
    rw [pow_mul, hsq, sq]
    apply KleinSemidirectTwoPow.ext
    · change (g.fst + g.fst) + (g.fst + g.fst) = ((4 : ℕ) : ZMod (2 ^ c)) * g.fst
      push_cast; ring
    · change (0 : ZMod 2) + 0 = 0; simp
    · change g.snd * zmodTwoPowParity c g.fst + g.snd * zmodTwoPowParity c g.fst +
          0 * zmodTwoPowParity c (g.fst + g.fst) = 0
      rw [zmod_two_add_self]; ring
  have hpow0 : ∀ (a : ZMod (2 ^ c)) (k : ℕ),
      (⟨a, 0, 0⟩ : KleinSemidirectTwoPow c) ^ k = ⟨(k : ZMod (2 ^ c)) * a, 0, 0⟩ := by
    intro a k
    induction k with
    | zero =>
      apply KleinSemidirectTwoPow.ext
      · change (0 : ZMod (2 ^ c)) = ((0 : ℕ) : ZMod (2 ^ c)) * a; simp
      · rfl
      · rfl
    | succ k ih =>
      rw [pow_succ, ih]
      apply KleinSemidirectTwoPow.ext
      · change (k : ZMod (2 ^ c)) * a + a = ((k + 1 : ℕ) : ZMod (2 ^ c)) * a
        push_cast; ring
      · change (0 : ZMod 2) + 0 = 0; simp
      · change 0 + 0 + 0 * zmodTwoPowParity c a = 0; ring
  have hsplit : 2 ^ c = 4 * 2 ^ (c - 2) := by
    calc 2 ^ c = 2 ^ (2 + (c - 2)) := by rw [Nat.add_sub_of_le hc]
      _ = 2 ^ 2 * 2 ^ (c - 2) := by rw [pow_add]
      _ = 4 * 2 ^ (c - 2) := by norm_num
  rw [hsplit, pow_mul, h4, hpow0]
  apply KleinSemidirectTwoPow.ext
  · change ((2 ^ (c - 2) : ℕ) : ZMod (2 ^ c)) * (((4 : ℕ) : ZMod (2 ^ c)) * g.fst) = 0
    have h0 : ((2 ^ (c - 2) : ℕ) : ZMod (2 ^ c)) * ((4 : ℕ) : ZMod (2 ^ c)) = 0 := by
      rw [← Nat.cast_mul, mul_comm, ← hsplit, ZMod.natCast_self]
    rw [← mul_assoc, h0, zero_mul]
  · rfl
  · rfl

private theorem not_iso_kleinSemidirect_modularTwo {c d : ℕ} (hc : 2 ≤ c) (hd : 3 ≤ d) :
    ¬ Nonempty (KleinSemidirectTwoPow c ≃* ModularPGroup 2 (d + 1)) := by
  rintro ⟨e⟩
  have hcard := Fintype.card_congr e.toEquiv
  rw [card_kleinSemidirectTwoPow, card_modularPGroup (by omega : 1 ≤ d + 1)] at hcard
  have hcd : c + 2 = d + 1 := Nat.pow_right_injective (by decide : 2 ≤ 2) hcard
  have hd_eq : d = c + 1 := by omega
  subst hd_eq
  -- In `ModularPGroup 2 (c + 2)`, `⟨1, 0⟩ ^ (2 ^ c) ≠ 1`, whereas every element of `T_{2^(c+2)}` has `g^(2^c) = 1`.
  have hx_pow : ∀ k : ℕ, (⟨1, 0⟩ : ModularPGroup 2 (c + 1 + 1)) ^ k = ⟨(k : ZMod (2 ^ (c + 1))), 0⟩ := by
    intro k
    induction k with
    | zero =>
      apply ModularPGroup.ext
      · change (0 : ZMod (2 ^ (c + 1))) = ((0 : ℕ) : ZMod (2 ^ (c + 1))); simp
      · rfl
    | succ k ih =>
      rw [pow_succ, ih]
      apply ModularPGroup.ext
      · change (k : ZMod (2 ^ (c + 1 + 1 - 1))) + (1 : ZMod (2 ^ (c + 1 + 1 - 1))) *
            modTwist 2 (c + 1 + 1) 0 =
          ((k + 1 : ℕ) : ZMod (2 ^ (c + 1 + 1 - 1)))
        have htw0 : modTwist 2 (c + 1 + 1) 0 = 1 := by simp [modTwist]
        rw [htw0]; push_cast; ring
      · change (0 : ZMod 2) + 0 = 0; simp
  have h1 : (⟨1, 0⟩ : ModularPGroup 2 (c + 1 + 1)) ^ (2 ^ c) = 1 := by
    have hg := kleinSemidirectTwoPow_pow_two_pow hc (e.symm ⟨1, 0⟩)
    have h' := congrArg e hg
    rw [map_pow, MulEquiv.apply_symm_apply, map_one] at h'
    exact h'
  rw [hx_pow (2 ^ c)] at h1
  have h0 : ((2 ^ c : ℕ) : ZMod (2 ^ (c + 1))) = 0 := congrArg ModularPGroup.fst h1
  have hdvd : 2 ^ (c + 1) ∣ 2 ^ c := (ZMod.natCast_eq_zero_iff _ _).mp h0
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
  omega

/-- Construct an injective homomorphism `KleinSemidirectTwoPow c →* G` (`c ≥ 2`) sending
`⟨1, 0, 0⟩ ↦ u`, `⟨0, 1, 0⟩ ↦ y`, `⟨0, 0, 1⟩ ↦ z`. -/
private def mkKleinSemidirectTwoPowHom {c : ℕ} (hc : 2 ≤ c) {G : Type*} [Group G]
    (u y z : G) (hu_ord : orderOf u = 2 ^ c) (hy2 : y ^ 2 = 1) (hz2 : z ^ 2 = 1) (hz1 : z ≠ 1)
    (huz : u * z = z * u) (hyz : y * z = z * y) (huy : u * y * u⁻¹ = y * z)
    (hnotz : u ^ (2 ^ (c - 1)) ≠ z) :
    {f : KleinSemidirectTwoPow c →* G // Function.Injective f} := by
  have : NeZero (2 ^ c) := ⟨pow_ne_zero c (by decide)⟩
  have hu_pow : u ^ (2 ^ c) = 1 := by have h := pow_orderOf_eq_one u; rwa [hu_ord] at h
  have hyu : y * u = u * y * z := by
    have h1 : u * y = y * u * z := by
      calc u * y = (u * y * u⁻¹) * u := by group
        _ = y * z * u := by rw [huy]
        _ = y * u * z := by rw [mul_assoc, ← huz, ← mul_assoc]
    calc y * u = (y * u * z) * z := by rw [mul_assoc, ← sq, hz2, mul_one]
      _ = u * y * z := by rw [← h1]
  have hy_uk : ∀ k : ℕ, y * u ^ k = u ^ k * y * z ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc y * u ^ (k + 1) = (y * u ^ k) * u := by rw [pow_succ, mul_assoc]
        _ = u ^ k * y * z ^ k * u := by rw [ih]
        _ = u ^ k * (y * u) * z ^ k := by
            rw [mul_assoc, mul_assoc, (Commute.pow_left huz.symm k).eq]; group
        _ = u ^ k * (u * y * z) * z ^ k := by rw [hyu]
        _ = u ^ (k + 1) * y * z ^ (k + 1) := by rw [pow_succ, pow_succ]; group
  have hyb_uk : ∀ (b : ZMod 2) (k : ℕ),
      y ^ b.val * u ^ k = u ^ k * y ^ b.val * z ^ (b.val * k) := by
    intro b k
    rcases zmod_two_eq_zero_or_one b with rfl | rfl
    · simp [ZMod.val_zero]
    · rw [show (1 : ZMod 2).val = 1 from rfl, pow_one, one_mul]
      exact hy_uk k
  let f : KleinSemidirectTwoPow c →* G :=
    { toFun := fun g => u ^ g.fst.val * y ^ g.snd.val * z ^ g.thd.val
      map_one' := by
        change u ^ (0 : ZMod (2 ^ c)).val * y ^ (0 : ZMod 2).val * z ^ (0 : ZMod 2).val = 1
        simp [ZMod.val_zero]
      map_mul' := fun g₁ g₂ => by
        change u ^ (g₁.fst + g₂.fst).val * y ^ (g₁.snd + g₂.snd).val *
            z ^ (g₁.thd + g₂.thd + g₁.snd * zmodTwoPowParity c g₂.fst).val =
          (u ^ g₁.fst.val * y ^ g₁.snd.val * z ^ g₁.thd.val) *
          (u ^ g₂.fst.val * y ^ g₂.snd.val * z ^ g₂.thd.val)
        have hu_m : u ^ (g₁.fst + g₂.fst).val = u ^ g₁.fst.val * u ^ g₂.fst.val := by
          rw [ZMod.val_add]; exact pow_add_mod_of_pow_eq_one_aux hu_pow _ _
        have hy_m : y ^ (g₁.snd + g₂.snd).val = y ^ g₁.snd.val * y ^ g₂.snd.val := by
          rw [ZMod.val_add]; exact pow_add_mod_of_pow_eq_one_aux hy2 _ _
        have hz_m : z ^ (g₁.thd + g₂.thd + g₁.snd * zmodTwoPowParity c g₂.fst).val =
            z ^ g₁.thd.val * z ^ g₂.thd.val * z ^ (g₁.snd.val * g₂.fst.val) := by
          have hp_eq : zmodTwoPowParity c g₂.fst = (g₂.fst.val : ZMod 2) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val g₂.fst]
            exact zmodTwoPowParity_natCast (by omega) _
          have hcast : g₁.thd + g₂.thd + g₁.snd * zmodTwoPowParity c g₂.fst =
              (((g₁.thd.val + g₂.thd.val + g₁.snd.val * g₂.fst.val : ℕ)) : ZMod 2) := by
            rw [hp_eq]; push_cast [ZMod.natCast_zmod_val]; rfl
          rw [hcast, ZMod.val_natCast, pow_mod_of_pow_eq_one hz2, pow_add, pow_add]
        rw [hu_m, hy_m, hz_m]
        have hczu := (Commute.pow_pow huz g₂.fst.val g₁.thd.val).eq
        have hczy := (Commute.pow_pow hyz g₂.snd.val g₁.thd.val).eq
        have hzc4 : z ^ g₁.thd.val * z ^ (g₁.snd.val * g₂.fst.val) =
            z ^ (g₁.snd.val * g₂.fst.val) * z ^ g₁.thd.val := by
          rw [← pow_add, add_comm, pow_add]
        calc u ^ g₁.fst.val * u ^ g₂.fst.val * (y ^ g₁.snd.val * y ^ g₂.snd.val) *
              (z ^ g₁.thd.val * z ^ g₂.thd.val * z ^ (g₁.snd.val * g₂.fst.val))
            = u ^ g₁.fst.val * (u ^ g₂.fst.val * y ^ g₁.snd.val * z ^ (g₁.snd.val * g₂.fst.val)) *
              (z ^ g₁.thd.val * y ^ g₂.snd.val) * z ^ g₂.thd.val := by
                have hzc1 := (Commute.pow_pow hyz g₂.snd.val (g₁.snd.val * g₂.fst.val)).eq
                have hzc3 : z ^ g₂.thd.val * z ^ (g₁.snd.val * g₂.fst.val) =
                    z ^ (g₁.snd.val * g₂.fst.val) * z ^ g₂.thd.val := by
                  rw [← pow_add, add_comm, pow_add]
                calc u ^ g₁.fst.val * u ^ g₂.fst.val * (y ^ g₁.snd.val * y ^ g₂.snd.val) *
                      (z ^ g₁.thd.val * z ^ g₂.thd.val * z ^ (g₁.snd.val * g₂.fst.val))
                    = u ^ g₁.fst.val * u ^ g₂.fst.val * y ^ g₁.snd.val *
                      (y ^ g₂.snd.val * z ^ g₁.thd.val) *
                      (z ^ g₂.thd.val * z ^ (g₁.snd.val * g₂.fst.val)) := by group
                  _ = u ^ g₁.fst.val * u ^ g₂.fst.val * y ^ g₁.snd.val *
                      (z ^ g₁.thd.val * y ^ g₂.snd.val) *
                      (z ^ (g₁.snd.val * g₂.fst.val) * z ^ g₂.thd.val) := by rw [hczy, hzc3]
                  _ = u ^ g₁.fst.val * u ^ g₂.fst.val * y ^ g₁.snd.val * z ^ g₁.thd.val *
                      (y ^ g₂.snd.val * z ^ (g₁.snd.val * g₂.fst.val)) * z ^ g₂.thd.val := by group
                  _ = u ^ g₁.fst.val * u ^ g₂.fst.val * y ^ g₁.snd.val * z ^ g₁.thd.val *
                      (z ^ (g₁.snd.val * g₂.fst.val) * y ^ g₂.snd.val) * z ^ g₂.thd.val := by rw [hzc1]
                  _ = u ^ g₁.fst.val * u ^ g₂.fst.val * y ^ g₁.snd.val *
                      (z ^ g₁.thd.val * z ^ (g₁.snd.val * g₂.fst.val)) *
                      y ^ g₂.snd.val * z ^ g₂.thd.val := by group
                  _ = u ^ g₁.fst.val * (u ^ g₂.fst.val * y ^ g₁.snd.val * z ^ (g₁.snd.val * g₂.fst.val)) *
                      (z ^ g₁.thd.val * y ^ g₂.snd.val) * z ^ g₂.thd.val := by
                        rw [hzc4]; group
          _ = u ^ g₁.fst.val * (y ^ g₁.snd.val * u ^ g₂.fst.val) *
              (z ^ g₁.thd.val * y ^ g₂.snd.val) * z ^ g₂.thd.val := by rw [← hyb_uk]
          _ = u ^ g₁.fst.val * y ^ g₁.snd.val * (u ^ g₂.fst.val * z ^ g₁.thd.val) *
              y ^ g₂.snd.val * z ^ g₂.thd.val := by group
          _ = u ^ g₁.fst.val * y ^ g₁.snd.val * (z ^ g₁.thd.val * u ^ g₂.fst.val) *
              y ^ g₂.snd.val * z ^ g₂.thd.val := by rw [hczu]
          _ = _ := by group }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_one']
    intro g
    constructor
    · intro hfg
      change u ^ g.fst.val * y ^ g.snd.val * z ^ g.thd.val = 1 at hfg
      have hb0 : g.snd = 0 := by
        rcases zmod_two_eq_zero_or_one g.snd with h0 | h1
        · exact h0
        · exfalso
          rw [h1, show (1 : ZMod 2).val = 1 from rfl, pow_one] at hfg
          have hy_eq : y = (u ^ g.fst.val)⁻¹ * (z ^ g.thd.val)⁻¹ := by
            calc y = (u ^ g.fst.val)⁻¹ * (u ^ g.fst.val * y * z ^ g.thd.val) * (z ^ g.thd.val)⁻¹ := by
                  group
              _ = (u ^ g.fst.val)⁻¹ * (z ^ g.thd.val)⁻¹ := by rw [hfg, mul_one]
          have hcomm_y : u * y = y * u := by
            rw [hy_eq]
            have h1' : u * (u ^ g.fst.val)⁻¹ = (u ^ g.fst.val)⁻¹ * u := by
              calc u * (u ^ g.fst.val)⁻¹ = (u ^ g.fst.val)⁻¹ * (u ^ g.fst.val * u) * (u ^ g.fst.val)⁻¹ := by
                    group
                _ = (u ^ g.fst.val)⁻¹ * (u * u ^ g.fst.val) * (u ^ g.fst.val)⁻¹ := by
                    rw [← pow_succ, pow_succ']
                _ = (u ^ g.fst.val)⁻¹ * u := by group
            have h2' := (Commute.pow_right huz g.thd.val).inv_right.eq
            calc u * ((u ^ g.fst.val)⁻¹ * (z ^ g.thd.val)⁻¹)
                = (u * (u ^ g.fst.val)⁻¹) * (z ^ g.thd.val)⁻¹ := by group
              _ = (u ^ g.fst.val)⁻¹ * (u * (z ^ g.thd.val)⁻¹) := by rw [h1']; group
              _ = (u ^ g.fst.val)⁻¹ * (z ^ g.thd.val)⁻¹ * u := by rw [h2']; group
          have hz_eq1 : z = 1 := by
            have : y * z = y * 1 := by rw [← huy, hcomm_y, mul_inv_cancel_right, mul_one]
            exact mul_left_cancel this
          exact hz1 hz_eq1
      have hd0 : g.thd = 0 := by
        rcases zmod_two_eq_zero_or_one g.thd with h0 | h1
        · exact h0
        · exfalso
          rw [hb0, ZMod.val_zero, pow_zero, mul_one, h1, show (1 : ZMod 2).val = 1 from rfl,
            pow_one] at hfg
          have hua_z : u ^ g.fst.val = z := by
            calc u ^ g.fst.val = (u ^ g.fst.val * z) * z := by rw [mul_assoc, ← sq, hz2, mul_one]
              _ = z := by rw [hfg, one_mul]
          have hsq : u ^ (2 * g.fst.val) = 1 := by
            rw [two_mul, pow_add, hua_z, ← sq, hz2]
          set v := g.fst.val
          have hlt : v < 2 ^ c := g.fst.val_lt
          have hdvd : orderOf u ∣ 2 * v := orderOf_dvd_of_pow_eq_one hsq
          have h2c : 2 * 2 ^ (c - 1) = 2 ^ c := by rw [← pow_succ']; congr 1; omega
          rw [hu_ord, ← h2c] at hdvd
          obtain ⟨t, ht⟩ := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
          have ht_lt : t < 2 := by
            rw [ht, ← h2c] at hlt
            have hpos : 0 < 2 ^ (c - 1) := pow_pos (by decide) _
            nlinarith
          interval_cases t
          · rw [ht, mul_zero, pow_zero] at hua_z
            exact hz1 hua_z.symm
          · rw [ht, mul_one] at hua_z
            exact hnotz hua_z
      simp only [hb0, hd0, ZMod.val_zero, pow_zero, mul_one] at hfg
      exact KleinSemidirectTwoPow.ext (zmod_eq_zero_of_pow_eq_one hu_ord hfg) hb0 hd0
    · intro h; rw [h, map_one]
  exact ⟨f, hfinj⟩

private theorem mkKleinSemidirectTwoPowHom_apply_fst {c : ℕ} (hc : 2 ≤ c) {G : Type*} [Group G]
    (u y z : G) (hu_ord : orderOf u = 2 ^ c) (hy2 : y ^ 2 = 1) (hz2 : z ^ 2 = 1) (hz1 : z ≠ 1)
    (huz : u * z = z * u) (hyz : y * z = z * y) (huy : u * y * u⁻¹ = y * z)
    (hnotz : u ^ (2 ^ (c - 1)) ≠ z) :
    (mkKleinSemidirectTwoPowHom hc u y z hu_ord hy2 hz2 hz1 huz hyz huy hnotz).1 ⟨1, 0, 0⟩ = u := by
  have : Fact (1 < 2 ^ c) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
  change u ^ (1 : ZMod (2 ^ c)).val * y ^ (0 : ZMod 2).val * z ^ (0 : ZMod 2).val = u
  simp only [ZMod.val_one, ZMod.val_zero, pow_one, pow_zero, mul_one]

private theorem mkKleinSemidirectTwoPowHom_apply_snd {c : ℕ} (hc : 2 ≤ c) {G : Type*} [Group G]
    (u y z : G) (hu_ord : orderOf u = 2 ^ c) (hy2 : y ^ 2 = 1) (hz2 : z ^ 2 = 1) (hz1 : z ≠ 1)
    (huz : u * z = z * u) (hyz : y * z = z * y) (huy : u * y * u⁻¹ = y * z)
    (hnotz : u ^ (2 ^ (c - 1)) ≠ z) :
    (mkKleinSemidirectTwoPowHom hc u y z hu_ord hy2 hz2 hz1 huz hyz huy hnotz).1 ⟨0, 1, 0⟩ = y := by
  change u ^ (0 : ZMod (2 ^ c)).val * y ^ (1 : ZMod 2).val * z ^ (0 : ZMod 2).val = y
  simp only [ZMod.val_zero, show (1 : ZMod 2).val = 1 from rfl, pow_zero, pow_one, one_mul, mul_one]

/-- Construct an injective homomorphism `DihedralGroup 4 →* G` sending `r 1 ↦ r` and `sr 0 ↦ s`. -/
private def mkDihedralEightHom {G : Type*} [Group G] (r s : G)
    (hr_ord : orderOf r = 4) (hs2 : s ^ 2 = 1) (hconj : s * r * s⁻¹ = r⁻¹)
    (hs_not : s ∉ Subgroup.zpowers r) :
    {f : DihedralGroup 4 →* G // Function.Injective f} := by
  have hrpow : r ^ 4 = 1 := by have h := pow_orderOf_eq_one r; rwa [hr_ord] at h
  have hsr : s * r = r⁻¹ * s := by
    calc s * r = (s * r * s⁻¹) * s := by group
      _ = r⁻¹ * s := by rw [hconj]
  have hrs : r * s = s * r⁻¹ := by
    calc r * s = r * (s * r) * r⁻¹ := by group
      _ = r * (r⁻¹ * s) * r⁻¹ := by rw [hsr]
      _ = s * r⁻¹ := by group
  have hrpow_s : ∀ k : ℕ, r ^ k * s = s * (r⁻¹) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc r ^ (k + 1) * s = r ^ k * (r * s) := by rw [pow_succ, mul_assoc]
        _ = r ^ k * (s * r⁻¹) := by rw [hrs]
        _ = (r ^ k * s) * r⁻¹ := by rw [mul_assoc]
        _ = s * (r⁻¹) ^ k * r⁻¹ := by rw [ih]
        _ = s * (r⁻¹) ^ (k + 1) := by rw [mul_assoc, pow_succ]
  have hinv_pow : ∀ i : ZMod 4, (r⁻¹) ^ i.val = r ^ (-i).val := by
    intro i
    rw [inv_pow]
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, ← pow_mod_of_pow_eq_one hrpow, ← ZMod.val_add, neg_add_cancel,
      ZMod.val_zero, pow_zero]
  have hrpow_add : ∀ i j : ZMod 4, r ^ (i + j).val = r ^ i.val * r ^ j.val := fun i j => by
    rw [ZMod.val_add]; exact pow_add_mod_of_pow_eq_one_aux hrpow _ _
  have hrpow_sub : ∀ i j : ZMod 4, r ^ (j - i).val = r ^ (-i).val * r ^ j.val := fun i j => by
    rw [sub_eq_add_neg, add_comm, hrpow_add]
  let f : DihedralGroup 4 →* G :=
    { toFun := fun g =>
        match g with
        | DihedralGroup.r i => r ^ i.val
        | DihedralGroup.sr j => s * r ^ j.val
      map_one' := by change r ^ (0 : ZMod 4).val = 1; simp [ZMod.val_zero]
      map_mul' := fun g₁ g₂ => by
        cases g₁ with
        | r i =>
          cases g₂ with
          | r j => exact hrpow_add i j
          | sr j =>
            change s * r ^ (j - i).val = r ^ i.val * (s * r ^ j.val)
            rw [← mul_assoc, hrpow_s, hinv_pow, mul_assoc, hrpow_sub]
        | sr i =>
          cases g₂ with
          | r j =>
            change s * r ^ (i + j).val = (s * r ^ i.val) * r ^ j.val
            rw [mul_assoc, hrpow_add]
          | sr j =>
            change r ^ (j - i).val = (s * r ^ i.val) * (s * r ^ j.val)
            calc r ^ (j - i).val = r ^ (-i).val * r ^ j.val := hrpow_sub i j
              _ = (s * s) * (r ^ (-i).val * r ^ j.val) := by rw [← sq, hs2, one_mul]
              _ = s * ((s * (r⁻¹) ^ i.val) * r ^ j.val) := by rw [hinv_pow]; group
              _ = s * ((r ^ i.val * s) * r ^ j.val) := by rw [← hrpow_s]
              _ = (s * r ^ i.val) * (s * r ^ j.val) := by group }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_one']
    intro g
    constructor
    · intro hfg
      cases g with
      | r i =>
        change r ^ i.val = 1 at hfg
        rw [zmod_eq_zero_of_pow_eq_one hr_ord hfg]; rfl
      | sr j =>
        exfalso
        change s * r ^ j.val = 1 at hfg
        apply hs_not
        refine ⟨-(j.val : ℤ), ?_⟩
        change r ^ (-(j.val : ℤ)) = s
        rw [zpow_neg, zpow_natCast]
        calc (r ^ j.val)⁻¹ = s * r ^ j.val * (r ^ j.val)⁻¹ := by rw [hfg, one_mul]
          _ = s := by group
    · intro h; rw [h, map_one]
  exact ⟨f, hfinj⟩

private theorem mkDihedralEightHom_apply_r {G : Type*} [Group G] (r s : G)
    (hr_ord : orderOf r = 4) (hs2 : s ^ 2 = 1) (hconj : s * r * s⁻¹ = r⁻¹)
    (hs_not : s ∉ Subgroup.zpowers r) :
    (mkDihedralEightHom r s hr_ord hs2 hconj hs_not).1 (DihedralGroup.r 1) = r := by
  change r ^ (1 : ZMod 4).val = r
  rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]

private theorem mkDihedralEightHom_apply_sr {G : Type*} [Group G] (r s : G)
    (hr_ord : orderOf r = 4) (hs2 : s ^ 2 = 1) (hconj : s * r * s⁻¹ = r⁻¹)
    (hs_not : s ∉ Subgroup.zpowers r) :
    (mkDihedralEightHom r s hr_ord hs2 hconj hs_not).1 (DihedralGroup.sr 0) = s := by
  change s * r ^ (0 : ZMod 4).val = s
  simp [ZMod.val_zero]

/-! ### Master Inequality for cyclic-center normal-`V_4` `2`-groups -/

open Classical in
/-- Master inequality for a finite non-abelian `2`-group `P` with a normal subgroup `E ≃* V_4`
whose centralizer `C = C_P(E)` has index `2`, with central involution `z ∈ E ∩ Z(P)` and
non-central `y ∈ E \ ⟨z⟩`.
Provides:
1. `noncyclicGaussSum C + Fintype.card P ≤ noncyclicGaussSum P` (via nonabelian outside-`C` embeddings);
2. `2 * Fintype.card P - 2 + S_nonab(C) + |U₁| ≤ noncyclicGaussSum P`. -/
private theorem cyclic_center_normal_kleinFour_master_bound {P : Type*} [Group P] [Fintype P]
    (hP : IsPGroup 2 P) (E : Subgroup P)
    (hE : Nonempty (E ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))
    (hidx2 : (Subgroup.centralizer (E : Set P)).index = 2)
    (z y : P) (hzE : z ∈ E) (hyE : y ∈ E) (hzZ : z ∈ Subgroup.center P)
    (hz_ord : orderOf z = 2) (hy2 : y ^ 2 = 1) (hy_not_z : y ∉ Subgroup.zpowers z)
    (huy : ∀ u : P, u ∉ Subgroup.centralizer (E : Set P) → u * y * u⁻¹ = y * z) :
    let C := Subgroup.centralizer (E : Set P)
    let U₁ := Finset.univ.filter (fun u : P =>
      u ∉ C ∧ u ^ (2 ^ (Nat.log 2 (orderOf u) - 1)) ≠ z)
    noncyclicGaussSum C + Fintype.card P ≤ noncyclicGaussSum P ∧
    2 * Fintype.card P - 2 +
      (∑ K ∈ Finset.univ.filter (fun K : Subgroup C => ¬ IsCyclic K ∧ ¬ IsMulCommutative K),
        Nat.card (MulAut K)) + U₁.card ≤ noncyclicGaussSum P := by
  intro C U₁
  obtain ⟨eE⟩ := hE
  have hEcomm : IsMulCommutative E := isMulCommutative_of_mulEquiv eE.symm inferInstance
  have hEC : E ≤ C := fun x hx w hw => congrArg Subtype.val (hEcomm.is_comm.comm ⟨w, hw⟩ ⟨x, hx⟩)
  have hP_eq : Fintype.card P = 2 * Fintype.card C := by
    rw [← Nat.card_eq_fintype_card (α := P), ← Nat.card_eq_fintype_card (α := C),
      ← hidx2, mul_comm, Subgroup.card_mul_index C]
  have hz2 : z ^ 2 = 1 := by have h := pow_orderOf_eq_one z; rwa [hz_ord] at h
  have hz1 : z ≠ 1 := fun h => by rw [h, orderOf_one] at hz_ord; omega
  have hyz : y * z = z * y := Subgroup.mem_center_iff.mp hzZ y
  have hy1 : y ≠ 1 := fun h => hy_not_z (h ▸ (Subgroup.zpowers z).one_mem)
  have hy_ne_z : y ≠ z := fun h => hy_not_z (h ▸ Subgroup.mem_zpowers z)
  have hy_not_z' : ∀ ε : ZMod 2, y * z ^ ε.val ∉ Subgroup.zpowers z := fun ε hm =>
    hy_not_z (by
      have h1 := (Subgroup.zpowers z).mul_mem hm
        ((Subgroup.zpowers z).inv_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers z) ε.val))
      simpa using h1)
  have hy'_sq : ∀ ε : ZMod 2, (y * z ^ ε.val) ^ 2 = 1 := fun ε => by
    rw [Commute.mul_pow (Commute.pow_right hyz ε.val) 2, hy2, one_mul,
      ← pow_mul, mul_comm ε.val 2, pow_mul, hz2, one_pow]
  have hy'_conj : ∀ (u : P) (ε : ZMod 2), u ∉ C → u * (y * z ^ ε.val) * u⁻¹ = (y * z ^ ε.val) * z := by
    intro u ε huC
    have hzu := (Commute.pow_right (Subgroup.mem_center_iff.mp hzZ u) ε.val).eq
    calc u * (y * z ^ ε.val) * u⁻¹ = (u * y * u⁻¹) * (u * z ^ ε.val * u⁻¹) := by group
      _ = (y * z) * z ^ ε.val := by rw [huy u huC, hzu, mul_inv_cancel_right]
      _ = (y * z ^ ε.val) * z := by rw [mul_assoc, ← pow_succ', pow_succ, ← mul_assoc]
  have hy'_u_conj : ∀ (u : P) (ε : ZMod 2), u ∉ C → (y * z ^ ε.val) * u * (y * z ^ ε.val)⁻¹ = u * z := by
    intro u ε huC
    have h1 := hy'_conj u ε huC
    have hinv : (y * z ^ ε.val)⁻¹ = y * z ^ ε.val :=
      (eq_inv_of_mul_eq_one_left (by simpa [sq] using hy'_sq ε)).symm
    have h2 : u * (y * z ^ ε.val) = (y * z ^ ε.val) * u * z := by
      calc u * (y * z ^ ε.val) = (u * (y * z ^ ε.val) * u⁻¹) * u := by group
        _ = (y * z ^ ε.val) * z * u := by rw [h1]
        _ = (y * z ^ ε.val) * u * z := by
            rw [mul_assoc, (Subgroup.mem_center_iff.mp hzZ u).symm, ← mul_assoc]
    calc (y * z ^ ε.val) * u * (y * z ^ ε.val)⁻¹
        = (y * z ^ ε.val) * (u * (y * z ^ ε.val)) := by rw [hinv]; group
      _ = (y * z ^ ε.val) * ((y * z ^ ε.val) * u * z) := by rw [h2]
      _ = ((y * z ^ ε.val) ^ 2) * (u * z) := by rw [sq]; group
      _ = u * z := by rw [hy'_sq ε, one_mul]
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
  rw [Nat.card_eq_fintype_card] at hn
  -- Split `P \ C` into `U₁(c)` and `U₂(c)` for `c ∈ Icc 1 n`.
  let U₁c : ℕ → Type _ := fun c =>
    {u : P // u ∉ C ∧ orderOf u = 2 ^ c ∧ u ^ (2 ^ (c - 1)) ≠ z}
  let U₂c : ℕ → Type _ := fun c =>
    {u : P // u ∉ C ∧ orderOf u = 2 ^ c ∧ u ^ (2 ^ (c - 1)) = z}
  have hU₂_one_zero : Nat.card (U₂c 1) = 0 := by
    rw [Nat.card_eq_zero]; left
    refine ⟨fun u => u.2.1 ?_⟩
    have hz_eq : u.1 = z := by simpa using u.2.2.2
    exact hz_eq.symm ▸ hEC hzE
  have hsum_U₁ : ∑ c ∈ Finset.Icc 1 n, Nat.card (U₁c c) = U₁.card := by
    have hmap : ∀ u ∈ U₁, Nat.log 2 (orderOf u) ∈ Finset.Icc 1 n := by
      intro u hu
      rw [Finset.mem_filter] at hu
      have hu1 : u ≠ 1 := fun h => hu.2.1 (h ▸ C.one_mem)
      obtain ⟨c, hc⟩ := IsPGroup.iff_orderOf.mp hP u
      have hc1 : 1 ≤ c := by
        by_contra h0; have hc0 : c = 0 := by omega
        rw [hc0, pow_zero] at hc; exact hu1 (orderOf_eq_one_iff.mp hc)
      have hcn : c ≤ n := by
        have hdvd : orderOf u ∣ Fintype.card P := orderOf_dvd_card
        rw [hc, hn] at hdvd
        exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
      rw [hc, Nat.log_pow (by decide : 1 < 2), Finset.mem_Icc]
      exact ⟨hc1, hcn⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl ?_
    intro c hc
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext u
    simp only [U₁, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨huC, hord, hnotz⟩
      have hlog : Nat.log 2 (orderOf u) = c := by rw [hord, Nat.log_pow (by decide : 1 < 2)]
      exact ⟨⟨huC, hlog ▸ hnotz⟩, hlog⟩
    · rintro ⟨⟨huC, hnotz⟩, hlog⟩
      obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hP u
      rw [hk, Nat.log_pow (by decide : 1 < 2)] at hlog
      have hord : orderOf u = 2 ^ c := hlog ▸ hk
      exact ⟨huC, hord, by rw [← hlog]; simpa [hk, Nat.log_pow (by decide : 1 < 2)] using hnotz⟩
  have hsum_U₁U₂ :
      ∑ c ∈ Finset.Icc 1 n, (Nat.card (U₁c c) + Nat.card (U₂c c)) = Fintype.card C := by
    let S := Finset.univ.filter (fun u : P => u ∉ C)
    have hS_card : S.card = Fintype.card C := by
      have hC_card : (Finset.univ.filter (fun u : P => u ∈ C)).card = Fintype.card C := by
        rw [← Fintype.card_subtype]
      have hadd : (Finset.univ.filter (fun u : P => u ∈ C)).card +
          (Finset.univ.filter (fun u : P => u ∉ C)).card = Fintype.card P := by
        have h := Finset.sum_filter_add_sum_filter_not
          (s := (Finset.univ : Finset P)) (p := fun u : P => u ∈ C) (f := fun _ => (1 : ℕ))
        simpa [Finset.sum_const, smul_eq_mul, Finset.card_univ] using h
      rw [hC_card, hP_eq] at hadd
      change (Finset.univ.filter (fun u : P => u ∉ C)).card = _
      omega
    rw [← hS_card]
    have hmap : ∀ u ∈ S, Nat.log 2 (orderOf u) ∈ Finset.Icc 1 n := by
      intro u hu
      rw [Finset.mem_filter] at hu
      have hu1 : u ≠ 1 := fun h => hu.2 (h ▸ C.one_mem)
      obtain ⟨c, hc⟩ := IsPGroup.iff_orderOf.mp hP u
      have hc1 : 1 ≤ c := by
        by_contra h0; have hc0 : c = 0 := by omega
        rw [hc0, pow_zero] at hc; exact hu1 (orderOf_eq_one_iff.mp hc)
      have hcn : c ≤ n := by
        have hdvd : orderOf u ∣ Fintype.card P := orderOf_dvd_card
        rw [hc, hn] at hdvd
        exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
      rw [hc, Nat.log_pow (by decide : 1 < 2), Finset.mem_Icc]
      exact ⟨hc1, hcn⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl ?_
    intro c hc
    have hfib : (S.filter (fun u => Nat.log 2 (orderOf u) = c)).card =
        (Finset.univ.filter (fun u : P => u ∉ C ∧ orderOf u = 2 ^ c)).card := by
      congr 1; ext u
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨huC, hlog⟩
        obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hP u
        rw [hk, Nat.log_pow (by decide : 1 < 2)] at hlog
        exact ⟨huC, hlog ▸ hk⟩
      · rintro ⟨huC, hord⟩
        exact ⟨huC, by rw [hord, Nat.log_pow (by decide : 1 < 2)]⟩
    rw [hfib, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype]
    have hsplit : ((Finset.univ.filter (fun u : P => u ∉ C ∧ orderOf u = 2 ^ c)).filter
          (fun u : P => u ^ (2 ^ (c - 1)) = z)).card +
        ((Finset.univ.filter (fun u : P => u ∉ C ∧ orderOf u = 2 ^ c)).filter
          (fun u : P => u ^ (2 ^ (c - 1)) ≠ z)).card =
        (Finset.univ.filter (fun u : P => u ∉ C ∧ orderOf u = 2 ^ c)).card := by
      have h := Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ.filter (fun u : P => u ∉ C ∧ orderOf u = 2 ^ c))
        (p := fun u : P => u ^ (2 ^ (c - 1)) = z) (f := fun _ => (1 : ℕ))
      simpa [Finset.sum_const, smul_eq_mul] using h
    rw [← hsplit, add_comm]
    congr 1
    · congr 1; ext u; simp [and_assoc]
    · congr 1; ext u; simp [and_assoc]
  -- Abelian outside-`C` embeddings `B₁` (contributes `≥ U₁.card`).
  have hB1 : U₁.card ≤
      ∑ K ∈ Finset.univ.filter (fun K : Subgroup P => ¬ IsCyclic K ∧ ¬ K ≤ C ∧ IsMulCommutative K),
        Nat.card (MulAut K) := by
    let Hab : ℕ → Type := fun c => Multiplicative (ZMod (2 ^ c)) × Multiplicative (ZMod 2)
    have : ∀ c, NeZero (2 ^ c) := fun c => ⟨pow_ne_zero c (by decide)⟩
    have hsum_le : ∑ c ∈ Finset.Icc 1 n,
        Nat.card {f : Hab c →* P // Function.Injective f ∧ ¬ f.range ≤ C} ≤
        ∑ K ∈ Finset.univ.filter (fun K : Subgroup P => ¬ IsCyclic K ∧ ¬ K ≤ C ∧ IsMulCommutative K),
          Nat.card (MulAut K) := by
      refine sum_subgroup_ge_sum_inj_and (Finset.Icc 1 n) Hab
        (fun K => ¬ IsCyclic K ∧ ¬ K ≤ C ∧ IsMulCommutative K) (fun K => ¬ K ≤ C) ?_ ?_
      · intro c hc K ⟨eK⟩ hKnot
        rw [Finset.mem_Icc] at hc
        exact ⟨fun hcyc => not_isCyclic_zmod_pow_mul_zmod Nat.prime_two hc.1
          ((isCyclic_iff_of_mulEquiv eK).mpr hcyc),
          hKnot, isMulCommutative_of_mulEquiv eK inferInstance⟩
      · intro c₁ _ c₂ _ hne ⟨eIso⟩
        have hcard := Fintype.card_congr eIso.toEquiv
        simp only [Hab, Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, ← pow_succ] at hcard
        have := Nat.pow_right_injective (by decide : 2 ≤ 2) hcard
        exact hne (by omega)
    have hterm : ∀ c ∈ Finset.Icc 1 n,
        Nat.card (U₁c c) ≤
          Nat.card {f : Hab c →* P // Function.Injective f ∧ ¬ f.range ≤ C} := by
      intro c hc
      rw [Finset.mem_Icc] at hc
      let build : U₁c c → {f : Hab c →* P // Function.Injective f ∧ ¬ f.range ≤ C} := fun u =>
        have hdisj : u.1 ^ (2 ^ (c - 1)) ∉ Subgroup.zpowers z := by
          rintro ⟨k, hk⟩
          change z ^ k = u.1 ^ (2 ^ (c - 1)) at hk
          rw [zpow_eq_pow_zmod_val_aux hz2 k] at hk
          rcases zmod_two_eq_zero_or_one (k : ZMod 2) with h0 | h1
          · rw [h0, ZMod.val_zero, pow_zero] at hk
            have hord := orderOf_pow_prime_pred_aux Nat.prime_two hc.1 u.2.2.1
            rw [← hk, orderOf_one] at hord; omega
          · rw [h1, show (1 : ZMod 2).val = 1 from rfl, pow_one] at hk
            exact u.2.2.2 hk.symm
        let fh := mkZModPowMulZModHom Nat.prime_two hc.1 u.1 z u.2.2.1 hz_ord
          (Subgroup.mem_center_iff.mp hzZ u.1) hdisj
        ⟨fh.1, fh.2, fun hle => u.2.1 (hle ⟨(Multiplicative.ofAdd 1, 1),
          mkZModPowMulZModHom_apply_left Nat.prime_two hc.1 u.1 z u.2.2.1 hz_ord _ hdisj⟩)⟩
      have hbuild_inj : Function.Injective build := by
        intro u₁ u₂ h
        apply Subtype.ext
        have h1 := congrArg (fun x => x.1 (Multiplicative.ofAdd 1, 1)) h
        dsimp only [build] at h1
        rw [mkZModPowMulZModHom_apply_left, mkZModPowMulZModHom_apply_left] at h1
        exact h1
      have : Finite (Hab c →* P) :=
        Finite.of_injective (fun f => (f : Hab c → P)) DFunLike.coe_injective
      exact Nat.card_le_card_of_injective build hbuild_inj
    rw [← hsum_U₁]
    exact (Finset.sum_le_sum hterm).trans hsum_le
  -- Nonabelian outside-`C` embeddings `B₂ ∪ B₃` (contributes `≥ 2 * |C| = |P|`).
  have hB23 : Fintype.card P ≤
      ∑ K ∈ Finset.univ.filter (fun K : Subgroup P => ¬ IsCyclic K ∧ ¬ K ≤ C ∧ ¬ IsMulCommutative K),
        Nat.card (MulAut K) := by
    let Fam : (Unit ⊕ Bool) × ℕ → Type := fun
      | (Sum.inl (), _) => DihedralGroup 4
      | (Sum.inr false, c) => KleinSemidirectTwoPow c
      | (Sum.inr true, c) => ModularPGroup 2 (c + 1)
    let : ∀ q : (Unit ⊕ Bool) × ℕ, Group (Fam q) := fun
      | (Sum.inl (), _) => inferInstance
      | (Sum.inr false, _) => inferInstance
      | (Sum.inr true, _) => inferInstance
    let : ∀ q : (Unit ⊕ Bool) × ℕ, Fintype (Fam q) := fun
      | (Sum.inl (), _) => inferInstance
      | (Sum.inr false, _) => inferInstance
      | (Sum.inr true, _) => inferInstance
    let s0 : Finset ((Unit ⊕ Bool) × ℕ) := {(Sum.inl (), 0)}
    let s1 : Finset ((Unit ⊕ Bool) × ℕ) := (Finset.Icc 2 n).image (fun c => (Sum.inr false, c))
    let s2 : Finset ((Unit ⊕ Bool) × ℕ) := (Finset.Icc 3 n).image (fun c => (Sum.inr true, c))
    have hd01 : Disjoint s0 s1 := by
      rw [Finset.disjoint_left]; intro x hx0 hx1
      rw [Finset.mem_singleton] at hx0; rw [Finset.mem_image] at hx1
      obtain ⟨_, _, h⟩ := hx1; subst hx0; cases h
    have hd02 : Disjoint s0 s2 := by
      rw [Finset.disjoint_left]; intro x hx0 hx2
      rw [Finset.mem_singleton] at hx0; rw [Finset.mem_image] at hx2
      obtain ⟨_, _, h⟩ := hx2; subst hx0; cases h
    have hd12 : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_image] at hx1 hx2
      obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h⟩ := hx2; cases h
    have hsum_le : ∑ q ∈ s0 ∪ (s1 ∪ s2),
        Nat.card {f : Fam q →* P // Function.Injective f ∧ ¬ f.range ≤ C} ≤
        ∑ K ∈ Finset.univ.filter (fun K : Subgroup P => ¬ IsCyclic K ∧ ¬ K ≤ C ∧ ¬ IsMulCommutative K),
          Nat.card (MulAut K) := by
      refine sum_subgroup_ge_sum_inj_and (s0 ∪ (s1 ∪ s2)) Fam
        (fun K => ¬ IsCyclic K ∧ ¬ K ≤ C ∧ ¬ IsMulCommutative K) (fun K => ¬ K ≤ C) ?_ ?_
      · intro ⟨t, c⟩ hmem K ⟨eK⟩ hKnot
        have hnotcomm : ¬ IsMulCommutative (Fam (t, c)) := by
          rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_image] at hmem
          rcases hmem with h0 | ⟨c', hc', hEq⟩ | ⟨c', hc', hEq⟩
          · cases h0
            intro hcomm
            have h := hcomm.is_comm.comm (DihedralGroup.r 1 : DihedralGroup 4) (DihedralGroup.sr 0)
            exact absurd h (by decide)
          · cases hEq; rw [Finset.mem_Icc] at hc'
            exact not_commutative_kleinSemidirectTwoPow (by omega)
          · cases hEq; rw [Finset.mem_Icc] at hc'
            exact not_commutative_modularPGroup Nat.prime_two (by omega)
        have hKnc : ¬ IsMulCommutative K := fun hc =>
          hnotcomm (isMulCommutative_of_mulEquiv eK.symm hc)
        exact ⟨fun hcyc => hKnc inferInstance, hKnot, hKnc⟩
      · intro ⟨t₁, c₁⟩ h₁ ⟨t₂, c₂⟩ h₂ hne ⟨eIso⟩
        have hinfo : ∀ t c, (t, c) ∈ s0 ∪ (s1 ∪ s2) →
            (t = Sum.inl () ∧ c = 0) ∨ (t = Sum.inr false ∧ 2 ≤ c) ∨ (t = Sum.inr true ∧ 3 ≤ c) := by
          intro t c hm
          rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_image] at hm
          rcases hm with h0 | ⟨c', hc', hEq⟩ | ⟨c', hc', hEq⟩
          · cases h0; exact Or.inl ⟨rfl, rfl⟩
          · cases hEq; rw [Finset.mem_Icc] at hc'; exact Or.inr (Or.inl ⟨rfl, hc'.1⟩)
          · cases hEq; rw [Finset.mem_Icc] at hc'; exact Or.inr (Or.inr ⟨rfl, hc'.1⟩)
        have hcard := Fintype.card_congr eIso.toEquiv
        rcases hinfo t₁ c₁ h₁ with ⟨rfl, rfl⟩ | ⟨rfl, hc1⟩ | ⟨rfl, hc1⟩ <;>
        rcases hinfo t₂ c₂ h₂ with ⟨rfl, rfl⟩ | ⟨rfl, hc2⟩ | ⟨rfl, hc2⟩
        · exact hne rfl
        · dsimp only [Fam] at hcard
          rw [DihedralGroup.card, card_kleinSemidirectTwoPow] at hcard
          have : 16 ≤ 2 ^ (c₂ + 2) := by
            calc 16 = 2 ^ 4 := by norm_num
              _ ≤ 2 ^ (c₂ + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        · dsimp only [Fam] at hcard
          rw [DihedralGroup.card, card_modularPGroup (by omega : 1 ≤ c₂ + 1)] at hcard
          have : 16 ≤ 2 ^ (c₂ + 1) := by
            calc 16 = 2 ^ 4 := by norm_num
              _ ≤ 2 ^ (c₂ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        · dsimp only [Fam] at hcard
          rw [DihedralGroup.card, card_kleinSemidirectTwoPow] at hcard
          have : 16 ≤ 2 ^ (c₁ + 2) := by
            calc 16 = 2 ^ 4 := by norm_num
              _ ≤ 2 ^ (c₁ + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        · dsimp only [Fam] at hcard
          rw [card_kleinSemidirectTwoPow, card_kleinSemidirectTwoPow] at hcard
          have := Nat.pow_right_injective (by decide : 2 ≤ 2) hcard
          exact hne (by congr 1; omega)
        · exact not_iso_kleinSemidirect_modularTwo hc1 hc2 ⟨eIso⟩
        · dsimp only [Fam] at hcard
          rw [DihedralGroup.card, card_modularPGroup (by omega : 1 ≤ c₁ + 1)] at hcard
          have : 16 ≤ 2 ^ (c₁ + 1) := by
            calc 16 = 2 ^ 4 := by norm_num
              _ ≤ 2 ^ (c₁ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        · exact not_iso_kleinSemidirect_modularTwo hc2 hc1 ⟨eIso.symm⟩
        · dsimp only [Fam] at hcard
          rw [card_modularPGroup (by omega : 1 ≤ c₁ + 1),
            card_modularPGroup (by omega : 1 ≤ c₂ + 1)] at hcard
          have := Nat.pow_right_injective (by decide : 2 ≤ 2) hcard
          exact hne (by congr 1; omega)
    -- Bound the `D_8` term: `2 * |U₁(1)| + 2 * |U₂(2)| ≤ |Inj_out(D_8, P)|`.
    have hD8_ge : 2 * Nat.card (U₁c 1) + 2 * Nat.card (U₂c 2) ≤
        Nat.card {f : DihedralGroup 4 →* P // Function.Injective f ∧ ¬ f.range ≤ C} := by
      let Dom := (U₁c 1 × ZMod 2) ⊕ (U₂c 2 × ZMod 2)
      let build : Dom → {f : DihedralGroup 4 →* P // Function.Injective f ∧ ¬ f.range ≤ C} := fun
        | Sum.inl ⟨u, ε⟩ =>
          let y' := y * z ^ ε.val
          have hu2 : u.1 ^ 2 = 1 := by have h := pow_orderOf_eq_one u.1; simpa [u.2.2.1] using h
          have huy'_sq : (u.1 * y') ^ 2 = z := by
            calc (u.1 * y') ^ 2 = (u.1 * y' * u.1⁻¹) * u.1 ^ 2 * y' := by simp only [sq]; group
              _ = y' * z * 1 * y' := by rw [hy'_conj u.1 ε u.2.1, hu2]
              _ = (y' ^ 2) * z := by
                  rw [mul_one, sq, mul_assoc, (Subgroup.mem_center_iff.mp hzZ y').symm, ← mul_assoc]
              _ = z := by rw [hy'_sq ε, one_mul]
          have hr_ord : orderOf (u.1 * y') = 4 := by
            rw [orderOf_eq_iff (by decide : 0 < 4)]
            refine ⟨by change (u.1 * y') ^ (2 * 2) = 1; rw [pow_mul, huy'_sq, hz2], ?_⟩
            intro k hk4 hk0 hpow
            interval_cases k
            · rw [pow_one] at hpow
              have huC : u.1 ∈ C := by
                have hy'C : y' ∈ C := hEC (E.mul_mem hyE (E.pow_mem hzE _))
                have hu_eq : u.1 = y'⁻¹ := eq_inv_of_mul_eq_one_left hpow
                exact hu_eq ▸ C.inv_mem hy'C
              exact u.2.1 huC
            · exact hz1 (huy'_sq.symm.trans hpow)
            · have : (u.1 * y') ^ 1 = 1 := by
                have h4' : (u.1 * y') ^ 4 = 1 := by
                  change (u.1 * y') ^ (2 * 2) = 1; rw [pow_mul, huy'_sq, hz2]
                calc (u.1 * y') ^ 1 = ((u.1 * y') ^ 3)⁻¹ * (u.1 * y') ^ 4 := by group
                  _ = 1 := by rw [hpow, h4', inv_one, one_mul]
              rw [pow_one] at this
              have hy'C : y' ∈ C := hEC (E.mul_mem hyE (E.pow_mem hzE _))
              exact u.2.1 ((eq_inv_of_mul_eq_one_left this) ▸ C.inv_mem hy'C)
          have hconj_r : u.1 * (u.1 * y') * u.1⁻¹ = (u.1 * y')⁻¹ := by
            apply eq_inv_of_mul_eq_one_left
            calc (u.1 * (u.1 * y') * u.1⁻¹) * (u.1 * y')
                = u.1 ^ 2 * (y' * y') := by rw [sq]; group
              _ = 1 := by rw [hu2, ← sq, hy'_sq ε, one_mul]
          have hs_not : u.1 ∉ Subgroup.zpowers (u.1 * y') := by
            rintro ⟨k, hk⟩
            change (u.1 * y') ^ k = u.1 at hk
            have hr4 : (u.1 * y') ^ 4 = 1 := by
              change (u.1 * y') ^ (2 * 2) = 1; rw [pow_mul, huy'_sq, hz2]
            rw [zpow_eq_pow_zmod_val_aux hr4 k] at hk
            have hlt := (k : ZMod 4).val_lt
            interval_cases (k : ZMod 4).val
            · rw [pow_zero] at hk; exact u.2.1 (hk ▸ C.one_mem)
            · rw [pow_one] at hk
              have hy'1 : y' = 1 := mul_left_cancel (hk.trans (mul_one u.1).symm)
              exact hy_not_z' ε (by change y' ∈ _; rw [hy'1]; exact (Subgroup.zpowers z).one_mem)
            · rw [huy'_sq] at hk; exact u.2.1 (hk ▸ hEC hzE)
            · have h3 : (u.1 * y') ^ 3 = u.1 * (y' * z) := by
                calc (u.1 * y') ^ 3 = (u.1 * y') * (u.1 * y') ^ 2 := by group
                  _ = u.1 * (y' * z) := by rw [huy'_sq]; group
              rw [h3] at hk
              have hy'z : y' * z = 1 := mul_left_cancel (hk.trans (mul_one u.1).symm)
              have hy'eq : y' = z := by
                calc y' = (y' * z) * z := by rw [mul_assoc, ← sq, hz2, mul_one]
                  _ = z := by rw [hy'z, one_mul]
              exact hy_not_z' ε (by change y' ∈ _; rw [hy'eq]; exact Subgroup.mem_zpowers z)
          let fh := mkDihedralEightHom (u.1 * y') u.1 hr_ord hu2 hconj_r hs_not
          ⟨fh.1, fh.2, fun hle => u.2.1 (hle ⟨DihedralGroup.sr 0,
            mkDihedralEightHom_apply_sr (u.1 * y') u.1 hr_ord hu2 hconj_r hs_not⟩)⟩
        | Sum.inr ⟨u, ε⟩ =>
          let y' := y * z ^ ε.val
          have hu2_z : u.1 ^ 2 = z := by simpa using u.2.2.2
          have hu4 : u.1 ^ 4 = 1 := by have h := pow_orderOf_eq_one u.1; simpa [u.2.2.1] using h
          have hconj_r : y' * u.1 * y'⁻¹ = u.1⁻¹ := by
            rw [hy'_u_conj u.1 ε u.2.1]
            apply eq_inv_of_mul_eq_one_left
            calc u.1 * z * u.1 = u.1 * u.1 ^ 2 * u.1 := by rw [hu2_z]
              _ = u.1 ^ 4 := by group
              _ = 1 := hu4
          have hs_not : y' ∉ Subgroup.zpowers u.1 := by
            rintro ⟨k, hk⟩
            change u.1 ^ k = y' at hk
            rw [zpow_eq_pow_zmod_val_aux hu4 k] at hk
            have hlt := (k : ZMod 4).val_lt
            interval_cases (k : ZMod 4).val
            · rw [pow_zero] at hk
              exact hy_not_z' ε (by change y' ∈ _; rw [← hk]; exact (Subgroup.zpowers z).one_mem)
            · rw [pow_one] at hk; exact u.2.1 (hk ▸ hEC (E.mul_mem hyE (E.pow_mem hzE _)))
            · rw [hu2_z] at hk
              exact hy_not_z' ε (by change y' ∈ _; rw [← hk]; exact Subgroup.mem_zpowers z)
            · have hu3 : u.1 ^ 3 = u.1 * z := by
                calc u.1 ^ 3 = u.1 * u.1 ^ 2 := by group
                  _ = u.1 * z := by rw [hu2_z]
              rw [hu3] at hk
              have huC : u.1 ∈ C := by
                have hy'C : y' ∈ C := hEC (E.mul_mem hyE (E.pow_mem hzE _))
                have hu_eq : u.1 = y' * z := by
                  calc u.1 = (u.1 * z) * z := by rw [mul_assoc, ← sq, hz2, mul_one]
                    _ = y' * z := by rw [hk]
                exact hu_eq ▸ C.mul_mem hy'C (hEC hzE)
              exact u.2.1 huC
          let fh := mkDihedralEightHom u.1 y' u.2.2.1 (hy'_sq ε) hconj_r hs_not
          ⟨fh.1, fh.2, fun hle => u.2.1 (hle ⟨DihedralGroup.r 1,
            mkDihedralEightHom_apply_r u.1 y' u.2.2.1 (hy'_sq ε) hconj_r hs_not⟩)⟩
      have hbuild_inj : Function.Injective build := by
        intro x₁ x₂ h
        have hsr := congrArg (fun f => f.1 (DihedralGroup.sr 0)) h
        have hr := congrArg (fun f => f.1 (DihedralGroup.r 1)) h
        cases x₁ with
        | inl p₁ =>
          cases x₂ with
          | inl p₂ =>
            simp only [build, mkDihedralEightHom_apply_sr, mkDihedralEightHom_apply_r] at hsr hr
            have hu : p₁.1 = p₂.1 := Subtype.ext hsr
            have hy'eq : y * z ^ p₁.2.val = y * z ^ p₂.2.val := by
              rw [hsr] at hr; exact mul_left_cancel hr
            have hε : p₁.2 = p₂.2 := zmod_eq_of_pow_eq hz_ord (mul_left_cancel hy'eq)
            exact congrArg Sum.inl (Prod.ext hu hε)
          | inr p₂ =>
            exfalso
            simp only [build, mkDihedralEightHom_apply_sr] at hsr
            exact p₁.1.2.1 (hsr ▸ hEC (E.mul_mem hyE (E.pow_mem hzE _)))
        | inr p₁ =>
          cases x₂ with
          | inl p₂ =>
            exfalso
            simp only [build, mkDihedralEightHom_apply_sr] at hsr
            exact p₂.1.2.1 (hsr.symm ▸ hEC (E.mul_mem hyE (E.pow_mem hzE _)))
          | inr p₂ =>
            simp only [build, mkDihedralEightHom_apply_sr, mkDihedralEightHom_apply_r] at hsr hr
            have hu : p₁.1 = p₂.1 := Subtype.ext hr
            have hε : p₁.2 = p₂.2 := zmod_eq_of_pow_eq hz_ord (mul_left_cancel hsr)
            exact congrArg Sum.inr (Prod.ext hu hε)
      have : Finite (DihedralGroup 4 →* P) :=
        Finite.of_injective (fun f => (f : DihedralGroup 4 → P)) DFunLike.coe_injective
      have hle := Nat.card_le_card_of_injective build hbuild_inj
      have hdom : Nat.card Dom = 2 * Nat.card (U₁c 1) + 2 * Nat.card (U₂c 2) := by
        dsimp only [Dom]
        rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod 2),
          ZMod.card]
        ring
      rwa [hdom] at hle
    -- Bound the `T_{2^(c+2)}` terms (`2 ≤ c ≤ n`): `2 * |U₁(c)| ≤ |Inj_out(T_{2^(c+2)}, P)|`.
    have hT_ge : ∀ c ∈ Finset.Icc 2 n,
        2 * Nat.card (U₁c c) ≤
          Nat.card {f : KleinSemidirectTwoPow c →* P // Function.Injective f ∧ ¬ f.range ≤ C} := by
      intro c hc
      rw [Finset.mem_Icc] at hc
      let build : U₁c c × ZMod 2 →
          {f : KleinSemidirectTwoPow c →* P // Function.Injective f ∧ ¬ f.range ≤ C} := fun ⟨u, ε⟩ =>
        let y' := y * z ^ ε.val
        let fh := mkKleinSemidirectTwoPowHom hc.1 u.1 y' z u.2.2.1 (hy'_sq ε) hz2 hz1
          (Subgroup.mem_center_iff.mp hzZ u.1) (Subgroup.mem_center_iff.mp hzZ y')
          (hy'_conj u.1 ε u.2.1) u.2.2.2
        ⟨fh.1, fh.2, fun hle => u.2.1 (hle ⟨⟨1, 0, 0⟩,
          mkKleinSemidirectTwoPowHom_apply_fst hc.1 u.1 y' z u.2.2.1 (hy'_sq ε) hz2 hz1 _ _ _ u.2.2.2⟩)⟩
      have hbuild_inj : Function.Injective build := by
        rintro ⟨u₁, ε₁⟩ ⟨u₂, ε₂⟩ h
        have h1 := congrArg (fun f => f.1 ⟨1, 0, 0⟩) h
        have h2 := congrArg (fun f => f.1 ⟨0, 1, 0⟩) h
        simp only [build, mkKleinSemidirectTwoPowHom_apply_fst,
          mkKleinSemidirectTwoPowHom_apply_snd] at h1 h2
        exact Prod.ext (Subtype.ext h1) (zmod_eq_of_pow_eq hz_ord (mul_left_cancel h2))
      have : Finite (KleinSemidirectTwoPow c →* P) :=
        Finite.of_injective (fun f => (f : KleinSemidirectTwoPow c → P)) DFunLike.coe_injective
      have hle := Nat.card_le_card_of_injective build hbuild_inj
      have hdom : Nat.card (U₁c c × ZMod 2) = 2 * Nat.card (U₁c c) := by
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card]; ring
      rwa [hdom] at hle
    -- Bound the `M_{2^(c+1)}` terms (`3 ≤ c ≤ n`): `2 * |U₂(c)| ≤ |Inj_out(M_{2^(c+1)}, P)|`.
    have hM_ge : ∀ c ∈ Finset.Icc 3 n,
        2 * Nat.card (U₂c c) ≤
          Nat.card {f : ModularPGroup 2 (c + 1) →* P // Function.Injective f ∧ ¬ f.range ≤ C} := by
      intro c hc
      rw [Finset.mem_Icc] at hc
      let build : U₂c c × ZMod 2 →
          {f : ModularPGroup 2 (c + 1) →* P // Function.Injective f ∧ ¬ f.range ≤ C} := fun ⟨u, ε⟩ =>
        let y' := y * z ^ ε.val
        have hconj_m : y' * u.1 * y'⁻¹ = u.1 * u.1 ^ (2 ^ (c - 1)) := by
          rw [hy'_u_conj u.1 ε u.2.1, u.2.2.2]
        let fh := mkModularPGroupHom Nat.prime_two (by omega : 2 ≤ c) u.1 y' u.2.2.1 (hy'_sq ε) hconj_m
        ⟨fh.1, fh.2, fun hle => u.2.1 (hle ⟨⟨1, 0⟩,
          mkModularPGroupHom_apply_fst Nat.prime_two (by omega) u.1 y' u.2.2.1 (hy'_sq ε) hconj_m⟩)⟩
      have hbuild_inj : Function.Injective build := by
        rintro ⟨u₁, ε₁⟩ ⟨u₂, ε₂⟩ h
        have h1 := congrArg (fun f => f.1 ⟨1, 0⟩) h
        have h2 := congrArg (fun f => f.1 ⟨0, 1⟩) h
        simp only [build, mkModularPGroupHom_apply_fst, mkModularPGroupHom_apply_snd] at h1 h2
        exact Prod.ext (Subtype.ext h1) (zmod_eq_of_pow_eq hz_ord (mul_left_cancel h2))
      have : Finite (ModularPGroup 2 (c + 1) →* P) :=
        Finite.of_injective (fun f => (f : ModularPGroup 2 (c + 1) → P)) DFunLike.coe_injective
      have hle := Nat.card_le_card_of_injective build hbuild_inj
      have hdom : Nat.card (U₂c c × ZMod 2) = 2 * Nat.card (U₂c c) := by
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card]; ring
      rwa [hdom] at hle
    -- Combine `s0 ∪ (s1 ∪ s2)` sums to get `2 * |C| = |P|`.
    rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd01, hd02⟩),
      Finset.sum_union hd12, Finset.sum_singleton,
      Finset.sum_image (by intro x _ y _ h; cases h; rfl),
      Finset.sum_image (by intro x _ y _ h; cases h; rfl)] at hsum_le
    have hEcard : Nat.card E = 4 := by
      rw [Nat.card_congr eE.toEquiv, Nat.card_eq_fintype_card]; decide
    have hn3 : 3 ≤ n := by
      have h8 : 8 ≤ 2 ^ n := by
        rw [← hn, hP_eq]
        have h4 : 4 ≤ Fintype.card C := by
          rw [← Nat.card_eq_fintype_card, ← hEcard]; exact Subgroup.card_le_of_le hEC
        omega
      have : 2 ^ 3 ≤ 2 ^ n := by simpa using h8
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this
    have hsum1 : 2 * Nat.card (U₁c 1) + ∑ c ∈ Finset.Icc 2 n, 2 * Nat.card (U₁c c) =
        ∑ c ∈ Finset.Icc 1 n, 2 * Nat.card (U₁c c) := by
      have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
    have hsum2 : 2 * Nat.card (U₂c 2) + ∑ c ∈ Finset.Icc 3 n, 2 * Nat.card (U₂c c) =
        ∑ c ∈ Finset.Icc 1 n, 2 * Nat.card (U₂c c) := by
      have hIcc : Finset.Icc 1 n = insert 1 (insert 2 (Finset.Icc 3 n)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hU₂_one_zero,
        mul_zero, zero_add]
    have hcomb : Fintype.card P =
        (2 * Nat.card (U₁c 1) + 2 * Nat.card (U₂c 2)) +
        ((∑ c ∈ Finset.Icc 2 n, 2 * Nat.card (U₁c c)) +
         (∑ c ∈ Finset.Icc 3 n, 2 * Nat.card (U₂c c))) := by
      have h1 : (2 * Nat.card (U₁c 1) + 2 * Nat.card (U₂c 2)) +
          ((∑ c ∈ Finset.Icc 2 n, 2 * Nat.card (U₁c c)) +
           (∑ c ∈ Finset.Icc 3 n, 2 * Nat.card (U₂c c))) =
          (∑ c ∈ Finset.Icc 1 n, 2 * Nat.card (U₁c c)) +
          (∑ c ∈ Finset.Icc 1 n, 2 * Nat.card (U₂c c)) := by linarith
      rw [h1, ← Finset.sum_add_distrib]
      simp_rw [← mul_add]
      rw [← Finset.mul_sum, hsum_U₁U₂, hP_eq]
    rw [hcomb]
    refine (Nat.add_le_add hD8_ge (Nat.add_le_add (Finset.sum_le_sum hT_ge)
      (Finset.sum_le_sum hM_ge))).trans ?_
    exact hsum_le
  -- Split outside-`C` sum into abelian (`B₁`) and nonabelian (`B₂ ∪ B₃`).
  have hout_split :
      (∑ K ∈ Finset.univ.filter (fun K : Subgroup P => ¬ IsCyclic K ∧ ¬ K ≤ C ∧ IsMulCommutative K),
        Nat.card (MulAut K)) +
      (∑ K ∈ Finset.univ.filter (fun K : Subgroup P => ¬ IsCyclic K ∧ ¬ K ≤ C ∧ ¬ IsMulCommutative K),
        Nat.card (MulAut K)) =
      ∑ K ∈ Finset.univ.filter (fun K : Subgroup P => ¬ IsCyclic K ∧ ¬ K ≤ C),
        Nat.card (MulAut K) := by
    have h := Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ.filter (fun K : Subgroup P => ¬ IsCyclic K ∧ ¬ K ≤ C))
      (p := fun K : Subgroup P => IsMulCommutative K) (f := fun K => Nat.card (MulAut K))
    rw [← h]
    congr 1
    · refine Finset.sum_congr ?_ (fun _ _ => rfl); ext K; simp [and_assoc]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl); ext K; simp [and_assoc]
  -- Split inside-`C` sum into abelian (`≥ 2(|C| - 1) = |P| - 2`) and nonabelian.
  have hC_split :
      (∑ K ∈ Finset.univ.filter (fun K : Subgroup C => ¬ IsCyclic K ∧ IsMulCommutative K),
        Nat.card (MulAut K)) +
      (∑ K ∈ Finset.univ.filter (fun K : Subgroup C => ¬ IsCyclic K ∧ ¬ IsMulCommutative K),
        Nat.card (MulAut K)) = noncyclicGaussSum C := by
    unfold noncyclicGaussSum
    have h := Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ.filter (fun K : Subgroup C => ¬ IsCyclic K))
      (p := fun K : Subgroup C => IsMulCommutative K) (f := fun K => Nat.card (MulAut K))
    rw [← h]
    congr 1
    · refine Finset.sum_congr ?_ (fun _ _ => rfl); ext K; simp
    · refine Finset.sum_congr ?_ (fun _ _ => rfl); ext K; simp
  have hC_ab : Fintype.card P - 2 ≤
      ∑ K ∈ Finset.univ.filter (fun K : Subgroup C => ¬ IsCyclic K ∧ IsMulCommutative K),
        Nat.card (MulAut K) := by
    let EC : Subgroup C := E.subgroupOf C
    have hEC_cent : EC ≤ Subgroup.center C := by
      rintro ⟨x, hxC⟩ hxEC
      rw [Subgroup.mem_center_iff]
      rintro ⟨c, hcC⟩
      exact Subtype.ext (hcC x hxEC).symm
    have h := noncyclic_abelian_sum_ge_of_central_rank_two Nat.prime_two (hP.to_subgroup C)
      EC hEC_cent ⟨eE.symm.trans (Subgroup.subgroupOfEquivOfLe hEC).symm⟩
    have h2 : (2 ^ 2 - 2) * (Fintype.card C - 1) = Fintype.card P - 2 := by
      rw [hP_eq]; omega
    rwa [h2] at h
  rw [noncyclicGaussSum_eq_subgroup_add_not_le C]
  constructor
  · have : Fintype.card P ≤
        ∑ K ∈ Finset.univ.filter (fun K : Subgroup P => ¬ IsCyclic K ∧ ¬ K ≤ C),
          Nat.card (MulAut K) := by omega
    omega
  · omega

/-- Exceptional subcase bound (`|P| ≥ 32`, every `u ∉ C` has `orderOf u = 8` and `u^4 = z`):
`M_{16}` embeddings outside `C` have order `16 < |P|`, so adding `|Aut(P)| ≥ 4` gives
`2 * |P| + 2 ≤ noncyclicGaussSum P`. -/
private theorem cyclic_center_normal_kleinFour_orderEight_bound {P : Type*} [Group P] [Fintype P]
    (hP : IsPGroup 2 P) (hnc_comm : ¬ IsMulCommutative P)
    (E : Subgroup P)
    (hE : Nonempty (E ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))
    (hidx2 : (Subgroup.centralizer (E : Set P)).index = 2)
    (hP32 : 32 ≤ Fintype.card P)
    (z y : P) (hzZ : z ∈ Subgroup.center P)
    (hz_ord : orderOf z = 2) (hy2 : y ^ 2 = 1)
    (huy : ∀ u : P, u ∉ Subgroup.centralizer (E : Set P) → u * y * u⁻¹ = y * z)
    (hall8 : ∀ u : P, u ∉ Subgroup.centralizer (E : Set P) → orderOf u = 8 ∧ u ^ 4 = z) :
    2 * Fintype.card P + 2 ≤ noncyclicGaussSum P := by
  classical
  obtain ⟨eE⟩ := hE
  let C := Subgroup.centralizer (E : Set P)
  have hEcomm : IsMulCommutative E := isMulCommutative_of_mulEquiv eE.symm inferInstance
  have hEC : E ≤ C := fun x hx w hw => congrArg Subtype.val (hEcomm.is_comm.comm ⟨w, hw⟩ ⟨x, hx⟩)
  have hP_eq : Fintype.card P = 2 * Fintype.card C := by
    rw [← Nat.card_eq_fintype_card (α := P), ← Nat.card_eq_fintype_card (α := C),
      ← hidx2, mul_comm, Subgroup.card_mul_index C]
  have hz2 : z ^ 2 = 1 := by have h := pow_orderOf_eq_one z; rwa [hz_ord] at h
  have hyz : y * z = z * y := Subgroup.mem_center_iff.mp hzZ y
  have hy'_sq : ∀ ε : ZMod 2, (y * z ^ ε.val) ^ 2 = 1 := fun ε => by
    rw [Commute.mul_pow (Commute.pow_right hyz ε.val) 2, hy2, one_mul,
      ← pow_mul, mul_comm ε.val 2, pow_mul, hz2, one_pow]
  have hy'_u_conj : ∀ (u : P) (ε : ZMod 2), u ∉ C → (y * z ^ ε.val) * u * (y * z ^ ε.val)⁻¹ = u * z := by
    intro u ε huC
    have hzu := (Commute.pow_right (Subgroup.mem_center_iff.mp hzZ u) ε.val).eq
    have h1 : u * (y * z ^ ε.val) * u⁻¹ = (y * z ^ ε.val) * z := by
      calc u * (y * z ^ ε.val) * u⁻¹ = (u * y * u⁻¹) * (u * z ^ ε.val * u⁻¹) := by group
        _ = (y * z) * z ^ ε.val := by rw [huy u huC, hzu, mul_inv_cancel_right]
        _ = (y * z ^ ε.val) * z := by rw [mul_assoc, ← pow_succ', pow_succ, ← mul_assoc]
    have hinv : (y * z ^ ε.val)⁻¹ = y * z ^ ε.val :=
      (eq_inv_of_mul_eq_one_left (by simpa [sq] using hy'_sq ε)).symm
    have h2 : u * (y * z ^ ε.val) = (y * z ^ ε.val) * u * z := by
      calc u * (y * z ^ ε.val) = (u * (y * z ^ ε.val) * u⁻¹) * u := by group
        _ = (y * z ^ ε.val) * z * u := by rw [h1]
        _ = (y * z ^ ε.val) * u * z := by
            rw [mul_assoc, (Subgroup.mem_center_iff.mp hzZ u).symm, ← mul_assoc]
    calc (y * z ^ ε.val) * u * (y * z ^ ε.val)⁻¹
        = (y * z ^ ε.val) * (u * (y * z ^ ε.val)) := by rw [hinv]; group
      _ = (y * z ^ ε.val) * ((y * z ^ ε.val) * u * z) := by rw [h2]
      _ = ((y * z ^ ε.val) ^ 2) * (u * z) := by rw [sq]; group
      _ = u * z := by rw [hy'_sq ε, one_mul]
  -- Inside `C`: `|P| - 2 ≤ noncyclicGaussSum C`.
  have hC_nc : Fintype.card P - 2 ≤ noncyclicGaussSum C := by
    let EC : Subgroup C := E.subgroupOf C
    have hEC_cent : EC ≤ Subgroup.center C := by
      rintro ⟨x, hxC⟩ hxEC
      rw [Subgroup.mem_center_iff]
      rintro ⟨c, hcC⟩
      exact Subtype.ext (hcC x hxEC).symm
    have h := noncyclicGaussSum_ge_of_central_rank_two Nat.prime_two (hP.to_subgroup C)
      EC hEC_cent ⟨eE.symm.trans (Subgroup.subgroupOfEquivOfLe hEC).symm⟩
    have h2 : (2 ^ 2 - 2) * (Fintype.card C - 1) = Fintype.card P - 2 := by rw [hP_eq]; omega
    rwa [h2] at h
  -- Outside `C`: `M_{16}` (`order 16 < |P|`) contributes `≥ 2 * |P \ C| = |P|`, and `⊤` contributes `≥ 4`.
  have hM16_ge : Fintype.card P ≤
      ∑ K ∈ Finset.univ.filter (fun K : Subgroup P => ¬ IsCyclic K ∧ ¬ K ≤ C ∧ K ≠ ⊤),
        Nat.card (MulAut K) := by
    have hsub := sum_subgroup_ge_sum_inj_and ({()} : Finset Unit) (fun _ => ModularPGroup 2 4)
      (fun K : Subgroup P => ¬ IsCyclic K ∧ ¬ K ≤ C ∧ K ≠ ⊤) (fun K : Subgroup P => ¬ K ≤ C)
      (fun _ _ K ⟨eK⟩ hKnot => by
        refine ⟨fun hcyc => not_commutative_modularPGroup Nat.prime_two (by decide)
          (isMulCommutative_of_mulEquiv eK.symm inferInstance), hKnot, fun htop => ?_⟩
        have hcard := Fintype.card_congr (eK.trans ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv)).toEquiv
        rw [card_modularPGroup (by decide : 1 ≤ 4)] at hcard
        omega)
      (fun i _ j _ hij => absurd (Subsingleton.elim i j) hij)
    simp only [Finset.sum_singleton] at hsub
    let build : {u : P // u ∉ C} × ZMod 2 →
        {f : ModularPGroup 2 4 →* P // Function.Injective f ∧ ¬ f.range ≤ C} := fun ⟨u, ε⟩ =>
      let y' := y * z ^ ε.val
      have hu8 := hall8 u.1 u.2
      have hconj_m : y' * u.1 * y'⁻¹ = u.1 * u.1 ^ (2 ^ (3 - 1)) := by
        rw [hy'_u_conj u.1 ε u.2, show 2 ^ (3 - 1) = 4 by norm_num, hu8.2]
      let fh := mkModularPGroupHom Nat.prime_two (c := 3) (by decide) u.1 y' hu8.1 (hy'_sq ε) hconj_m
      ⟨fh.1, fh.2, fun hle => u.2 (hle ⟨⟨1, 0⟩,
        mkModularPGroupHom_apply_fst Nat.prime_two (by decide) u.1 y' hu8.1 (hy'_sq ε) hconj_m⟩)⟩
    have hbuild_inj : Function.Injective build := by
      rintro ⟨u₁, ε₁⟩ ⟨u₂, ε₂⟩ h
      have h1 := congrArg (fun f => f.1 ⟨1, 0⟩) h
      have h2 := congrArg (fun f => f.1 ⟨0, 1⟩) h
      simp only [build, mkModularPGroupHom_apply_fst, mkModularPGroupHom_apply_snd] at h1 h2
      exact Prod.ext (Subtype.ext h1) (zmod_eq_of_pow_eq hz_ord (mul_left_cancel h2))
    have : Finite (ModularPGroup 2 4 →* P) :=
      Finite.of_injective (fun f => (f : ModularPGroup 2 4 → P)) DFunLike.coe_injective
    have hle := Nat.card_le_card_of_injective build hbuild_inj
    have hdom : Nat.card ({u : P // u ∉ C} × ZMod 2) = Fintype.card P := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hC_card : (Finset.univ.filter (fun u : P => u ∈ C)).card = Fintype.card C := by
        rw [← Fintype.card_subtype]
      have hadd : (Finset.univ.filter (fun u : P => u ∈ C)).card +
          (Finset.univ.filter (fun u : P => u ∉ C)).card = Fintype.card P := by
        have h := Finset.sum_filter_add_sum_filter_not
          (s := (Finset.univ : Finset P)) (p := fun u : P => u ∈ C) (f := fun _ => (1 : ℕ))
        simpa [Finset.sum_const, smul_eq_mul, Finset.card_univ] using h
      rw [hC_card, hP_eq] at hadd
      omega
    rw [hdom] at hle
    exact hle.trans hsub
  have htop_mem : (⊤ : Subgroup P) ∈
      Finset.univ.filter (fun K : Subgroup P => ¬ IsCyclic K ∧ ¬ K ≤ C) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun hc => hnc_comm
      (isMulCommutative_of_mulEquiv Subgroup.topEquiv inferInstance), fun hle => ?_⟩
    have hCtop : C = ⊤ := top_unique hle
    have h1 : C.index = 1 := Subgroup.index_eq_one.mpr hCtop
    change C.index = 2 at hidx2
    omega
  have hout_ge : Fintype.card P + 4 ≤
      ∑ K ∈ Finset.univ.filter (fun K : Subgroup P => ¬ IsCyclic K ∧ ¬ K ≤ C),
        Nat.card (MulAut K) := by
    let S := Finset.univ.filter (fun K : Subgroup P => ¬ IsCyclic K ∧ ¬ K ≤ C)
    have hsplit : ∑ K ∈ S, Nat.card (MulAut K) =
        Nat.card (MulAut (⊤ : Subgroup P)) + ∑ K ∈ S.erase ⊤, Nat.card (MulAut K) :=
      (Finset.add_sum_erase S (fun K => Nat.card (MulAut K)) htop_mem).symm
    have herase : S.erase ⊤ =
        Finset.univ.filter (fun K : Subgroup P => ¬ IsCyclic K ∧ ¬ K ≤ C ∧ K ≠ ⊤) := by
      ext K; simp [S]; tauto
    have h4 : 4 ≤ Nat.card (MulAut (⊤ : Subgroup P)) := by
      rw [card_mulAut_congr Subgroup.topEquiv]
      exact four_le_card_mulAut_of_not_comm hnc_comm
    change Fintype.card P + 4 ≤ ∑ K ∈ S, Nat.card (MulAut K)
    rw [hsplit, herase]
    omega
  rw [noncyclicGaussSum_eq_subgroup_add_not_le C]
  omega

/-- Pure `ZMod (2^a)` helper for the `δ = 1` twist (`r^2 + 2^(a-1) = 1`): either `1 + r = 2 * v`
with `v` odd, or there exist 4 distinct pairs `(i, j) ∈ ZMod (2^a) × ZMod 2` solving
`i * (1 + r) + j * 2^(a-1) + s = 0`. -/
private theorem zmod_two_pow_delta_one_four_pairs {a : ℕ} (ha2 : 2 ≤ a)
    {r s : ZMod (2 ^ a)} {t : ZMod 2}
    (hrodd : r.val % 2 = 1)
    (hrel_r : r ^ 2 + ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) = 1)
    (hrel_s : s * (r - 1) + (t.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) = 0) :
    (∃ v : ZMod (2 ^ a), (∃ k : ℕ, v = ((2 * k + 1 : ℕ) : ZMod (2 ^ a))) ∧ 1 + r = 2 * v) ∨
    (∃ pts : Fin 4 → ZMod (2 ^ a) × ZMod 2, Function.Injective pts ∧
      ∀ c : Fin 4, (pts c).1 * (1 + r) +
        ((pts c).2.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) + s = 0) := by
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a (by decide)⟩
  have h2a : 2 * 2 ^ (a - 1) = 2 ^ a := by rw [← pow_succ']; congr 1; omega
  have h2a2 : 2 * 2 ^ (a - 2) = 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
  have h2h : (2 : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) = 0 := by
    have hcast : (2 : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) =
        ((2 * 2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) := by push_cast; rfl
    rw [hcast, h2a, ZMod.natCast_self]
  have h2q : (2 : ZMod (2 ^ a)) * ((2 ^ (a - 2) : ℕ) : ZMod (2 ^ a)) =
      ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) := by
    have hcast : (2 : ZMod (2 ^ a)) * ((2 ^ (a - 2) : ℕ) : ZMod (2 ^ a)) =
        ((2 * 2 ^ (a - 2) : ℕ) : ZMod (2 ^ a)) := by push_cast; rfl
    rw [hcast, h2a2]
  have ha4 : 4 ≤ a := by
    by_contra hlt
    have ha_cases : a = 2 ∨ a = 3 := by omega
    rcases ha_cases with rfl | rfl
    · have hno : ∀ x : ZMod (2 ^ 2), x ^ 2 + ((2 ^ (2 - 1) : ℕ) : ZMod (2 ^ 2)) ≠ 1 := by
        intro x; rw [← ZMod.natCast_zmod_val x]; have := x.val_lt; interval_cases x.val <;> decide
      exact hno r hrel_r
    · have hno : ∀ x : ZMod (2 ^ 3), x ^ 2 + ((2 ^ (3 - 1) : ℕ) : ZMod (2 ^ 3)) ≠ 1 := by
        intro x; rw [← ZMod.natCast_zmod_val x]; have := x.val_lt; interval_cases x.val <;> decide
      exact hno r hrel_r
  set k := r.val / 2
  have hr_val : r.val = 2 * k + 1 := by omega
  have h4k_eq : ((4 * k * (k + 1) : ℕ) : ZMod (2 ^ a)) = ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) := by
    have h1 : ((4 * k * (k + 1) : ℕ) : ZMod (2 ^ a)) = r ^ 2 - 1 := by
      have h2 : (r : ZMod (2 ^ a)) = ((2 * k + 1 : ℕ) : ZMod (2 ^ a)) := by
        rw [← hr_val, ZMod.natCast_zmod_val]
      rw [h2]; push_cast; ring
    rw [h1]
    linear_combination hrel_r - h2h
  have h4k_mod : 4 * k * (k + 1) % 2 ^ a = 2 ^ (a - 1) := by
    have h1 := congrArg ZMod.val h4k_eq
    have hlt : 2 ^ (a - 1) < 2 ^ a := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hlt] at h1
    exact h1
  set q := 4 * k * (k + 1) / 2 ^ a
  have h4k_decomp : 4 * k * (k + 1) = 2 ^ a * q + 2 ^ (a - 1) := by
    have h := Nat.div_add_mod (4 * k * (k + 1)) (2 ^ a)
    rw [h4k_mod] at h
    exact h.symm
  have h2a_4 : 2 ^ a = 4 * 2 ^ (a - 2) := by
    have h : a = (a - 2) + 2 := by omega
    conv_lhs => rw [h, pow_add]
    ring
  have h2a1_4 : 2 ^ (a - 1) = 4 * 2 ^ (a - 3) := by
    have h : a - 1 = (a - 3) + 2 := by omega
    conv_lhs => rw [h, pow_add]
    ring
  have h2a2_2 : 2 ^ (a - 2) = 2 * 2 ^ (a - 3) := by
    conv_lhs => rw [show a - 2 = (a - 3) + 1 by omega, pow_succ']
  have hk_decomp : k * (k + 1) = 2 ^ (a - 3) * (2 * q + 1) := by
    have h : 4 * (k * (k + 1)) = 4 * (2 ^ (a - 3) * (2 * q + 1)) := by
      calc 4 * (k * (k + 1)) = 4 * k * (k + 1) := by ring
        _ = 2 ^ a * q + 2 ^ (a - 1) := h4k_decomp
        _ = 4 * 2 ^ (a - 2) * q + 4 * 2 ^ (a - 3) := by rw [h2a_4, h2a1_4]
        _ = 4 * (2 ^ (a - 3) * (2 * q + 1)) := by rw [h2a2_2]; ring
    omega
  have hdvd_prod : 2 ^ (a - 3) ∣ k * (k + 1) := ⟨2 * q + 1, hk_decomp⟩
  have hdvd_or : 2 ^ (a - 3) ∣ k ∨ 2 ^ (a - 3) ∣ k + 1 := by
    by_cases h2k : 2 ∣ k
    · left
      have hcop2 : Nat.Coprime (2 ^ (a - 3)) (k + 1) :=
        Nat.Coprime.pow_left (a - 3) ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
          (fun h => by omega))
      exact hcop2.dvd_of_dvd_mul_right hdvd_prod
    · right
      have hcop2 : Nat.Coprime (2 ^ (a - 3)) k :=
        Nat.Coprime.pow_left (a - 3) ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2k)
      exact hcop2.dvd_of_dvd_mul_left hdvd_prod
  rcases hdvd_or with hdk | hdk1
  · left
    have hk_even : 2 ∣ k := dvd_trans (dvd_pow_self 2 (by omega)) hdk
    obtain ⟨k', hk'⟩ := hk_even
    refine ⟨((k + 1 : ℕ) : ZMod (2 ^ a)), ⟨k', by rw [hk']⟩, ?_⟩
    have hr_cast : r = ((2 * k + 1 : ℕ) : ZMod (2 ^ a)) := by
      rw [← hr_val, ZMod.natCast_zmod_val]
    rw [hr_cast]; push_cast; ring
  · right
    obtain ⟨m, hm⟩ := hdk1
    have hm_odd : m % 2 = 1 := by
      by_contra heven
      have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨m', rfl⟩ := h2m
      have h1 : 2 ^ (a - 2) ∣ k * (k + 1) := by
        refine ⟨k * m', ?_⟩
        rw [hm, h2a2_2]; ring
      rw [hk_decomp, h2a2_2] at h1
      have h2 : 2 ∣ 2 * q + 1 := by
        obtain ⟨d, hd⟩ := h1
        have hpos : 0 < 2 ^ (a - 3) := pow_pos (by decide) _
        have h3 : 2 * q + 1 = 2 * d := by
          have : 2 ^ (a - 3) * (2 * q + 1) = 2 ^ (a - 3) * (2 * d) := by
            calc 2 ^ (a - 3) * (2 * q + 1) = 2 * 2 ^ (a - 3) * d := hd
              _ = 2 ^ (a - 3) * (2 * d) := by ring
          exact Nat.eq_of_mul_eq_mul_left hpos this
        exact ⟨d, h3⟩
      omega
    have hk_odd : k % 2 = 1 := by
      have h2k1 : 2 ∣ k + 1 := dvd_trans (dvd_pow_self 2 (by omega)) ⟨m, hm⟩
      omega
    have hr_sub_1 : r - 1 = 2 * (k : ZMod (2 ^ a)) := by
      have hr_cast : r = ((2 * k + 1 : ℕ) : ZMod (2 ^ a)) := by
        rw [← hr_val, ZMod.natCast_zmod_val]
      rw [hr_cast]; push_cast; ring
    have h1r_eq : 1 + r = (m : ZMod (2 ^ a)) * ((2 ^ (a - 2) : ℕ) : ZMod (2 ^ a)) := by
      have hr_cast : r = ((2 * k + 1 : ℕ) : ZMod (2 ^ a)) := by
        rw [← hr_val, ZMod.natCast_zmod_val]
      have hnat : 1 + (2 * k + 1) = m * 2 ^ (a - 2) := by
        calc 1 + (2 * k + 1) = 2 * (k + 1) := by ring
          _ = 2 * (2 ^ (a - 3) * m) := by rw [hm]
          _ = m * 2 ^ (a - 2) := by rw [h2a2_2]; ring
      have hcast : (1 : ZMod (2 ^ a)) + r = ((1 + (2 * k + 1) : ℕ) : ZMod (2 ^ a)) := by
        rw [hr_cast]; push_cast; ring
      rw [hcast, hnat]; push_cast; rfl
    have hw_unit : IsUnit (k : ZMod (2 ^ a)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
        (fun h2 => by omega)).symm
    have hwh : (k : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) =
        ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) := by
      have hk_eq : (k : ZMod (2 ^ a)) = 2 * ((k / 2 : ℕ) : ZMod (2 ^ a)) + 1 := by
        have h1 : k = 2 * (k / 2) + 1 := by omega
        conv_lhs => rw [h1]
        push_cast; rfl
      rw [hk_eq]
      linear_combination ((k / 2 : ℕ) : ZMod (2 ^ a)) * h2h
    let winv : ZMod (2 ^ a) := (hw_unit.unit⁻¹ : (ZMod (2 ^ a))ˣ).val
    have hw_inv : winv * (k : ZMod (2 ^ a)) = 1 := by
      dsimp only [winv]; exact_mod_cast Units.inv_mul hw_unit.unit
    have hrel_2s : 2 * s + (t.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) = 0 := by
      rw [hr_sub_1] at hrel_s
      have hmul : (k : ZMod (2 ^ a)) *
          (2 * s + (t.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a))) = 0 := by
        linear_combination hrel_s + (t.val : ZMod (2 ^ a)) * hwh
      calc 2 * s + (t.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a))
          = (winv * (k : ZMod (2 ^ a))) *
            (2 * s + (t.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a))) := by
            rw [hw_inv, one_mul]
        _ = winv * ((k : ZMod (2 ^ a)) *
            (2 * s + (t.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)))) := by ring
        _ = 0 := by rw [hmul, mul_zero]
    set sv := s.val
    have hs_dvd : 2 ^ (a - 2) ∣ sv := by
      have h0 : ((2 * sv + t.val * 2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) = 0 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
        exact hrel_2s
      have hdvd1 : 2 ^ a ∣ 2 * sv + t.val * 2 ^ (a - 1) := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hdvd2 : 2 ^ (a - 1) ∣ 2 * sv + t.val * 2 ^ (a - 1) :=
        dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd1
      have hdvd3 : 2 ^ (a - 1) ∣ 2 * sv :=
        (Nat.dvd_add_left (dvd_mul_left _ _)).mp hdvd2
      rw [← h2a2] at hdvd3
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd3
    set qs := sv / 2 ^ (a - 2)
    have hs_eq : s = (qs : ZMod (2 ^ a)) * ((2 ^ (a - 2) : ℕ) : ZMod (2 ^ a)) := by
      have h1 : sv = qs * 2 ^ (a - 2) := (Nat.div_mul_cancel hs_dvd).symm
      rw [← ZMod.natCast_zmod_val s]
      change (sv : ZMod (2 ^ a)) = _
      rw [h1, Nat.cast_mul]
    have h16le : 16 ≤ 2 ^ a := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha4
    let xfun : Fin 4 → ℕ := fun c => qs % 2 + 2 * c.val
    let jfun : Fin 4 → ZMod 2 := fun c => if (xfun c * m + qs) % 4 = 0 then 0 else 1
    refine ⟨fun c => ((xfun c : ZMod (2 ^ a)), jfun c), ?_, ?_⟩
    · intro c₁ c₂ h
      have h1 := congrArg (fun p => p.1.val) h
      have hlt1 : xfun c₁ < 2 ^ a := by dsimp only [xfun]; omega
      have hlt2 : xfun c₂ < 2 ^ a := by dsimp only [xfun]; omega
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at h1
      dsimp only [xfun] at h1
      exact Fin.ext (by omega)
    · intro c
      have heven : (xfun c * m + qs) % 2 = 0 := by
        dsimp only [xfun]
        set m' := m / 2
        have hm_eq : m = 2 * m' + 1 := by omega
        have h1 : (qs % 2 + 2 * c.val) * m + qs =
            2 * ((qs % 2) * m' + c.val * m) + (qs % 2 + qs) := by
          rw [hm_eq]
          ring
        omega
      have h4dvd : 4 ∣ xfun c * m + 2 * (jfun c).val + qs := by
        dsimp only [jfun]
        split_ifs with h0
        · rw [ZMod.val_zero]; omega
        · rw [show (1 : ZMod 2).val = 1 from rfl]; omega
      obtain ⟨d, hd⟩ := h4dvd
      rw [h1r_eq, hs_eq, ← h2q]
      have hcast :
          (xfun c : ZMod (2 ^ a)) * ((m : ZMod (2 ^ a)) * ((2 ^ (a - 2) : ℕ) : ZMod (2 ^ a))) +
            ((jfun c).val : ZMod (2 ^ a)) * (2 * ((2 ^ (a - 2) : ℕ) : ZMod (2 ^ a))) +
            (qs : ZMod (2 ^ a)) * ((2 ^ (a - 2) : ℕ) : ZMod (2 ^ a)) =
          (((xfun c * m + 2 * (jfun c).val + qs) * 2 ^ (a - 2) : ℕ) : ZMod (2 ^ a)) := by
        push_cast; ring
      rw [hcast, hd, show 4 * d * 2 ^ (a - 2) = 2 ^ a * d by rw [h2a_4]; ring,
        Nat.cast_mul, ZMod.natCast_self, zero_mul]

/-- Generator and torsion-alignment helper for an abelian index-`2` centralizer
`C ≃* Z_{2^a} × Z_2` (`a ≥ 2`) inside a cyclic-center `2`-group with normal `V_4`. -/
private theorem cyclic_center_normal_kleinFour_generators {P : Type*} [Group P] [Fintype P]
    (hZcyc : IsCyclic (Subgroup.center P))
    (E : Subgroup P) [E.Normal]
    (hEcard : Nat.card E = 4)
    (hEC : E ≤ Subgroup.centralizer (E : Set P))
    (z : P) (hzE : z ∈ E) (hzZ : z ∈ Subgroup.center P)
    (hz2 : z ^ 2 = 1) (hz1 : z ≠ 1) (hE_pow2 : ∀ w ∈ E, w ^ 2 = 1)
    (hCcomm : IsMulCommutative (Subgroup.centralizer (E : Set P)))
    {a : ℕ} (ha2 : 2 ≤ a)
    (eC : Multiplicative (ZMod (2 ^ a)) × Multiplicative (ZMod 2) ≃*
      Subgroup.centralizer (E : Set P)) :
    let C := Subgroup.centralizer (E : Set P)
    ∃ x₀ y₀ : P, x₀ ∈ C ∧ y₀ ∈ C ∧ orderOf x₀ = 2 ^ a ∧ y₀ ^ 2 = 1 ∧ x₀ * y₀ = y₀ * x₀ ∧
      (∀ c ∈ C, ∃ (i : ZMod (2 ^ a)) (j : ZMod 2), c = x₀ ^ i.val * y₀ ^ j.val) ∧
      (∀ (i₁ i₂ : ZMod (2 ^ a)) (j₁ j₂ : ZMod 2),
        x₀ ^ i₁.val * y₀ ^ j₁.val = x₀ ^ i₂.val * y₀ ^ j₂.val → i₁ = i₂ ∧ j₁ = j₂) ∧
      x₀ ^ (2 ^ (a - 1)) = z ∧ y₀ ∈ E ∧ y₀ ∉ Subgroup.zpowers z := by
  classical
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a (by decide)⟩
  let C : Subgroup P := Subgroup.centralizer (E : Set P)
  have h2a : 2 * 2 ^ (a - 1) = 2 ^ a := by rw [← pow_succ']; congr 1; omega
  have h2a2 : 2 * 2 ^ (a - 2) = 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
  let x₀ : P := (eC (Multiplicative.ofAdd 1, 1)).1
  let y₀ : P := (eC (1, Multiplicative.ofAdd 1)).1
  have hx₀C : x₀ ∈ C := (eC (Multiplicative.ofAdd 1, 1)).2
  have hy₀C : y₀ ∈ C := (eC (1, Multiplicative.ofAdd 1)).2
  have hx₀_ord : orderOf x₀ = 2 ^ a := by
    have h1 : orderOf (Multiplicative.ofAdd (1 : ZMod (2 ^ a)), (1 : Multiplicative (ZMod 2))) = 2 ^ a := by
      rw [Prod.orderOf_mk, orderOf_one, Nat.lcm_one_right]
      rw [orderOf_eq_iff (pow_pos (by decide) a)]
      refine ⟨by apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul], ?_⟩
      intro k hk hk0 hpow
      have h0 : (k : ZMod (2 ^ a)) = 0 := by
        simpa [nsmul_eq_mul] using congrArg Multiplicative.toAdd hpow
      have := Nat.le_of_dvd hk0 ((ZMod.natCast_eq_zero_iff k (2 ^ a)).mp h0)
      omega
    have h2 : orderOf (eC (Multiplicative.ofAdd 1, 1)) = 2 ^ a := by
      change orderOf (eC.toMonoidHom (Multiplicative.ofAdd 1, 1)) = 2 ^ a
      rw [orderOf_injective eC.toMonoidHom eC.injective, h1]
    rwa [Subgroup.orderOf_coe]
  have hx₀_pow : x₀ ^ (2 ^ a) = 1 := by have h := pow_orderOf_eq_one x₀; rwa [hx₀_ord] at h
  have hy₀_sq : y₀ ^ 2 = 1 := by
    have h1 : ((1 : Multiplicative (ZMod (2 ^ a))), Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
      apply Prod.ext
      · simp
      · apply Multiplicative.toAdd.injective
        change (2 : ℕ) • (1 : ZMod 2) = 0
        decide
    exact congrArg Subtype.val (by rw [← map_pow, h1, map_one] : (eC (1, Multiplicative.ofAdd 1)) ^ 2 = 1)
  have hx₀y₀ : x₀ * y₀ = y₀ * x₀ := congrArg Subtype.val (hCcomm.is_comm.comm ⟨x₀, hx₀C⟩ ⟨y₀, hy₀C⟩)
  have hC_repr : ∀ c ∈ C, ∃ (i : ZMod (2 ^ a)) (j : ZMod 2), c = x₀ ^ i.val * y₀ ^ j.val := by
    intro c hc
    let q := eC.symm ⟨c, hc⟩
    refine ⟨Multiplicative.toAdd q.1, Multiplicative.toAdd q.2, ?_⟩
    have hq_eq : q = ((Multiplicative.ofAdd (1 : ZMod (2 ^ a)), (1 : Multiplicative (ZMod 2))) ^
          (Multiplicative.toAdd q.1).val) *
        (((1 : Multiplicative (ZMod (2 ^ a))), Multiplicative.ofAdd (1 : ZMod 2)) ^
          (Multiplicative.toAdd q.2).val) := by
      apply Prod.ext
      · apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul]
      · apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul]
    have hc_eq : (⟨c, hc⟩ : C) = eC q := (eC.apply_symm_apply ⟨c, hc⟩).symm
    rw [hq_eq, map_mul, map_pow, map_pow] at hc_eq
    exact congrArg Subtype.val hc_eq
  have hC_unique : ∀ (i₁ i₂ : ZMod (2 ^ a)) (j₁ j₂ : ZMod 2),
      x₀ ^ i₁.val * y₀ ^ j₁.val = x₀ ^ i₂.val * y₀ ^ j₂.val → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ i₂ j₁ j₂ h
    have h1 : eC (Multiplicative.ofAdd i₁, Multiplicative.ofAdd j₁) =
        eC (Multiplicative.ofAdd i₂, Multiplicative.ofAdd j₂) := by
      have hrep : ∀ (i : ZMod (2 ^ a)) (j : ZMod 2),
          (eC (Multiplicative.ofAdd i, Multiplicative.ofAdd j) : P) = x₀ ^ i.val * y₀ ^ j.val := by
        intro i j
        have hq : (Multiplicative.ofAdd i, Multiplicative.ofAdd j) =
            ((Multiplicative.ofAdd (1 : ZMod (2 ^ a)), (1 : Multiplicative (ZMod 2))) ^ i.val) *
            (((1 : Multiplicative (ZMod (2 ^ a))), Multiplicative.ofAdd (1 : ZMod 2)) ^ j.val) := by
          apply Prod.ext
          · apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul]
          · apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul]
        rw [hq, map_mul, map_pow, map_pow]; rfl
      exact Subtype.ext (by rw [hrep, hrep, h])
    have h2 := eC.injective h1
    exact ⟨Multiplicative.ofAdd.injective (congrArg Prod.fst h2),
      Multiplicative.ofAdd.injective (congrArg Prod.snd h2)⟩
  -- Show `x₀ ^ (2 ^ (a - 1)) = z` (unique involution in `C^2`, hence central in `P`, hence `= z`).
  have hx₀_half_eq_z : x₀ ^ (2 ^ (a - 1)) = z := by
    let w := x₀ ^ (2 ^ (a - 1))
    have hw_ord : orderOf w = 2 := orderOf_pow_prime_pred_aux Nat.prime_two (by omega) hx₀_ord
    have hw1 : w ≠ 1 := fun h => by rw [h, orderOf_one] at hw_ord; omega
    have hw2 : w ^ 2 = 1 := by have h := pow_orderOf_eq_one w; rwa [hw_ord] at h
    have hw_sq_char : ∀ c ∈ C, (c ^ 2) ^ 2 = 1 → c ^ 2 ≠ 1 → c ^ 2 = w := by
      intro c hc hc4 hc2
      obtain ⟨i, j, rfl⟩ := hC_repr c hc
      have hcsq : (x₀ ^ i.val * y₀ ^ j.val) ^ 2 = x₀ ^ (2 * i.val) := by
        rw [Commute.mul_pow (Commute.pow_pow hx₀y₀ i.val j.val) 2,
          show (y₀ ^ j.val) ^ 2 = (y₀ ^ 2) ^ j.val by rw [← pow_mul, mul_comm, pow_mul],
          hy₀_sq, one_pow, mul_one, ← pow_mul, mul_comm]
      rw [hcsq] at hc4 hc2 ⊢
      rw [← pow_mul] at hc4
      set v := i.val
      have hlt : v < 2 ^ a := i.val_lt
      have hdvd : orderOf x₀ ∣ 2 * v * 2 := orderOf_dvd_of_pow_eq_one hc4
      have h4a : 4 * 2 ^ (a - 2) = 2 ^ a := by rw [← h2a, ← h2a2]; ring
      rw [hx₀_ord, ← h4a, show 2 * v * 2 = 4 * v by ring] at hdvd
      obtain ⟨t, ht⟩ := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp hdvd
      have ht_lt : t < 4 := by
        rw [ht, ← h4a] at hlt
        have hpos : 0 < 2 ^ (a - 2) := pow_pos (by decide) _
        nlinarith
      interval_cases t
      · rw [ht, mul_zero, mul_zero, pow_zero] at hc2; exact absurd rfl hc2
      · rw [ht, mul_one, h2a2]
      · exfalso; apply hc2
        rw [ht, show 2 * (2 ^ (a - 2) * 2) = 2 ^ a by rw [← h4a]; ring, hx₀_pow]
      · rw [ht, show 2 * (2 ^ (a - 2) * 3) = 2 ^ a + 2 ^ (a - 1) by rw [← h2a, ← h2a2]; ring,
          pow_add, hx₀_pow, one_mul]
    have hwZ : w ∈ Subgroup.center P := by
      rw [Subgroup.mem_center_iff]
      intro h
      have hCnorm : C.Normal := inferInstance
      have hch : h * x₀ ^ (2 ^ (a - 2)) * h⁻¹ ∈ C := hCnorm.conj_mem _ (C.pow_mem hx₀C _) h
      have hconj_eq : (h * x₀ ^ (2 ^ (a - 2)) * h⁻¹) ^ 2 = h * w * h⁻¹ := by
        rw [conj_pow]; dsimp only [w]; rw [← pow_mul, mul_comm, h2a2]
      have h4 : ((h * x₀ ^ (2 ^ (a - 2)) * h⁻¹) ^ 2) ^ 2 = 1 := by
        rw [hconj_eq, conj_pow, hw2, mul_one, mul_inv_cancel]
      have h2ne : (h * x₀ ^ (2 ^ (a - 2)) * h⁻¹) ^ 2 ≠ 1 := by
        rw [hconj_eq]; intro h1; apply hw1
        calc w = h⁻¹ * (h * w * h⁻¹) * h := by group
          _ = 1 := by rw [h1]; group
      have hfix : h * w * h⁻¹ = w := by rw [← hconj_eq]; exact hw_sq_char _ hch h4 h2ne
      calc h * w = (h * w * h⁻¹) * h := by group
        _ = w * h := by rw [hfix]
    -- `Z(P)` is cyclic, so it has at most 2 solutions to `v^2 = 1` (`1` and `z`), forcing `w = z`.
    by_contra hw_nez
    have hle2 : Fintype.card {v : Subgroup.center P // v ^ 2 = 1} ≤ 2 := by
      have := IsCyclic.card_pow_eq_one_le (α := Subgroup.center P) (by decide : 0 < 2)
      simpa [Fintype.card_subtype] using this
    let φ : Fin 3 → {v : Subgroup.center P // v ^ 2 = 1} :=
      ![⟨1, one_pow 2⟩, ⟨⟨z, hzZ⟩, Subtype.ext hz2⟩, ⟨⟨w, hwZ⟩, Subtype.ext hw2⟩]
    have hφ_inj : Function.Injective φ := by
      intro i j hij
      have hv := congrArg (fun v => v.1.1) hij
      fin_cases i <;> fin_cases j <;> simp [φ] at hv ⊢
      · exact absurd hv.symm hz1
      · exact absurd hv.symm hw1
      · exact absurd hv hz1
      · exact absurd hv.symm hw_nez
      · exact absurd hv hw1
      · exact absurd hv hw_nez
    have hge3 := Fintype.card_le_of_injective φ hφ_inj
    simp only [Fintype.card_fin] at hge3
    omega
  -- Show `y₀ ∈ E \ ⟨z⟩` (since `E` is the full 2-torsion of `C`).
  have hy₀E : y₀ ∈ E ∧ y₀ ∉ Subgroup.zpowers z := by
    have hC_tor2 : (Finset.univ.filter (fun c : C => c ^ 2 = 1)).card = 4 := by
      have hsub : Finset.univ.filter (fun c : C => c ^ 2 = 1) =
          {⟨1, C.one_mem⟩, ⟨z, hEC hzE⟩, ⟨y₀, hy₀C⟩, ⟨z * y₀, C.mul_mem (hEC hzE) hy₀C⟩} := by
        ext ⟨c, hc⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Subtype.ext_iff]
        constructor
        · intro hc2
          have hc2' : c ^ 2 = 1 := hc2
          obtain ⟨i, j, rfl⟩ := hC_repr c hc
          rw [Commute.mul_pow (Commute.pow_pow hx₀y₀ i.val j.val) 2,
            show (y₀ ^ j.val) ^ 2 = (y₀ ^ 2) ^ j.val by rw [← pow_mul, mul_comm, pow_mul],
            hy₀_sq, one_pow, mul_one, ← pow_mul, mul_comm] at hc2'
          set v := i.val
          have hlt : v < 2 ^ a := i.val_lt
          have hdvd : orderOf x₀ ∣ 2 * v := orderOf_dvd_of_pow_eq_one hc2'
          rw [hx₀_ord, ← h2a] at hdvd
          obtain ⟨t, ht⟩ := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
          have ht_lt : t < 2 := by
            rw [ht, ← h2a] at hlt
            have hpos : 0 < 2 ^ (a - 1) := pow_pos (by decide) _
            nlinarith
          rcases zmod_two_eq_zero_or_one j with rfl | rfl
          · rw [ZMod.val_zero, pow_zero, mul_one]
            interval_cases t
            · left; rw [ht, mul_zero, pow_zero]
            · right; left; rw [ht, mul_one, hx₀_half_eq_z]
          · rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]
            interval_cases t
            · right; right; left; rw [ht, mul_zero, pow_zero, one_mul]
            · right; right; right; rw [ht, mul_one, hx₀_half_eq_z]
        · rintro (rfl | rfl | rfl | rfl)
          · exact one_pow 2
          · exact hz2
          · exact hy₀_sq
          · change (z * y₀) ^ 2 = 1
            rw [Commute.mul_pow (Subgroup.mem_center_iff.mp hzZ y₀).symm 2, hz2, hy₀_sq, one_mul]
      rw [hsub]
      have hy₀_ne1 : y₀ ≠ 1 := fun h => by
        have := (hC_unique 0 0 1 0 (by simpa [ZMod.val_zero, show (1 : ZMod 2).val = 1 from rfl] using h)).2
        exact one_ne_zero this
      have hy₀_nez : y₀ ≠ z := fun h => by
        rw [← hx₀_half_eq_z] at h
        have hlt : 2 ^ (a - 1) < 2 ^ a := Nat.pow_lt_pow_right (by decide) (by omega)
        have h1 : x₀ ^ (0 : ZMod (2 ^ a)).val * y₀ ^ (1 : ZMod 2).val =
            x₀ ^ ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)).val * y₀ ^ (0 : ZMod 2).val := by
          rw [ZMod.val_zero, ZMod.val_natCast_of_lt hlt, show (1 : ZMod 2).val = 1 from rfl]; simpa using h
        exact one_ne_zero (hC_unique _ _ _ _ h1).2
      have hzy₀_ne1 : z * y₀ ≠ 1 := fun h => hy₀_nez (by
        calc y₀ = z * (z * y₀) := by rw [← mul_assoc, ← sq, hz2, one_mul]
          _ = z := by rw [h, mul_one])
      have hzy₀_nez : z * y₀ ≠ z := fun h => hy₀_ne1 (mul_left_cancel (h.trans (mul_one z).symm))
      have hzy₀_ney : z * y₀ ≠ y₀ := fun h => hz1 (mul_right_cancel (by simpa using h : z * y₀ = 1 * y₀))
      simp [Subtype.ext_iff, hz1.symm, hy₀_ne1.symm, hy₀_nez.symm, hzy₀_ne1.symm, hzy₀_nez.symm,
        hzy₀_ney.symm]
    have hE_eq_tor : E.subgroupOf C = { carrier := {c : C | c ^ 2 = 1}
                                        one_mem' := one_pow 2
                                        mul_mem' := fun {u v} hu hv => by
                                          change (u * v) ^ 2 = 1
                                          rw [Commute.mul_pow (hCcomm.is_comm.comm u v) 2, hu, hv, one_mul]
                                        inv_mem' := fun {u} hu => by
                                          change u⁻¹ ^ 2 = 1; rw [inv_pow, hu, inv_one] } := by
      refine Subgroup.eq_of_le_of_card_ge (fun ⟨c, hc⟩ hcE => Subtype.ext (hE_pow2 c hcE)) ?_
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hEC).toEquiv, hEcard,
        Nat.card_eq_fintype_card, Fintype.card_subtype, ← hC_tor2]
      exact le_of_eq (congrArg Finset.card (by ext c; simp))
    have hy₀_mem : y₀ ∈ E := by
      have : (⟨y₀, hy₀C⟩ : C) ∈ E.subgroupOf C := by
        rw [hE_eq_tor]; exact Subtype.ext hy₀_sq
      exact this
    have hy₀_notz : y₀ ∉ Subgroup.zpowers z := by
      rintro ⟨k, hk⟩
      change z ^ k = y₀ at hk
      rw [zpow_eq_pow_zmod_val_aux hz2 k] at hk
      rcases zmod_two_eq_zero_or_one (k : ZMod 2) with h0 | h1
      · rw [h0, ZMod.val_zero, pow_zero] at hk
        exact one_ne_zero (hC_unique 0 0 1 0
          (by simpa [ZMod.val_zero, show (1 : ZMod 2).val = 1 from rfl] using hk.symm)).2
      · rw [h1, show (1 : ZMod 2).val = 1 from rfl, pow_one, ← hx₀_half_eq_z] at hk
        have hlt : 2 ^ (a - 1) < 2 ^ a := Nat.pow_lt_pow_right (by decide) (by omega)
        have h1' : x₀ ^ (0 : ZMod (2 ^ a)).val * y₀ ^ (1 : ZMod 2).val =
            x₀ ^ ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)).val * y₀ ^ (0 : ZMod 2).val := by
          rw [ZMod.val_zero, ZMod.val_natCast_of_lt hlt, show (1 : ZMod 2).val = 1 from rfl]; simpa using hk.symm
        exact one_ne_zero (hC_unique _ _ _ _ h1').2
    exact ⟨hy₀_mem, hy₀_notz⟩
  exact ⟨x₀, y₀, hx₀C, hy₀C, hx₀_ord, hy₀_sq, hx₀y₀, hC_repr, hC_unique, hx₀_half_eq_z,
    hy₀E.1, hy₀E.2⟩

open Classical in
/-- Parametrized extension analysis for `C ≃* Z_{2^a} × Z_2` (`a ≥ 2`) inside a cyclic-center
non-abelian `2`-group with normal `V_4`: either `3 < gaussFun P` or `P ≃* ModularPGroup 2 n`. -/
private theorem cyclic_center_normal_kleinFour_abelian_C_case {P : Type*} [Group P] [Fintype P]
    (hP : IsPGroup 2 P) (hnc_comm : ¬ IsMulCommutative P)
    (E : Subgroup P) [E.Normal]
    (eE : E ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
    (hEC : E ≤ Subgroup.centralizer (E : Set P))
    (hidx2 : (Subgroup.centralizer (E : Set P)).index = 2)
    (hP_eq : Fintype.card P = 2 * Fintype.card (Subgroup.centralizer (E : Set P)))
    (z y : P) (hzE : z ∈ E) (hyE : y ∈ E) (hzZ : z ∈ Subgroup.center P)
    (hz_ord : orderOf z = 2) (hz2 : z ^ 2 = 1) (hz1 : z ≠ 1)
    (hy2 : y ^ 2 = 1) (hy_not_z : y ∉ Subgroup.zpowers z)
    (huy : ∀ (u w : P), u ∉ Subgroup.centralizer (E : Set P) → w ∈ E →
      w ∉ Subgroup.zpowers z → u * w * u⁻¹ = w * z)
    (hmaster2 : 2 * Fintype.card P - 2 +
        (∑ K ∈ Finset.univ.filter (fun K : Subgroup (Subgroup.centralizer (E : Set P)) =>
          ¬ IsCyclic K ∧ ¬ IsMulCommutative K), Nat.card (MulAut K)) +
        (Finset.univ.filter (fun u : P => u ∉ Subgroup.centralizer (E : Set P) ∧
          u ^ (2 ^ (Nat.log 2 (orderOf u) - 1)) ≠ z)).card ≤ noncyclicGaussSum P)
    (hCcomm : IsMulCommutative (Subgroup.centralizer (E : Set P)))
    {a : ℕ} (ha2 : 2 ≤ a)
    (hCcard : Fintype.card (Subgroup.centralizer (E : Set P)) = 2 ^ (a + 1))
    (x₀ y₀ : P)
    (hx₀C : x₀ ∈ Subgroup.centralizer (E : Set P))
    (hy₀C : y₀ ∈ Subgroup.centralizer (E : Set P))
    (hx₀_ord : orderOf x₀ = 2 ^ a) (hy₀_sq : y₀ ^ 2 = 1) (hx₀y₀ : x₀ * y₀ = y₀ * x₀)
    (hC_repr : ∀ c ∈ Subgroup.centralizer (E : Set P),
      ∃ (i : ZMod (2 ^ a)) (j : ZMod 2), c = x₀ ^ i.val * y₀ ^ j.val)
    (hC_unique : ∀ (i₁ i₂ : ZMod (2 ^ a)) (j₁ j₂ : ZMod 2),
      x₀ ^ i₁.val * y₀ ^ j₁.val = x₀ ^ i₂.val * y₀ ^ j₂.val → i₁ = i₂ ∧ j₁ = j₂)
    (hx₀_half_eq_z : x₀ ^ (2 ^ (a - 1)) = z)
    (hy₀E : y₀ ∈ E ∧ y₀ ∉ Subgroup.zpowers z) :
    3 < gaussFun P ∨ ∃ n ≥ 4, Nonempty (P ≃* ModularPGroup 2 n) := by
  classical
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a (by decide)⟩
  let C : Subgroup P := Subgroup.centralizer (E : Set P)
  have h2a : 2 * 2 ^ (a - 1) = 2 ^ a := by rw [← pow_succ']; congr 1; omega
  have h2a2 : 2 * 2 ^ (a - 2) = 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
  have hx₀_pow : x₀ ^ (2 ^ a) = 1 := by have h := pow_orderOf_eq_one x₀; rwa [hx₀_ord] at h
  have hgt3_of_nc : 2 * Fintype.card P < noncyclicGaussSum P → 3 < gaussFun P := by
    intro hlt
    rw [gaussFun_eq_one_add]
    have hP_pos : (0 : ℚ) < (Fintype.card P : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    have hq : (2 : ℚ) * (Fintype.card P : ℚ) < (noncyclicGaussSum P : ℚ) := by exact_mod_cast hlt
    have hdiv : (2 : ℚ) < (noncyclicGaussSum P : ℚ) / (Fintype.card P : ℚ) := (lt_div_iff₀ hP_pos).mpr hq
    linarith
  -- Helper: given `4` distinct elements of `U₁`, Master Inequality immediately gives `3 < gaussFun P`.
  let U₁ := Finset.univ.filter (fun u : P =>
    u ∉ C ∧ u ^ (2 ^ (Nat.log 2 (orderOf u) - 1)) ≠ z)
  have hgt3_of_U1_ge4 : 4 ≤ U₁.card → 3 < gaussFun P := fun h4 =>
    hgt3_of_nc (by
      have h2 := hmaster2
      change 2 * Fintype.card P - 2 + _ + U₁.card ≤ noncyclicGaussSum P at h2
      have hPpos : 1 ≤ Fintype.card P := Fintype.card_pos
      omega)
  -- Helper: any `u ∉ C` with `u ^ 2 ∈ {1, y₀, y₀ * z}` belongs to `U₁`.
  have hmem_U1_of_sq : ∀ u : P, u ∉ C → (u ^ 2 = 1 ∨ u ^ 2 = y₀) → u ∈ U₁ := by
    intro u huC hsq
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, huC, ?_⟩
    rcases hsq with h1 | hy'
    · have hu_ord : orderOf u = 2 := by
        have hdvd := orderOf_dvd_of_pow_eq_one h1
        rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd with ho1 | ho2
        · exfalso; exact huC ((orderOf_eq_one_iff.mp ho1) ▸ C.one_mem)
        · exact ho2
      rw [hu_ord, show Nat.log 2 2 = 1 by decide, Nat.sub_self, pow_zero, pow_one]
      intro huz; exact huC (huz ▸ hEC hzE)
    · have hu_ord : orderOf u = 4 := by
        rw [orderOf_eq_iff (by decide : 0 < 4)]
        refine ⟨by change u ^ (2 * 2) = 1; rw [pow_mul, hy', hy₀_sq], ?_⟩
        intro k hk4 hk0 hpow
        interval_cases k
        · rw [pow_one] at hpow; exact huC (hpow ▸ C.one_mem)
        · exact hy₀E.2 ((hy'.symm.trans hpow) ▸ (Subgroup.zpowers z).one_mem)
        · have h1 : u = 1 := by
            have h4 : u ^ 4 = 1 := by change u ^ (2 * 2) = 1; rw [pow_mul, hy', hy₀_sq]
            calc u = (u ^ 3)⁻¹ * u ^ 4 := by group
              _ = 1 := by rw [hpow, h4, inv_one, one_mul]
          exact huC (h1 ▸ C.one_mem)
      rw [hu_ord, show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.log_pow (by decide : 1 < 2)]
      change u ^ 2 ≠ z
      rw [hy']
      intro heq; exact hy₀E.2 (heq ▸ Subgroup.mem_zpowers z)
  -- Pick `g ∈ P \ C`; write `g * x₀ * g⁻¹ = x₀ ^ r.val * y₀ ^ δ.val` and `g ^ 2 = x₀ ^ s.val * y₀ ^ t.val`.
  have hex_g : ∃ g : P, g ∉ C := by
    by_contra hall; push Not at hall
    have h1 : C.index = 1 := Subgroup.index_eq_one.mpr (eq_top_iff.mpr fun g _ => hall g)
    change C.index = 2 at hidx2
    omega
  obtain ⟨g, hgC⟩ := hex_g
  have hCnorm : C.Normal := inferInstance
  have hg2C : g ^ 2 ∈ C := by
    have hq : (QuotientGroup.mk' C g) ^ 2 = 1 := by
      have h := pow_card_eq_one (x := QuotientGroup.mk' C g)
      have hc : Fintype.card (P ⧸ C) = 2 := by
        rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]; exact hidx2
      rwa [hc] at h
    rw [← map_pow] at hq
    exact (QuotientGroup.eq_one_iff (g ^ 2)).mp hq
  obtain ⟨r, δ, hgx₀⟩ := hC_repr (g * x₀ * g⁻¹) (hCnorm.conj_mem x₀ hx₀C g)
  obtain ⟨s, t, hg2⟩ := hC_repr (g ^ 2) hg2C
  have hgy₀ : g * y₀ * g⁻¹ = z * y₀ := by
    rw [huy g y₀ hgC hy₀E.1 hy₀E.2, Subgroup.mem_center_iff.mp hzZ y₀]
  have hgx₀_pow : ∀ k : ℕ, g * x₀ ^ k * g⁻¹ = x₀ ^ (k * r.val) * y₀ ^ (k * δ.val) := by
    intro k
    rw [← conj_pow, hgx₀, Commute.mul_pow (Commute.pow_pow hx₀y₀ r.val δ.val) k,
      ← pow_mul, ← pow_mul, mul_comm r.val k, mul_comm δ.val k]
  have hgy₀_pow : ∀ k : ℕ, g * y₀ ^ k * g⁻¹ = x₀ ^ (k * 2 ^ (a - 1)) * y₀ ^ k := by
    intro k
    rw [← conj_pow, hgy₀, ← hx₀_half_eq_z,
      Commute.mul_pow (Commute.pow_left hx₀y₀ (2 ^ (a - 1))) k, ← pow_mul, mul_comm (2 ^ (a - 1)) k]
  -- Core formula: `(x₀ ^ i.val * y₀ ^ j.val * g) ^ 2 = x₀ ^ (i*(1+r) + j.val*2^(a-1) + s).val * y₀ ^ ((i.val:ZMod 2)*δ + t).val`.
  have hsq_formula : ∀ (i : ZMod (2 ^ a)) (j : ZMod 2),
      (x₀ ^ i.val * y₀ ^ j.val * g) ^ 2 =
        x₀ ^ (i * (1 + r) + (j.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) + s).val *
        y₀ ^ (((i.val : ZMod 2) * δ + t).val) := by
    intro i j
    have h1 : (x₀ ^ i.val * y₀ ^ j.val * g) ^ 2 =
        x₀ ^ i.val * y₀ ^ j.val * (g * x₀ ^ i.val * g⁻¹) * (g * y₀ ^ j.val * g⁻¹) * g ^ 2 := by
      simp only [sq]; group
    rw [h1, hgx₀_pow i.val, hgy₀_pow j.val, hg2]
    have hcomm_C : ∀ (u v : P), u ∈ C → v ∈ C → u * v = v * u := fun u v hu hv =>
      congrArg Subtype.val (hCcomm.is_comm.comm ⟨u, hu⟩ ⟨v, hv⟩)
    have hrearr :
        x₀ ^ i.val * y₀ ^ j.val * (x₀ ^ (i.val * r.val) * y₀ ^ (i.val * δ.val)) *
          (x₀ ^ (j.val * 2 ^ (a - 1)) * y₀ ^ j.val) * (x₀ ^ s.val * y₀ ^ t.val) =
        x₀ ^ (i.val + i.val * r.val + j.val * 2 ^ (a - 1) + s.val) *
          y₀ ^ (j.val + j.val + i.val * δ.val + t.val) := by
      have hc1 := hcomm_C (y₀ ^ j.val) (x₀ ^ (i.val * r.val)) (C.pow_mem hy₀C _) (C.pow_mem hx₀C _)
      have hc2 := hcomm_C (y₀ ^ j.val * y₀ ^ (i.val * δ.val)) (x₀ ^ (j.val * 2 ^ (a - 1)))
        (C.mul_mem (C.pow_mem hy₀C _) (C.pow_mem hy₀C _)) (C.pow_mem hx₀C _)
      have hc3 := hcomm_C (y₀ ^ j.val * y₀ ^ (i.val * δ.val) * y₀ ^ j.val) (x₀ ^ s.val)
        (C.mul_mem (C.mul_mem (C.pow_mem hy₀C _) (C.pow_mem hy₀C _)) (C.pow_mem hy₀C _)) (C.pow_mem hx₀C _)
      have hcy := hcomm_C (y₀ ^ (i.val * δ.val)) (y₀ ^ j.val) (C.pow_mem hy₀C _) (C.pow_mem hy₀C _)
      calc x₀ ^ i.val * y₀ ^ j.val * (x₀ ^ (i.val * r.val) * y₀ ^ (i.val * δ.val)) *
            (x₀ ^ (j.val * 2 ^ (a - 1)) * y₀ ^ j.val) * (x₀ ^ s.val * y₀ ^ t.val)
          = x₀ ^ i.val * (y₀ ^ j.val * x₀ ^ (i.val * r.val)) * y₀ ^ (i.val * δ.val) *
            (x₀ ^ (j.val * 2 ^ (a - 1)) * y₀ ^ j.val) * (x₀ ^ s.val * y₀ ^ t.val) := by group
        _ = (x₀ ^ i.val * x₀ ^ (i.val * r.val)) *
            ((y₀ ^ j.val * y₀ ^ (i.val * δ.val)) * x₀ ^ (j.val * 2 ^ (a - 1))) *
            y₀ ^ j.val * (x₀ ^ s.val * y₀ ^ t.val) := by rw [hc1]; group
        _ = (x₀ ^ i.val * x₀ ^ (i.val * r.val) * x₀ ^ (j.val * 2 ^ (a - 1))) *
            ((y₀ ^ j.val * y₀ ^ (i.val * δ.val) * y₀ ^ j.val) * x₀ ^ s.val) * y₀ ^ t.val := by
            rw [hc2]; group
        _ = (x₀ ^ i.val * x₀ ^ (i.val * r.val) * x₀ ^ (j.val * 2 ^ (a - 1)) * x₀ ^ s.val) *
            (y₀ ^ j.val * (y₀ ^ (i.val * δ.val) * y₀ ^ j.val) * y₀ ^ t.val) := by rw [hc3]; group
        _ = (x₀ ^ i.val * x₀ ^ (i.val * r.val) * x₀ ^ (j.val * 2 ^ (a - 1)) * x₀ ^ s.val) *
            (y₀ ^ j.val * y₀ ^ j.val * y₀ ^ (i.val * δ.val) * y₀ ^ t.val) := by rw [hcy]; group
        _ = _ := by rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
    rw [hrearr]
    congr 1
    · have hcast : i * (1 + r) + (j.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) + s =
          (((i.val + i.val * r.val + j.val * 2 ^ (a - 1) + s.val : ℕ)) : ZMod (2 ^ a)) := by
        push_cast [ZMod.natCast_zmod_val]; ring
      rw [hcast, ZMod.val_natCast, pow_mod_of_pow_eq_one hx₀_pow]
    · have hcast : (i.val : ZMod 2) * δ + t =
          (((j.val + j.val + i.val * δ.val + t.val : ℕ)) : ZMod 2) := by
        have hj2 : j + j = 0 := zmod_two_add_self j
        push_cast [ZMod.natCast_zmod_val]
        linear_combination -hj2
      rw [hcast, ZMod.val_natCast, pow_mod_of_pow_eq_one hy₀_sq]
  -- Relations from `τ^2 = id` and `τ(g^2) = g^2`.
  have hrodd : r.val % 2 = 1 := by
    by_contra heven
    have h2r : 2 ∣ r.val := Nat.dvd_of_mod_eq_zero (by omega)
    have h1 : (g * x₀ * g⁻¹) ^ (2 ^ (a - 1)) = 1 := by
      rw [hgx₀, Commute.mul_pow (Commute.pow_pow hx₀y₀ r.val δ.val) (2 ^ (a - 1)), ← pow_mul, ← pow_mul]
      have hx1 : x₀ ^ (r.val * 2 ^ (a - 1)) = 1 := by
        obtain ⟨q, hq⟩ := h2r
        rw [hq, show 2 * q * 2 ^ (a - 1) = 2 ^ a * q by rw [← h2a]; ring, pow_mul, hx₀_pow, one_pow]
      have hy1 : y₀ ^ (δ.val * 2 ^ (a - 1)) = 1 := by
        obtain ⟨q, hq⟩ := dvd_pow_self 2 (show a - 1 ≠ 0 by omega)
        rw [hq, show δ.val * (2 * q) = 2 * (δ.val * q) by ring, pow_mul, hy₀_sq, one_pow]
      rw [hx1, hy1, one_mul]
    rw [conj_pow, hx₀_half_eq_z] at h1
    have : z = 1 := by
      calc z = g⁻¹ * (g * z * g⁻¹) * g := by group
        _ = 1 := by rw [h1]; group
    exact hz1 this
  have hrel_r : r ^ 2 + (δ.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) = 1 := by
    have hτ2 : g * (g * x₀ * g⁻¹) * g⁻¹ = x₀ := by
      have hcomm : g ^ 2 * x₀ = x₀ * g ^ 2 :=
        congrArg Subtype.val (hCcomm.is_comm.comm ⟨g ^ 2, hg2C⟩ ⟨x₀, hx₀C⟩)
      calc g * (g * x₀ * g⁻¹) * g⁻¹ = (g ^ 2 * x₀) * (g ^ 2)⁻¹ := by rw [sq]; group
        _ = x₀ := by rw [hcomm, mul_inv_cancel_right]
    rw [hgx₀, show g * (x₀ ^ r.val * y₀ ^ δ.val) * g⁻¹ =
        (g * x₀ ^ r.val * g⁻¹) * (g * y₀ ^ δ.val * g⁻¹) by group,
      hgx₀_pow r.val, hgy₀_pow δ.val] at hτ2
    have hrearr :
        (x₀ ^ (r.val * r.val) * y₀ ^ (r.val * δ.val)) * (x₀ ^ (δ.val * 2 ^ (a - 1)) * y₀ ^ δ.val) =
        x₀ ^ (r ^ 2 + (δ.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a))).val *
        y₀ ^ (0 : ZMod 2).val := by
      have hc := (Commute.pow_pow hx₀y₀ (δ.val * 2 ^ (a - 1)) (r.val * δ.val)).eq
      have hmul : (x₀ ^ (r.val * r.val) * y₀ ^ (r.val * δ.val)) * (x₀ ^ (δ.val * 2 ^ (a - 1)) * y₀ ^ δ.val) =
          x₀ ^ (r.val * r.val + δ.val * 2 ^ (a - 1)) * y₀ ^ (r.val * δ.val + δ.val) := by
        calc _ = x₀ ^ (r.val * r.val) * (y₀ ^ (r.val * δ.val) * x₀ ^ (δ.val * 2 ^ (a - 1))) * y₀ ^ δ.val := by
              group
          _ = (x₀ ^ (r.val * r.val) * x₀ ^ (δ.val * 2 ^ (a - 1))) * (y₀ ^ (r.val * δ.val) * y₀ ^ δ.val) := by
              rw [← hc]; group
          _ = _ := by rw [pow_add, pow_add]
      rw [hmul]
      congr 1
      · have hcast : r ^ 2 + (δ.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) =
            (((r.val * r.val + δ.val * 2 ^ (a - 1) : ℕ)) : ZMod (2 ^ a)) := by
          push_cast [ZMod.natCast_zmod_val]; ring
        rw [hcast, ZMod.val_natCast, pow_mod_of_pow_eq_one hx₀_pow]
      · rw [ZMod.val_zero, pow_zero]
        have heven : 2 ∣ r.val * δ.val + δ.val := by
          have : r.val * δ.val + δ.val = (r.val + 1) * δ.val := by ring
          rw [this]; exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero (by omega)) _
        obtain ⟨q, hq⟩ := heven
        rw [hq, pow_mul, hy₀_sq, one_pow]
    rw [hrearr] at hτ2
    have h1 : x₀ ^ (1 : ZMod (2 ^ a)).val * y₀ ^ (0 : ZMod 2).val = x₀ := by
      have : Fact (1 < 2 ^ a) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
      rw [ZMod.val_one, ZMod.val_zero, pow_one, pow_zero, mul_one]
    exact (hC_unique _ _ _ _ (hτ2.trans h1.symm)).1
  have hrel_st : s * (r - 1) + (t.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) = 0 ∧
      (s.val : ZMod 2) * δ = 0 := by
    have hτg2 : g * (g ^ 2) * g⁻¹ = g ^ 2 := by group
    rw [hg2, show g * (x₀ ^ s.val * y₀ ^ t.val) * g⁻¹ =
        (g * x₀ ^ s.val * g⁻¹) * (g * y₀ ^ t.val * g⁻¹) by group,
      hgx₀_pow s.val, hgy₀_pow t.val] at hτg2
    have hrearr :
        (x₀ ^ (s.val * r.val) * y₀ ^ (s.val * δ.val)) * (x₀ ^ (t.val * 2 ^ (a - 1)) * y₀ ^ t.val) =
        x₀ ^ (s * r + (t.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a))).val *
        y₀ ^ (((s.val : ZMod 2) * δ + t).val) := by
      have hc := (Commute.pow_pow hx₀y₀ (t.val * 2 ^ (a - 1)) (s.val * δ.val)).eq
      have hmul : (x₀ ^ (s.val * r.val) * y₀ ^ (s.val * δ.val)) * (x₀ ^ (t.val * 2 ^ (a - 1)) * y₀ ^ t.val) =
          x₀ ^ (s.val * r.val + t.val * 2 ^ (a - 1)) * y₀ ^ (s.val * δ.val + t.val) := by
        calc _ = x₀ ^ (s.val * r.val) * (y₀ ^ (s.val * δ.val) * x₀ ^ (t.val * 2 ^ (a - 1))) * y₀ ^ t.val := by
              group
          _ = (x₀ ^ (s.val * r.val) * x₀ ^ (t.val * 2 ^ (a - 1))) * (y₀ ^ (s.val * δ.val) * y₀ ^ t.val) := by
              rw [← hc]; group
          _ = _ := by rw [pow_add, pow_add]
      rw [hmul]
      congr 1
      · have hcast : s * r + (t.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) =
            (((s.val * r.val + t.val * 2 ^ (a - 1) : ℕ)) : ZMod (2 ^ a)) := by
          push_cast [ZMod.natCast_zmod_val]; ring
        rw [hcast, ZMod.val_natCast, pow_mod_of_pow_eq_one hx₀_pow]
      · have hcast : (s.val : ZMod 2) * δ + t = (((s.val * δ.val + t.val : ℕ)) : ZMod 2) := by
          push_cast [ZMod.natCast_zmod_val]; rfl
        rw [hcast, ZMod.val_natCast, pow_mod_of_pow_eq_one hy₀_sq]
    rw [hrearr] at hτg2
    obtain ⟨hx_eq, hy_eq⟩ := hC_unique _ _ _ _ hτg2
    exact ⟨by linear_combination hx_eq, by linear_combination hy_eq⟩
  -- Helper to produce `4 ≤ U₁.card` from 4 distinct pairs `(i_k, j_k)` whose `x₀`-exponent in `u^2` is `0`.
  have hgt3_of_four_pairs : ∀ (pts : Fin 4 → ZMod (2 ^ a) × ZMod 2),
      Function.Injective pts →
      (∀ k : Fin 4, (pts k).1 * (1 + r) +
        ((pts k).2.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) + s = 0) →
      3 < gaussFun P := by
    intro pts hpts_inj hpts_zero
    apply hgt3_of_U1_ge4
    let mapP : Fin 4 → U₁ := fun k =>
      let i := (pts k).1
      let j := (pts k).2
      have huC : x₀ ^ i.val * y₀ ^ j.val * g ∉ C := fun hmem =>
        hgC (by
          have h1 := C.mul_mem (C.inv_mem (C.mul_mem (C.pow_mem hx₀C i.val) (C.pow_mem hy₀C j.val))) hmem
          simpa [mul_assoc] using h1)
      have hsq : (x₀ ^ i.val * y₀ ^ j.val * g) ^ 2 = 1 ∨ (x₀ ^ i.val * y₀ ^ j.val * g) ^ 2 = y₀ := by
        rw [hsq_formula i j, hpts_zero k, ZMod.val_zero, pow_zero, one_mul]
        rcases zmod_two_eq_zero_or_one ((i.val : ZMod 2) * δ + t) with h0 | h1
        · left; rw [h0, ZMod.val_zero, pow_zero]
        · right; rw [h1, show (1 : ZMod 2).val = 1 from rfl, pow_one]
      ⟨x₀ ^ i.val * y₀ ^ j.val * g, hmem_U1_of_sq _ huC hsq⟩
    have hmap_inj : Function.Injective mapP := by
      intro k₁ k₂ h
      have h1 := congrArg Subtype.val h
      change x₀ ^ (pts k₁).1.val * y₀ ^ (pts k₁).2.val * g =
        x₀ ^ (pts k₂).1.val * y₀ ^ (pts k₂).2.val * g at h1
      have ⟨hi, hj⟩ := hC_unique _ _ _ _ (mul_right_cancel h1)
      exact hpts_inj (Prod.ext hi hj)
    have hcard := Fintype.card_le_of_injective mapP hmap_inj
    simpa [Fintype.card_fin] using hcard
  have h2h : (2 : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) = 0 := by
    have hcast : (2 : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) =
        ((2 * 2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) := by push_cast; rfl
    rw [hcast, h2a, ZMod.natCast_self]
  have h2q : (2 : ZMod (2 ^ a)) * ((2 ^ (a - 2) : ℕ) : ZMod (2 ^ a)) =
      ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) := by
    have hcast : (2 : ZMod (2 ^ a)) * ((2 ^ (a - 2) : ℕ) : ZMod (2 ^ a)) =
        ((2 * 2 ^ (a - 2) : ℕ) : ZMod (2 ^ a)) := by push_cast; rfl
    rw [hcast, h2a2]
  have hunit_of_odd : ∀ (v : ZMod (2 ^ a)),
      (∃ k : ℕ, v = ((2 * k + 1 : ℕ) : ZMod (2 ^ a))) →
      IsUnit v ∧ v * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) = ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) := by
    rintro v ⟨k, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
        (fun h2 => by omega)).symm
    · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linear_combination (k : ZMod (2 ^ a)) * h2h
  have hgt3_of_one_add_r_eq_two_mul_odd : 2 ∣ s.val → ∀ (v : ZMod (2 ^ a)),
      (∃ k : ℕ, v = ((2 * k + 1 : ℕ) : ZMod (2 ^ a))) →
      1 + r = 2 * v → 3 < gaussFun P := by
    intro hs_even v hv_odd hv_rel
    obtain ⟨hv_unit, hvh⟩ := hunit_of_odd v hv_odd
    set s' := s.val / 2
    have hs_eq : s = ((2 * s' : ℕ) : ZMod (2 ^ a)) := by
      rw [Nat.mul_div_cancel' hs_even, ZMod.natCast_zmod_val]
    have hs_cast : s = (2 : ZMod (2 ^ a)) * (s' : ZMod (2 ^ a)) := by
      rw [hs_eq]; push_cast; rfl
    let vinv : ZMod (2 ^ a) := (hv_unit.unit⁻¹ : (ZMod (2 ^ a))ˣ).val
    have hv_inv : vinv * v = 1 := by
      dsimp only [vinv]; exact_mod_cast Units.inv_mul hv_unit.unit
    let i₀ : ZMod (2 ^ a) := -((s' : ZMod (2 ^ a)) * vinv)
    have hi₀ : i₀ * (1 + r) + s = 0 := by
      rw [hv_rel, hs_cast]
      dsimp only [i₀]
      calc -((s' : ZMod (2 ^ a)) * vinv) * (2 * v) + 2 * (s' : ZMod (2 ^ a))
          = 2 * (s' : ZMod (2 ^ a)) * (1 - vinv * v) := by ring
        _ = 0 := by rw [hv_inv, sub_self, mul_zero]
    let qtr : ZMod (2 ^ a) := ((2 ^ (a - 2) : ℕ) : ZMod (2 ^ a))
    let pts : Fin 4 → ZMod (2 ^ a) × ZMod 2 := fun
      | ⟨0, _⟩ => (i₀, 0)
      | ⟨1, _⟩ => (i₀ + 2 * qtr, 0)
      | ⟨2, _⟩ => (i₀ + qtr, 1)
      | ⟨3, _⟩ => (i₀ + 3 * qtr, 1)
    have hqtr_ne0 : 2 * qtr ≠ 0 := by
      dsimp only [qtr]; rw [h2q]
      intro h0
      have hdvd : 2 ^ a ∣ 2 ^ (a - 1) := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
      omega
    refine hgt3_of_four_pairs pts ?_ ?_
    · intro k₁ k₂ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      fin_cases k₁ <;> fin_cases k₂ <;> dsimp only [pts] at h1 h2 ⊢
      all_goals first
        | exact absurd h2 (by decide)
        | exact absurd (by linear_combination h1 : 2 * qtr = 0) hqtr_ne0
        | exact absurd (by linear_combination -h1 : 2 * qtr = 0) hqtr_ne0
    · intro k
      have hq2 : qtr * (1 + r) = ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) := by
        rw [hv_rel]
        calc qtr * (2 * v) = (2 * qtr) * v := by ring
          _ = v * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) := by dsimp only [qtr]; rw [h2q, mul_comm]
          _ = ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) := hvh
      fin_cases k <;> dsimp only [pts]
      · rw [ZMod.val_zero, Nat.cast_zero, zero_mul, add_zero]; exact hi₀
      · rw [ZMod.val_zero, Nat.cast_zero, zero_mul, add_zero]
        linear_combination hi₀ + 2 * hq2 + h2h
      · rw [show (1 : ZMod 2).val = 1 from rfl, Nat.cast_one, one_mul]
        linear_combination hi₀ + hq2 + h2h
      · rw [show (1 : ZMod 2).val = 1 from rfl, Nat.cast_one, one_mul]
        linear_combination hi₀ + 3 * hq2 + 2 * h2h
  have hmod_of_s_odd : s.val % 2 = 1 → ∃ n ≥ 4, Nonempty (P ≃* ModularPGroup 2 n) := by
    intro hs_odd
    refine ⟨a + 2, by omega, ?_⟩
    have hg_pow_2a : g ^ (2 ^ a) = z := by
      have h2a_eq : 2 ^ a = 2 * 2 ^ (a - 1) := h2a.symm
      rw [h2a_eq, pow_mul, hg2,
        Commute.mul_pow (Commute.pow_pow hx₀y₀ s.val t.val) (2 ^ (a - 1)), ← pow_mul, ← pow_mul]
      have hy1 : y₀ ^ (t.val * 2 ^ (a - 1)) = 1 := by
        obtain ⟨q, hq⟩ := dvd_pow_self 2 (show a - 1 ≠ 0 by omega)
        rw [hq, show t.val * (2 * q) = 2 * (t.val * q) by ring, pow_mul, hy₀_sq, one_pow]
      rw [hy1, mul_one]
      set q := s.val / 2
      have hs_eq : s.val = 2 * q + 1 := by omega
      rw [hs_eq, show (2 * q + 1) * 2 ^ (a - 1) = 2 ^ a * q + 2 ^ (a - 1) by rw [← h2a]; ring,
        pow_add, pow_mul, hx₀_pow, one_pow, one_mul, hx₀_half_eq_z]
    have hg_ord : orderOf g = 2 ^ (a + 1) := by
      obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hP g
      have hg_pow1 : g ^ (2 ^ (a + 1)) = 1 := by
        rw [pow_succ, pow_mul, hg_pow_2a, hz2]
      have hkle : k ≤ a + 1 :=
        (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
          (hk ▸ orderOf_dvd_of_pow_eq_one hg_pow1)
      have hkgt : a < k := by
        by_contra hle
        obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 (show k ≤ a by omega)
        have h1 : g ^ (2 ^ a) = 1 := by
          rw [hq, pow_mul]
          have h := pow_orderOf_eq_one g; rw [hk] at h; rw [h, one_pow]
        exact hz1 (hg_pow_2a.symm.trans h1)
      rw [hk, show k = a + 1 by omega]
    have hy₀_g_conj : y₀ * g * y₀⁻¹ = g * g ^ (2 ^ (a + 1 - 1)) := by
      rw [Nat.add_sub_cancel, hg_pow_2a]
      have hinv : y₀⁻¹ = y₀ := (eq_inv_of_mul_eq_one_left (by simpa [sq] using hy₀_sq)).symm
      have hgy' : g * y₀ = y₀ * g * z := by
        calc g * y₀ = (g * y₀ * g⁻¹) * g := by group
          _ = z * y₀ * g := by rw [hgy₀]
          _ = y₀ * g * z := by
              rw [(Subgroup.mem_center_iff.mp hzZ y₀).symm, mul_assoc,
                (Subgroup.mem_center_iff.mp hzZ g).symm, ← mul_assoc]
      calc y₀ * g * y₀⁻¹ = y₀ * (g * y₀) := by rw [hinv]; group
        _ = y₀ * (y₀ * g * z) := by rw [hgy']
        _ = y₀ ^ 2 * (g * z) := by rw [sq]; group
        _ = g * z := by rw [hy₀_sq, one_mul]
    let fh := mkModularPGroupHom Nat.prime_two (c := a + 1) (by omega) g y₀ hg_ord hy₀_sq hy₀_g_conj
    have hcard_eq : Fintype.card (ModularPGroup 2 (a + 1 + 1)) = Fintype.card P := by
      rw [card_modularPGroup (by omega), hP_eq, hCcard, pow_succ']
    exact ⟨(MulEquiv.ofBijective fh.1
      ((Fintype.bijective_iff_injective_and_card fh.1).mpr ⟨fh.2, hcard_eq⟩)).symm⟩
  -- Now case-split on `δ ∈ {0, 1}`.
  rcases zmod_two_eq_zero_or_one δ with rfl | rfl
  · -- Case `δ = 0`: `r ^ 2 = 1` in `ZMod (2 ^ a)`.
    rw [ZMod.val_zero, Nat.cast_zero, zero_mul, add_zero] at hrel_r
    have hr_cases : (r = 1 ∨ (3 ≤ a ∧ r = 1 + ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)))) ∨
        (r = -1 ∨ (3 ≤ a ∧ r = -1 + ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)))) := by
      by_cases ha_eq2 : a = 2
      · subst ha_eq2
        have h4 : ∀ x : ZMod (2 ^ 2), x ^ 2 = 1 → x = 1 ∨ x = -1 := by
          intro x; rw [← ZMod.natCast_zmod_val x]; have := x.val_lt; interval_cases x.val <;> decide
        rcases h4 r hrel_r with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
      · rcases zmod_two_pow_sq_eq_one_cases (by omega : 3 ≤ a) hrel_r with h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨by omega, h⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨by omega, h⟩)
    rcases hr_cases with hr_pos | hr_neg
    · -- `r = 1` or (`3 ≤ a` and `r = 1 + 2^(a-1)`):
      by_cases hs_even : 2 ∣ s.val
      · left
        rcases hr_pos with hr1 | ⟨ha3, hr2⟩
        · exact hgt3_of_one_add_r_eq_two_mul_odd hs_even 1 ⟨0, by norm_num⟩ (by rw [hr1]; ring)
        · have h2a3 : 2 ^ (a - 2) = 2 * 2 ^ (a - 3) := by
            conv_lhs => rw [show a - 2 = (a - 3) + 1 by omega, pow_succ']
          refine hgt3_of_one_add_r_eq_two_mul_odd hs_even
            (1 + ((2 ^ (a - 2) : ℕ) : ZMod (2 ^ a)))
            ⟨2 ^ (a - 3), by rw [← h2a3]; push_cast; ring⟩ ?_
          rw [hr2]; linear_combination -h2q
      · exact Or.inr (hmod_of_s_odd (by omega))
    · -- `r = -1` or (`3 ≤ a` and `r = -1 + 2^(a-1)`):
      -- Express `r - 1 = 2 * w` with `w` odd, and deduce `2 * s + t.val * 2^(a-1) = 0`.
      have h2_1r : (2 : ZMod (2 ^ a)) * (1 + r) = 0 := by
        rcases hr_neg with hr1 | ⟨_, hr2⟩
        · rw [hr1]; ring
        · rw [hr2]; linear_combination h2h
      have hrel_2s : 2 * s + (t.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) = 0 := by
        have hw_ex : ∃ w : ZMod (2 ^ a),
            (∃ k : ℕ, w = ((2 * k + 1 : ℕ) : ZMod (2 ^ a))) ∧ r - 1 = 2 * w := by
          rcases hr_neg with hr1 | ⟨ha3, hr2⟩
          · refine ⟨-1, ⟨2 ^ (a - 1) - 1, ?_⟩, by rw [hr1]; ring⟩
            have h1 : 1 ≤ 2 ^ (a - 1) := Nat.one_le_pow _ _ (by decide)
            have h2 : 2 * (2 ^ (a - 1) - 1) + 1 = 2 ^ a - 1 := by omega
            rw [h2]
            have h3 : ((2 ^ a - 1 : ℕ) : ZMod (2 ^ a)) + 1 = 0 := by
              have hle : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
              have hcast : ((2 ^ a - 1 : ℕ) : ZMod (2 ^ a)) + 1 =
                  (((2 ^ a - 1) + 1 : ℕ) : ZMod (2 ^ a)) := by push_cast; rfl
              rw [hcast, Nat.sub_add_cancel hle, ZMod.natCast_self]
            linear_combination -h3
          · have h2a3 : 2 ^ (a - 2) = 2 * 2 ^ (a - 3) := by
              conv_lhs => rw [show a - 2 = (a - 3) + 1 by omega, pow_succ']
            refine ⟨-1 + ((2 ^ (a - 2) : ℕ) : ZMod (2 ^ a)),
              ⟨2 ^ (a - 1) + 2 ^ (a - 3) - 1, ?_⟩, ?_⟩
            · have h1 : 1 ≤ 2 ^ (a - 1) := Nat.one_le_pow _ _ (by decide)
              have h2 : 2 * (2 ^ (a - 1) + 2 ^ (a - 3) - 1) + 1 = (2 ^ a - 1) + 2 ^ (a - 2) := by
                omega
              rw [h2]
              have hle : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
              have h3 : ((2 ^ a - 1 : ℕ) : ZMod (2 ^ a)) = -1 := by
                have hcast : ((2 ^ a - 1 : ℕ) : ZMod (2 ^ a)) + 1 =
                    (((2 ^ a - 1) + 1 : ℕ) : ZMod (2 ^ a)) := by push_cast; rfl
                rw [Nat.sub_add_cancel hle, ZMod.natCast_self] at hcast
                linear_combination hcast
              push_cast; rw [h3]
            · rw [hr2]; linear_combination -h2q
        obtain ⟨w, hw_odd, hrw⟩ := hw_ex
        obtain ⟨hw_unit, hwh⟩ := hunit_of_odd w hw_odd
        let winv : ZMod (2 ^ a) := (hw_unit.unit⁻¹ : (ZMod (2 ^ a))ˣ).val
        have hw_inv : winv * w = 1 := by
          dsimp only [winv]; exact_mod_cast Units.inv_mul hw_unit.unit
        have hst := hrel_st.1
        rw [hrw] at hst
        have hmul : w * (2 * s + (t.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a))) = 0 := by
          linear_combination hst + (t.val : ZMod (2 ^ a)) * hwh
        calc 2 * s + (t.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a))
            = (winv * w) * (2 * s + (t.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a))) := by
              rw [hw_inv, one_mul]
          _ = winv * (w * (2 * s + (t.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)))) := by
              ring
          _ = 0 := by rw [hmul, mul_zero]
      rcases zmod_two_eq_zero_or_one t with rfl | rfl
      · -- `t = 0`: `2 * s = 0` ⇒ `s ∈ {0, 2^(a-1)}`, giving 4 pairs in `U₁`.
        left
        rw [ZMod.val_zero, Nat.cast_zero, zero_mul, add_zero] at hrel_2s
        have hs_cases : s = 0 ∨ s = ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) := by
          set sv := s.val
          have hdvd : 2 ^ a ∣ 2 * sv := by
            have h0 : ((2 * sv : ℕ) : ZMod (2 ^ a)) = 0 := by
              rw [Nat.cast_mul, Nat.cast_ofNat]
              change (2 : ZMod (2 ^ a)) * (s.val : ZMod (2 ^ a)) = 0
              rw [ZMod.natCast_zmod_val]; exact hrel_2s
            exact (ZMod.natCast_eq_zero_iff _ _).mp h0
          have hdvd2 : 2 ^ (a - 1) ∣ sv := by
            rw [← h2a] at hdvd
            exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
          obtain ⟨q, hq⟩ := hdvd2
          have hlt : sv < 2 ^ a := s.val_lt
          have hq_cases : q = 0 ∨ q = 1 := by
            have : 2 ^ (a - 1) * q < 2 ^ (a - 1) * 2 := by rw [← hq]; omega
            have : q < 2 := (Nat.mul_lt_mul_left (pow_pos (by decide) _)).mp this
            omega
          rcases hq_cases with rfl | rfl
          · left; exact (ZMod.val_eq_zero s).mp (by omega)
          · right
            rw [← ZMod.natCast_zmod_val s]
            change (sv : ZMod (2 ^ a)) = _
            rw [hq, mul_one]
        let j₀ : ZMod 2 := if s = 0 then 0 else 1
        have hj₀_s : (j₀.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) + s = 0 := by
          dsimp only [j₀]
          rcases hs_cases with hs0 | hs2
          · simp [hs0, ZMod.val_zero]
          · have hsne : s ≠ 0 := by
              rw [hs2]
              intro h0
              have hdvd : 2 ^ a ∣ 2 ^ (a - 1) := (ZMod.natCast_eq_zero_iff _ _).mp h0
              have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
              omega
            simp only [hsne, ↓reduceIte]
            rw [show (1 : ZMod 2).val = 1 from rfl, Nat.cast_one, one_mul, hs2]
            linear_combination h2h
        by_cases ha_eq2 : a = 2
        · subst ha_eq2
          have hr_m1 : r = -1 := by
            rcases hr_neg with h | ⟨h3, _⟩
            · exact h
            · omega
          have h1r0 : (1 : ZMod (2 ^ 2)) + r = 0 := by rw [hr_m1]; ring
          refine hgt3_of_four_pairs (fun k : Fin 4 => ((k.val : ZMod (2 ^ 2)), j₀)) ?_ ?_
          · intro k₁ k₂ h
            have h1 := congrArg (fun q => q.1.val) h
            rw [ZMod.val_natCast_of_lt k₁.isLt, ZMod.val_natCast_of_lt k₂.isLt] at h1
            exact Fin.ext h1
          · intro k
            rw [h1r0, mul_zero, zero_add]
            exact hj₀_s
        · have ha3 : 3 ≤ a := by omega
          have h8le : 8 ≤ 2 ^ a := by
            calc 8 = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha3
          refine hgt3_of_four_pairs (fun k : Fin 4 => (((2 * k.val : ℕ) : ZMod (2 ^ a)), j₀)) ?_ ?_
          · intro k₁ k₂ h
            have h1 := congrArg (fun q => q.1.val) h
            rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
            exact Fin.ext (by omega)
          · intro k
            have hi : ((2 * k.val : ℕ) : ZMod (2 ^ a)) * (1 + r) = 0 := by
              push_cast
              calc (2 : ZMod (2 ^ a)) * (k.val : ZMod (2 ^ a)) * (1 + r)
                  = (k.val : ZMod (2 ^ a)) * (2 * (1 + r)) := by ring
                _ = 0 := by rw [h2_1r, mul_zero]
            rw [hi, zero_add]
            exact hj₀_s
      · -- `t = 1`: `2 * s = 2^(a-1)` in `ZMod (2 ^ a)`.
        rw [show (1 : ZMod 2).val = 1 from rfl, Nat.cast_one, one_mul] at hrel_2s
        have h2s_eq : 2 * s = ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) := by
          linear_combination hrel_2s - h2h
        by_cases ha_eq2 : a = 2
        · subst ha_eq2
          have hs_odd : s.val % 2 = 1 := by
            by_contra heven
            have h2d : 2 ∣ s.val := Nat.dvd_of_mod_eq_zero (by omega)
            obtain ⟨q, hq⟩ := h2d
            have h0 : (2 : ZMod (2 ^ 2)) * s = 0 := by
              rw [← ZMod.natCast_zmod_val s, hq]
              have hcast : (2 : ZMod (2 ^ 2)) * ((2 * q : ℕ) : ZMod (2 ^ 2)) =
                  ((4 * q : ℕ) : ZMod (2 ^ 2)) := by push_cast; ring
              rw [hcast, show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.cast_mul, ZMod.natCast_self, zero_mul]
            rw [h0] at h2s_eq
            exact absurd h2s_eq (by decide)
          exact Or.inr (hmod_of_s_odd hs_odd)
        · -- `3 ≤ a`: `|P| ≥ 32`, and EVERY `u ∉ C` satisfies `orderOf u = 8 ∧ u ^ 4 = z`.
          left
          have ha3 : 3 ≤ a := by omega
          have hP32 : 32 ≤ Fintype.card P := by
            rw [hP_eq, hCcard]
            have h16 : 16 ≤ 2 ^ (a + 1) := by
              calc 16 = 2 ^ 4 := by norm_num
                _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hu_ord8 : ∀ u : P, u ∉ C → orderOf u = 8 ∧ u ^ 4 = z := by
            intro u huC
            have hugC : u * g⁻¹ ∈ C := by
              have hq_card : Fintype.card (P ⧸ C) = 2 := by
                rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]; exact hidx2
              have hq_u : QuotientGroup.mk' C u ≠ 1 := fun h =>
                huC ((QuotientGroup.eq_one_iff u).mp h)
              have hq_g : QuotientGroup.mk' C g ≠ 1 := fun h =>
                hgC ((QuotientGroup.eq_one_iff g).mp h)
              have hq_eq : QuotientGroup.mk' C u = QuotientGroup.mk' C g := by
                by_contra hne
                let f3 : Fin 3 → P ⧸ C := fun
                  | ⟨0, _⟩ => 1
                  | ⟨1, _⟩ => QuotientGroup.mk' C u
                  | ⟨2, _⟩ => QuotientGroup.mk' C g
                have hf3_inj : Function.Injective f3 := by
                  intro k₁ k₂ h
                  fin_cases k₁ <;> fin_cases k₂ <;> dsimp only [f3] at h ⊢
                  all_goals first
                    | exact absurd h.symm hq_u
                    | exact absurd h hq_u
                    | exact absurd h.symm hq_g
                    | exact absurd h hq_g
                    | exact absurd h hne
                    | exact absurd h.symm hne
                have h3le := Fintype.card_le_of_injective f3 hf3_inj
                simp [hq_card] at h3le
              have h1 : QuotientGroup.mk' C (u * g⁻¹) = 1 := by
                rw [map_mul, map_inv, hq_eq, mul_inv_cancel]
              exact (QuotientGroup.eq_one_iff _).mp h1
            obtain ⟨i, j, hij⟩ := hC_repr (u * g⁻¹) hugC
            have hu_eq : u = x₀ ^ i.val * y₀ ^ j.val * g := by
              calc u = (u * g⁻¹) * g := by group
                _ = x₀ ^ i.val * y₀ ^ j.val * g := by rw [hij]
            set e : ZMod (2 ^ a) :=
              i * (1 + r) + (j.val : ZMod (2 ^ a)) * ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) + s
            have hu2 : u ^ 2 = x₀ ^ e.val * y₀ := by
              rw [hu_eq, hsq_formula i j]
              simp only [mul_zero, zero_add, show (1 : ZMod 2).val = 1 from rfl, pow_one]
              rfl
            have hu4 : u ^ 4 = z := by
              have h2e : 2 * e = ((2 ^ (a - 1) : ℕ) : ZMod (2 ^ a)) := by
                dsimp only [e]
                linear_combination i * h2_1r + (j.val : ZMod (2 ^ a)) * h2h + h2s_eq
              have h4 : u ^ 4 = x₀ ^ (2 * e).val := by
                calc u ^ 4 = (u ^ 2) ^ 2 := by rw [← pow_mul]
                  _ = (x₀ ^ e.val * y₀) ^ 2 := by rw [hu2]
                  _ = x₀ ^ (e.val * 2) * y₀ ^ 2 := by
                      rw [Commute.mul_pow (Commute.pow_left hx₀y₀ e.val) 2, ← pow_mul]
                  _ = x₀ ^ (2 * e.val) := by rw [hy₀_sq, mul_one, mul_comm e.val 2]
                  _ = x₀ ^ (2 * e).val := by
                      have hcast : 2 * e = ((2 * e.val : ℕ) : ZMod (2 ^ a)) := by
                        push_cast [ZMod.natCast_zmod_val]; rfl
                      rw [hcast, ZMod.val_natCast, pow_mod_of_pow_eq_one hx₀_pow]
              have hlt : 2 ^ (a - 1) < 2 ^ a := Nat.pow_lt_pow_right (by decide) (by omega)
              rw [h4, h2e, ZMod.val_natCast_of_lt hlt, hx₀_half_eq_z]
            refine ⟨?_, hu4⟩
            obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hP u
            have hu8 : u ^ (2 ^ 3) = 1 := by
              rw [show (2 ^ 3 : ℕ) = 4 * 2 by norm_num, pow_mul, hu4, hz2]
            have hkle : k ≤ 3 :=
              (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
                (hk ▸ orderOf_dvd_of_pow_eq_one hu8)
            have hkgt : 2 < k := by
              by_contra hle
              obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 (show k ≤ 2 by omega)
              have h1 : u ^ 4 = 1 := by
                rw [show (4 : ℕ) = 2 ^ 2 by norm_num, hq, pow_mul]
                have h := pow_orderOf_eq_one u; rw [hk] at h; rw [h, one_pow]
              exact hz1 (hu4.symm.trans h1)
            rw [hk, show k = 3 by omega]; norm_num
          have hsum := cyclic_center_normal_kleinFour_orderEight_bound hP hnc_comm E ⟨eE⟩ hidx2 hP32
            z y hzZ hz_ord hy2 (fun u hu => huy u y hu hyE hy_not_z) hu_ord8
          exact hgt3_of_nc (by omega)
  · -- Case `δ = 1`: `r ^ 2 + 2 ^ (a - 1) = 1` in `ZMod (2 ^ a)` and `2 ∣ s.val`.
    left
    rw [show (1 : ZMod 2).val = 1 from rfl, Nat.cast_one, one_mul] at hrel_r
    have hs_even : 2 ∣ s.val := by
      have h0 : (s.val : ZMod 2) = 0 := by simpa using hrel_st.2
      exact (ZMod.natCast_eq_zero_iff s.val 2).mp h0
    rcases zmod_two_pow_delta_one_four_pairs ha2 hrodd hrel_r hrel_st.1 with
      ⟨v, hv_odd, hv_rel⟩ | ⟨pts, hpts_inj, hpts_zero⟩
    · exact hgt3_of_one_add_r_eq_two_mul_odd hs_even v hv_odd hv_rel
    · exact hgt3_of_four_pairs pts hpts_inj hpts_zero

/-- Classification of finite non-abelian `2`-groups with cyclic center and normal `V_4`:
either `3 < gaussFun P` or `∃ n ≥ 4, P ≃* ModularPGroup 2 n`. -/
private theorem cyclic_center_normal_kleinFour_case {P : Type*} [Group P] [Fintype P]
    (hP : IsPGroup 2 P) (hnc_comm : ¬ IsMulCommutative P) (hZcyc : IsCyclic (Subgroup.center P))
    (E : Subgroup P) [hEnorm : E.Normal]
    (hE : Nonempty (E ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) :
    3 < gaussFun P ∨ ∃ n ≥ 4, Nonempty (P ≃* ModularPGroup 2 n) := by
  classical
  obtain ⟨eE⟩ := hE
  let C : Subgroup P := Subgroup.centralizer (E : Set P)
  have hEcomm : IsMulCommutative E := isMulCommutative_of_mulEquiv eE.symm inferInstance
  have hEC : E ≤ C := fun x hx w hw => congrArg Subtype.val (hEcomm.is_comm.comm ⟨w, hw⟩ ⟨x, hx⟩)
  have hEcard : Nat.card E = 4 := by
    rw [Nat.card_congr eE.toEquiv, Nat.card_eq_fintype_card]; decide
  have hEne : E ≠ ⊥ := fun h => by rw [h, Subgroup.card_bot] at hEcard; omega
  have hEnc : ¬ IsCyclic E := fun hc =>
    not_isCyclic_zmod_pow_mul_zmod Nat.prime_two le_rfl ((isCyclic_iff_of_mulEquiv eE).mp hc)
  -- Show `[P : C] = 2`.
  have hidx2 : C.index = 2 := by
    have hdvd_aut : C.index ∣ Nat.card (MulAut E) := index_centralizer_dvd_card_mulAut E
    let eFin2 : (Fin 2 → Multiplicative (ZMod 2)) ≃*
        Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
      { toFun := fun f => (f 0, f 1)
        invFun := fun q i => if i = 0 then q.1 else q.2
        left_inv := fun f => funext fun i => by fin_cases i <;> rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    have haut : Nat.card (MulAut E) = 6 := by
      rw [card_mulAut_congr (eE.trans eFin2.symm), card_mulAut_fin_zmod (p := 2) (r := 2) Nat.prime_two]
      decide
    rw [haut] at hdvd_aut
    obtain ⟨k, hk⟩ := hP.index C
    have hk_ne0 : k ≠ 0 := by
      intro hk0
      rw [hk0, pow_zero] at hk
      have hCtop : C = ⊤ := Subgroup.index_eq_one.mp hk
      have hEZ : E ≤ Subgroup.center P := by
        intro x hx; rw [Subgroup.mem_center_iff]; intro g
        exact ((hCtop ▸ trivial : g ∈ C) x hx).symm
      have hEsub : IsCyclic (E.subgroupOf (Subgroup.center P)) := inferInstance
      exact hEnc ((isCyclic_iff_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hEZ)).mp hEsub)
    have hk_le1 : k ≤ 1 := by
      by_contra hge2
      have h4 : 4 ∣ 6 := (Nat.pow_dvd_pow 2 (show 2 ≤ k by omega)).trans (hk ▸ hdvd_aut)
      exact absurd h4 (by decide)
    have hk1 : k = 1 := by omega
    rw [hk, hk1, pow_one]
  have hP_eq : Fintype.card P = 2 * Fintype.card C := by
    rw [← Nat.card_eq_fintype_card (α := P), ← Nat.card_eq_fintype_card (α := C),
      ← hidx2, mul_comm, Subgroup.card_mul_index C]
  -- Pick `z ∈ E ∩ Z(P)` of order `2` and `y ∈ E \ ⟨z⟩`.
  obtain ⟨z, hzE, hzZ, hz_ord⟩ := exists_central_orderOf_prime_of_normal Nat.prime_two hP E hEne
  have hz2 : z ^ 2 = 1 := by have h := pow_orderOf_eq_one z; rwa [hz_ord] at h
  have hz1 : z ≠ 1 := fun h => by rw [h, orderOf_one] at hz_ord; omega
  have hE_pow2 : ∀ w ∈ E, w ^ 2 = 1 := by
    intro w hw
    have h1 : (eE ⟨w, hw⟩) ^ 2 = 1 := by
      apply Prod.ext <;>
      · apply Multiplicative.toAdd.injective
        simp [zmod_two_add_self, two_mul]
    have h2 : eE (⟨w, hw⟩ ^ 2) = eE 1 := by rw [map_pow, h1, map_one]
    exact congrArg Subtype.val (eE.injective h2)
  have hex_y : ∃ y ∈ E, y ∉ Subgroup.zpowers z := by
    by_contra hall; push Not at hall
    have hcard := Subgroup.card_le_of_le (hall : E ≤ Subgroup.zpowers z)
    rw [hEcard, Nat.card_zpowers, hz_ord] at hcard; omega
  obtain ⟨y, hyE, hy_not_z⟩ := hex_y
  have hy2 : y ^ 2 = 1 := hE_pow2 y hyE
  have hE_elems : ∀ w ∈ E, w = 1 ∨ w = z ∨ w = y ∨ w = y * z := by
    have hS : ({1, z, y, y * z} : Finset P).card = 4 := by
      have hy1 : y ≠ 1 := fun h => hy_not_z (h ▸ (Subgroup.zpowers z).one_mem)
      have hyz : y ≠ z := fun h => hy_not_z (h ▸ Subgroup.mem_zpowers z)
      have hyz1 : y * z ≠ 1 := fun h => hy_not_z (by
        have hy_eq : y = z := by
          calc y = (y * z) * z := by rw [mul_assoc, ← sq, hz2, mul_one]
            _ = z := by rw [h, one_mul]
        exact hy_eq ▸ Subgroup.mem_zpowers z)
      have hyzz : y * z ≠ z := fun h => hy1 (mul_right_cancel (by simpa using h : y * z = 1 * z))
      have hyzy : y * z ≠ y := fun h => hz1 (mul_left_cancel (by simpa using h : y * z = y * 1))
      simp [hz1.symm, hy1.symm, hyz.symm, hyz1.symm, hyzz.symm, hyzy.symm]
    have hsub : ({1, z, y, y * z} : Finset P) ⊆ Finset.univ.filter (· ∈ E) := by
      intro w hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact E.one_mem
      · exact hzE
      · exact hyE
      · exact E.mul_mem hyE hzE
    have hfeq : ({1, z, y, y * z} : Finset P) = Finset.univ.filter (· ∈ E) := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [hS, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hEcard]
    intro w hw
    have hmem : w ∈ ({1, z, y, y * z} : Finset P) := by
      rw [hfeq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hw⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  have huy : ∀ (u : P) (w : P), u ∉ C → w ∈ E → w ∉ Subgroup.zpowers z → u * w * u⁻¹ = w * z := by
    intro u w huC hwE hw_not_z
    have hw_ne1 : w ≠ 1 := fun h => hw_not_z (h ▸ (Subgroup.zpowers z).one_mem)
    have hw_nez : w ≠ z := fun h => hw_not_z (h ▸ Subgroup.mem_zpowers z)
    have hconjE : u * w * u⁻¹ ∈ E := hEnorm.conj_mem w hwE u
    have hneq_w : u * w * u⁻¹ ≠ w := by
      intro heq
      apply huC
      intro v hvE
      have huw : w * u = u * w := by
        calc w * u = (u * w * u⁻¹) * u := by rw [heq]
          _ = u * w := by group
      have huz : z * u = u * z := (Subgroup.mem_center_iff.mp hzZ u).symm
      have hv_cases : v = 1 ∨ v = z ∨ v = w ∨ v = w * z := by
        rcases hE_elems w hwE with rfl | rfl | rfl | rfl
        · exact absurd rfl hw_ne1
        · exact absurd rfl hw_nez
        · exact hE_elems v hvE
        · rcases hE_elems v hvE with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · right; right; right; rw [mul_assoc, ← sq, hz2, mul_one]
          · right; right; left; rfl
      rcases hv_cases with rfl | rfl | rfl | rfl
      · simp
      · exact huz
      · exact huw
      · calc (w * z) * u = w * (z * u) := by group
          _ = w * (u * z) := by rw [huz]
          _ = (w * u) * z := by group
          _ = u * (w * z) := by rw [huw]; group
    have hneq_1 : u * w * u⁻¹ ≠ 1 := fun h => hw_ne1 (by
      calc w = u⁻¹ * (u * w * u⁻¹) * u := by group
        _ = 1 := by rw [h]; group)
    have hneq_z : u * w * u⁻¹ ≠ z := fun h => hw_nez (by
      calc w = u⁻¹ * (u * w * u⁻¹) * u := by group
        _ = u⁻¹ * z * u := by rw [h]
        _ = z := by rw [Subgroup.mem_center_iff.mp hzZ u⁻¹]; group)
    rcases hE_elems w hwE with rfl | rfl | rfl | rfl
    · exact absurd rfl hw_ne1
    · exact absurd rfl hw_nez
    · rcases hE_elems _ hconjE with h | h | h | h
      · exact absurd h hneq_1
      · exact absurd h hneq_z
      · exact absurd h hneq_w
      · exact h
    · rcases hE_elems _ hconjE with h | h | h | h
      · exact absurd h hneq_1
      · exact absurd h hneq_z
      · rw [h, mul_assoc, ← sq, hz2, mul_one]
      · exact absurd h hneq_w
  -- Apply Master Inequality.
  have hmaster := cyclic_center_normal_kleinFour_master_bound hP E ⟨eE⟩ hidx2 z y hzE hyE hzZ
    hz_ord hy2 hy_not_z (fun u hu => huy u y hu hyE hy_not_z)
  -- Helper: `2 * |P| < noncyclicGaussSum P → 3 < gaussFun P`.
  have hgt3_of_nc : 2 * Fintype.card P < noncyclicGaussSum P → 3 < gaussFun P := by
    intro hlt
    rw [gaussFun_eq_one_add]
    have hP_pos : (0 : ℚ) < (Fintype.card P : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    have hq : (2 : ℚ) * (Fintype.card P : ℚ) < (noncyclicGaussSum P : ℚ) := by exact_mod_cast hlt
    have hdiv : (2 : ℚ) < (noncyclicGaussSum P : ℚ) / (Fintype.card P : ℚ) := (lt_div_iff₀ hP_pos).mpr hq
    linarith
  -- Non-abelian `C`: `S_nonab(C) ≥ |Aut(C)| ≥ 4 ⇒ S_nc(P) ≥ 2|P| + 2 ⇒ f(P) > 3`.
  by_cases hCcomm : IsMulCommutative C
  swap
  · left
    apply hgt3_of_nc
    have htop_mem : (⊤ : Subgroup C) ∈
        Finset.univ.filter (fun K : Subgroup C => ¬ IsCyclic K ∧ ¬ IsMulCommutative K) := by
      rw [Finset.mem_filter]
      have htop_nc : ¬ IsMulCommutative (⊤ : Subgroup C) := fun hc =>
        hCcomm (isMulCommutative_of_mulEquiv Subgroup.topEquiv hc)
      exact ⟨Finset.mem_univ _, fun hcyc => htop_nc inferInstance, htop_nc⟩
    have h4 : 4 ≤ ∑ K ∈ Finset.univ.filter (fun K : Subgroup C => ¬ IsCyclic K ∧ ¬ IsMulCommutative K),
        Nat.card (MulAut K) := by
      have h1 := Finset.single_le_sum (f := fun K : Subgroup C => Nat.card (MulAut K))
        (fun _ _ => Nat.zero_le _) htop_mem
      have h2 : 4 ≤ Nat.card (MulAut (⊤ : Subgroup C)) := by
        rw [card_mulAut_congr Subgroup.topEquiv]
        exact four_le_card_mulAut_of_not_comm hCcomm
      exact h2.trans h1
    have h2 := hmaster.2
    change 2 * Fintype.card P - 2 +
        (∑ K ∈ Finset.univ.filter (fun K : Subgroup C => ¬ IsCyclic K ∧ ¬ IsMulCommutative K),
          Nat.card (MulAut K)) + _ ≤ noncyclicGaussSum P at h2
    have hPpos : 1 ≤ Fintype.card P := Fintype.card_pos
    omega
  -- Abelian `C`.
  -- First, if `gaussFun C ≥ 7 / 2`, then `5 * |C| ≤ 2 * S_nc(C)`, plus `hmaster.1` (`+ 2*|C|`) gives `9*|C| ≤ 2*S_nc(P)`.
  by_cases hClt : gaussFun C < 7 / 2
  swap
  · left
    apply hgt3_of_nc
    have hCge : (7 : ℚ) / 2 ≤ gaussFun C := not_lt.mp hClt
    rw [gaussFun_eq_one_add] at hCge
    have hC_pos : (0 : ℚ) < (Fintype.card C : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    have h5 : (5 : ℚ) / 2 ≤ (noncyclicGaussSum C : ℚ) / (Fintype.card C : ℚ) := by linarith
    have h5' : (5 : ℚ) * (Fintype.card C : ℚ) ≤ 2 * (noncyclicGaussSum C : ℚ) := by
      have := (le_div_iff₀ hC_pos).mp h5; linarith
    have h5nat : 5 * Fintype.card C ≤ 2 * noncyclicGaussSum C := by exact_mod_cast h5'
    have hCpos_nat : 0 < Fintype.card C := Fintype.card_pos
    have h1 := hmaster.1
    change noncyclicGaussSum C + Fintype.card P ≤ noncyclicGaussSum P at h1
    omega
  -- So `C` is noncyclic abelian `2`-group with `gaussFun C < 7 / 2`, hence `C ≃* Z_{2^a} × Z_2` (`a ≥ 1`).
  have hCnc : ¬ IsCyclic C := fun hc =>
    hEnc ((isCyclic_iff_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hEC)).mp inferInstance)
  have hCclass := abelian_pgroup_gaussFun_lt_seven_halves Nat.prime_two (hP.to_subgroup C) hCcomm hClt
  rcases hCclass with hCcyc | ⟨-, a, ha1, ⟨eC_inv⟩⟩
  · exact absurd hCcyc hCnc
  let eC : Multiplicative (ZMod (2 ^ a)) × Multiplicative (ZMod 2) ≃* C := eC_inv.symm
  have : NeZero (2 ^ a) := ⟨pow_ne_zero a (by decide)⟩
  have hCcard : Fintype.card C = 2 ^ (a + 1) := by
    rw [← Fintype.card_congr eC.toEquiv]
    simp [ZMod.card, pow_succ]
  -- If `a = 1`, `|P| = 8` and `P ≃* DihedralGroup 4`, giving `7/2 ≤ gaussFun P`.
  by_cases ha_eq1 : a = 1
  · subst ha_eq1
    left
    have hP8 : Fintype.card P = 2 ^ 3 := by rw [hP_eq, hCcard]; norm_num
    have hCE : E = C := Subgroup.eq_of_le_of_card_ge hEC (by
      rw [hEcard, Nat.card_eq_fintype_card, hCcard]; norm_num)
    have hex_g : ∃ g : P, g ∉ C := by
      by_contra hall; push Not at hall
      have hCtop : C = ⊤ := eq_top_iff.mpr fun g _ => hall g
      have h1 := Subgroup.index_eq_one.mpr hCtop
      omega
    obtain ⟨g, hgC⟩ := hex_g
    have hg2C : g ^ 2 ∈ C := by
      have hq : (QuotientGroup.mk' C g) ^ 2 = 1 := by
        have h := pow_card_eq_one (x := QuotientGroup.mk' C g)
        have hc : Fintype.card (P ⧸ C) = 2 := by
          rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]; exact hidx2
        rwa [hc] at h
      rw [← map_pow] at hq
      exact (QuotientGroup.eq_one_iff (g ^ 2)).mp hq
    have hg2E : g ^ 2 ∈ E := hCE.symm ▸ hg2C
    have hgy : g * y * g⁻¹ = y * z := huy g y hgC hyE hy_not_z
    have hg2_cases : g ^ 2 = 1 ∨ g ^ 2 = z := by
      rcases hE_elems (g ^ 2) hg2E with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have hc : g * (g ^ 2) * g⁻¹ = g ^ 2 := by group
        rw [h, hgy] at hc
        exact hz1 (mul_left_cancel (hc.trans (mul_one y).symm))
      · exfalso
        have hc : g * (g ^ 2) * g⁻¹ = g ^ 2 := by group
        rw [h, huy g (y * z) hgC (E.mul_mem hyE hzE) (by
          rintro ⟨k, hk⟩
          exact hy_not_z (by
            have h1 := (Subgroup.zpowers z).mul_mem ⟨k, hk⟩
              ((Subgroup.zpowers z).inv_mem (Subgroup.mem_zpowers z))
            simpa using h1))] at hc
        exact hz1 (mul_left_cancel (hc.trans (mul_one (y * z)).symm))
    have hD8_iso : Nonempty (P ≃* DihedralGroup (2 ^ (3 - 1))) := by
      rcases hg2_cases with hg2_1 | hg2_z
      · have hgy_sq : (g * y) ^ 2 = z := by
          calc (g * y) ^ 2 = (g * y * g⁻¹) * g ^ 2 * y := by simp only [sq]; group
            _ = y * z * 1 * y := by rw [hgy, hg2_1]
            _ = y ^ 2 * z := by
                rw [mul_one, sq, mul_assoc, (Subgroup.mem_center_iff.mp hzZ y).symm, ← mul_assoc]
            _ = z := by rw [hy2, one_mul]
        have hgy_ord : orderOf (g * y) = 2 ^ 2 := by
          rw [show (2 ^ 2 : ℕ) = 4 by norm_num, orderOf_eq_iff (by decide : 0 < 4)]
          refine ⟨by change (g * y) ^ (2 * 2) = 1; rw [pow_mul, hgy_sq, hz2], ?_⟩
          intro k hk4 hk0 hpow
          interval_cases k
          · rw [pow_one] at hpow
            exact hgC ((eq_inv_of_mul_eq_one_left hpow) ▸ C.inv_mem (hEC hyE))
          · exact hz1 (hgy_sq.symm.trans hpow)
          · have h1 : g * y = 1 := by
              have h4 : (g * y) ^ 4 = 1 := by
                change (g * y) ^ (2 * 2) = 1; rw [pow_mul, hgy_sq, hz2]
              calc g * y = ((g * y) ^ 3)⁻¹ * (g * y) ^ 4 := by group
                _ = 1 := by rw [hpow, h4, inv_one, one_mul]
            exact hgC ((eq_inv_of_mul_eq_one_left h1) ▸ C.inv_mem (hEC hyE))
        have hg_not : g ∉ Subgroup.zpowers (g * y) := by
          rintro ⟨k, hk⟩
          change (g * y) ^ k = g at hk
          have h4 : (g * y) ^ 4 = 1 := by
            change (g * y) ^ (2 * 2) = 1; rw [pow_mul, hgy_sq, hz2]
          rw [zpow_eq_pow_zmod_val_aux h4 k] at hk
          have hlt := (k : ZMod 4).val_lt
          interval_cases (k : ZMod 4).val
          · rw [pow_zero] at hk; exact hgC (hk ▸ C.one_mem)
          · rw [pow_one] at hk
            exact hy_not_z ((mul_left_cancel (hk.trans (mul_one g).symm)) ▸ (Subgroup.zpowers z).one_mem)
          · rw [hgy_sq] at hk; exact hgC (hk ▸ hEC hzE)
          · have h3 : (g * y) ^ 3 = g * (y * z) := by
              calc (g * y) ^ 3 = (g * y) * (g * y) ^ 2 := by group
                _ = g * (y * z) := by rw [hgy_sq]; group
            rw [h3] at hk
            have hyz1 : y * z = 1 := mul_left_cancel (hk.trans (mul_one g).symm)
            exact hy_not_z ((by
              calc y = (y * z) * z := by rw [mul_assoc, ← sq, hz2, mul_one]
                _ = z := by rw [hyz1, one_mul]) ▸ Subgroup.mem_zpowers z)
        have hconj : g * (g * y) * g⁻¹ = (g * y)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          calc (g * (g * y) * g⁻¹) * (g * y) = g ^ 2 * y ^ 2 := by rw [sq, sq]; group
            _ = 1 := by rw [hg2_1, hy2, one_mul]
        exact ⟨(mulEquivDihedralTwoPow (m := 2) le_rfl hP8 (g * y) g hgy_ord hg_not hg2_1 hconj).symm⟩
      · have hg_ord : orderOf g = 2 ^ 2 := by
          rw [show (2 ^ 2 : ℕ) = 4 by norm_num, orderOf_eq_iff (by decide : 0 < 4)]
          refine ⟨by change g ^ (2 * 2) = 1; rw [pow_mul, hg2_z, hz2], ?_⟩
          intro k hk4 hk0 hpow
          interval_cases k
          · rw [pow_one] at hpow; exact hgC (hpow ▸ C.one_mem)
          · exact hz1 (hg2_z.symm.trans hpow)
          · have h1 : g = 1 := by
              have h4 : g ^ 4 = 1 := by change g ^ (2 * 2) = 1; rw [pow_mul, hg2_z, hz2]
              calc g = (g ^ 3)⁻¹ * g ^ 4 := by group
                _ = 1 := by rw [hpow, h4, inv_one, one_mul]
            exact hgC (h1 ▸ C.one_mem)
        have hy_not_g : y ∉ Subgroup.zpowers g := by
          rintro ⟨k, hk⟩
          change g ^ k = y at hk
          have h4 : g ^ 4 = 1 := by change g ^ (2 * 2) = 1; rw [pow_mul, hg2_z, hz2]
          rw [zpow_eq_pow_zmod_val_aux h4 k] at hk
          have hlt := (k : ZMod 4).val_lt
          interval_cases (k : ZMod 4).val
          · rw [pow_zero] at hk; exact hy_not_z (hk ▸ (Subgroup.zpowers z).one_mem)
          · rw [pow_one] at hk; exact hgC (hk ▸ hEC hyE)
          · rw [hg2_z] at hk; exact hy_not_z (hk ▸ Subgroup.mem_zpowers z)
          · have h3 : g ^ 3 = g * z := by
              calc g ^ 3 = g * g ^ 2 := by group
                _ = g * z := by rw [hg2_z]
            rw [h3] at hk
            have hg_eq : g = y * z := by
              calc g = (g * z) * z := by rw [mul_assoc, ← sq, hz2, mul_one]
                _ = y * z := by rw [hk]
            exact hgC (hg_eq ▸ hEC (E.mul_mem hyE hzE))
        have hconj : y * g * y⁻¹ = g⁻¹ := by
          have hy_inv : y⁻¹ = y := (eq_inv_of_mul_eq_one_left (by simpa [sq] using hy2)).symm
          have hgy' : g * y = y * g * z := by
            calc g * y = (g * y * g⁻¹) * g := by group
              _ = y * z * g := by rw [hgy]
              _ = y * g * z := by rw [mul_assoc, (Subgroup.mem_center_iff.mp hzZ g).symm, ← mul_assoc]
          have hyg : y * g * y⁻¹ = g * z := by
            calc y * g * y⁻¹ = y * (g * y) := by rw [hy_inv]; group
              _ = y * (y * g * z) := by rw [hgy']
              _ = y ^ 2 * (g * z) := by rw [sq]; group
              _ = g * z := by rw [hy2, one_mul]
          rw [hyg]
          apply eq_inv_of_mul_eq_one_left
          calc g * z * g = g * g ^ 2 * g := by rw [hg2_z]
            _ = (g ^ 2) ^ 2 := by group
            _ = 1 := by rw [hg2_z, hz2]
        exact ⟨(mulEquivDihedralTwoPow (m := 2) le_rfl hP8 g y hg_ord hy_not_g hy2 hconj).symm⟩
    obtain ⟨eD⟩ := hD8_iso
    have hge := gaussFun_dihedral_two_pow_ge (n := 3) le_rfl
    rw [← gaussFun_congr eD] at hge
    linarith
  -- Now `a ≥ 2`: extract aligned generators of `C ≃* Z_{2^a} × Z_2` and classify the extension.
  have ha2 : 2 ≤ a := by omega
  obtain ⟨x₀, y₀, hx₀C, hy₀C, hx₀_ord, hy₀_sq, hx₀y₀, hC_repr, hC_unique, hx₀_half_eq_z,
    hy₀E_mem, hy₀E_notz⟩ :=
    cyclic_center_normal_kleinFour_generators hZcyc E hEcard hEC z hzE hzZ hz2 hz1 hE_pow2
      hCcomm ha2 eC
  exact cyclic_center_normal_kleinFour_abelian_C_case hP hnc_comm E eE hEC hidx2 hP_eq z y hzE hyE
    hzZ hz_ord hz2 hz1 hy2 hy_not_z huy hmaster.2 hCcomm ha2 hCcard x₀ y₀ hx₀C hy₀C hx₀_ord hy₀_sq
    hx₀y₀ hC_repr hC_unique hx₀_half_eq_z ⟨hy₀E_mem, hy₀E_notz⟩

/-! ### Complete classification of finite `p`-groups with `gaussFun P < 3` -/

/-- Any finite `p`-group outside the three families (cyclic, `Z_{2^k} × Z_2` for `k ≥ 1`,
and `ModularPGroup 2 n` for `n ≥ 4`) satisfies strictly `3 < gaussFun P`. -/
theorem pgroup_gaussFun_gt_three_of_not_classified {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P)
    (hnot : ¬ (IsCyclic P ∨
      (p = 2 ∧ ∃ k ≥ 1, Nonempty (P ≃* Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2))) ∨
      (p = 2 ∧ ∃ n ≥ 4, Nonempty (P ≃* ModularPGroup 2 n)))) :
    3 < gaussFun P := by
  classical
  have hnc : ¬ IsCyclic P := fun h => hnot (Or.inl h)
  by_cases hp2 : p = 2
  swap
  · have h := odd_pgroup_noncyclic_gaussFun_ge hp hp2 hP hnc
    linarith
  subst hp2
  by_cases hcomm : IsMulCommutative P
  · by_contra hle
    push Not at hle
    rcases abelian_pgroup_gaussFun_lt_seven_halves Nat.prime_two hP hcomm (by linarith) with
      hcyc | ⟨-, k, hk, hE⟩
    · exact hnc hcyc
    · exact hnot (Or.inr (Or.inl ⟨rfl, k, hk, hE⟩))
  · by_cases hZcyc : IsCyclic (Subgroup.center P)
    · by_cases hexE : ∃ E : Subgroup P, E.Normal ∧
          Nonempty (E ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
      · obtain ⟨E, hEnorm, hEiso⟩ := hexE
        rcases cyclic_center_normal_kleinFour_case hP hcomm hZcyc E hEiso with
          hgt3 | ⟨n, hn, hM⟩
        · exact hgt3
        · exact absurd (Or.inr (Or.inr ⟨rfl, n, hn, hM⟩)) hnot
      · obtain ⟨-, n, hn3, hcases⟩ :=
          exists_normal_elemAb_two_or_dihedral_quaternion_semidihedral Nat.prime_two hP hnc
            (fun E hEnorm hEiso => hexE ⟨E, hEnorm, hEiso⟩)
        rcases hcases with hD | hQ | ⟨hn4, hSD⟩
        · obtain ⟨eD⟩ := hD
          have h := gaussFun_dihedral_two_pow_ge hn3
          rw [← gaussFun_congr eD] at h
          linarith
        · obtain ⟨eQ⟩ := hQ
          have h := gaussFun_quaternion_two_pow_ge hn3
          rw [← gaussFun_congr eQ] at h
          linarith
        · obtain ⟨eSD⟩ := hSD
          have h := gaussFun_semidihedral_ge hn4
          rw [← gaussFun_congr eSD] at h
          linarith
    · -- Noncyclic center: central `V_4` gives `2(|P| - 1)` from abelian noncyclic subgroups,
      -- and `P` itself contributes `|Aut(P)| ≥ 4` from nonabelian subgroups, totaling `≥ 2|P| + 2`.
      have hZcomm : IsMulCommutative (Subgroup.center P) :=
        ⟨⟨fun a b => Subtype.ext (Subgroup.mem_center_iff.mp a.2 b.1).symm⟩⟩
      obtain ⟨E', ⟨eE'⟩⟩ := exists_elemAb_two_of_abelian_not_isCyclic Nat.prime_two
        (hP.to_subgroup (Subgroup.center P)) hZcomm hZcyc
      let E : Subgroup P := E'.map (Subgroup.center P).subtype
      have hEZ : E ≤ Subgroup.center P := by
        rintro _ ⟨x, _, rfl⟩
        exact x.2
      let eE : E ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
        (Subgroup.equivMapOfInjective E' (Subgroup.center P).subtype Subtype.val_injective).symm.trans eE'
      have hab_ge := noncyclic_abelian_sum_ge_of_central_rank_two Nat.prime_two hP E hEZ ⟨eE.symm⟩
      have htop_mem : (⊤ : Subgroup P) ∈
          Finset.univ.filter (fun H : Subgroup P => ¬ IsCyclic H ∧ ¬ IsMulCommutative H) := by
        rw [Finset.mem_filter]
        have htop_nc : ¬ IsMulCommutative (⊤ : Subgroup P) := fun hc =>
          hcomm (isMulCommutative_of_mulEquiv Subgroup.topEquiv hc)
        exact ⟨Finset.mem_univ _, fun hcyc => htop_nc inferInstance, htop_nc⟩
      have hnonab_ge : 4 ≤
          ∑ H ∈ Finset.univ.filter (fun H : Subgroup P => ¬ IsCyclic H ∧ ¬ IsMulCommutative H),
            Nat.card (MulAut H) := by
        have h1 := Finset.single_le_sum (f := fun H : Subgroup P => Nat.card (MulAut H))
          (fun _ _ => Nat.zero_le _) htop_mem
        have h2 : 4 ≤ Nat.card (MulAut (⊤ : Subgroup P)) := by
          rw [card_mulAut_congr Subgroup.topEquiv]
          exact four_le_card_mulAut_of_not_comm hcomm
        exact h2.trans h1
      have hsplit :
          (∑ H ∈ Finset.univ.filter (fun H : Subgroup P => ¬ IsCyclic H ∧ IsMulCommutative H),
            Nat.card (MulAut H)) +
          (∑ H ∈ Finset.univ.filter (fun H : Subgroup P => ¬ IsCyclic H ∧ ¬ IsMulCommutative H),
            Nat.card (MulAut H)) = noncyclicGaussSum P := by
        unfold noncyclicGaussSum
        have h := Finset.sum_filter_add_sum_filter_not
          (s := Finset.univ.filter (fun H : Subgroup P => ¬ IsCyclic H))
          (p := fun H : Subgroup P => IsMulCommutative H) (f := fun H => Nat.card (MulAut H))
        rw [← h]
        congr 1
        · refine Finset.sum_congr ?_ (fun _ _ => rfl); ext H; simp
        · refine Finset.sum_congr ?_ (fun _ _ => rfl); ext H; simp
      have hPpos_nat : 1 ≤ Fintype.card P := Fintype.card_pos
      have hnc_gt : 2 * Fintype.card P < noncyclicGaussSum P := by
        have h2 : (2 ^ 2 - 2) * (Fintype.card P - 1) = 2 * Fintype.card P - 2 := by omega
        rw [h2] at hab_ge
        omega
      rw [gaussFun_eq_one_add]
      have hPpos : (0 : ℚ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
      have hq : (2 : ℚ) * Fintype.card P < noncyclicGaussSum P := by exact_mod_cast hnc_gt
      have hdiv : (2 : ℚ) < (noncyclicGaussSum P : ℚ) / (Fintype.card P : ℚ) :=
        (lt_div_iff₀ hPpos).mpr hq
      linarith

/-- Complete classification of finite `p`-groups with `gaussFun P < 3`: they are precisely
cyclic `p`-groups, `Z_{2^k} × Z_2` (`k ≥ 1`), and `ModularPGroup 2 n` (`n ≥ 4`). -/
theorem pgroup_gaussFun_lt_three_iff {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P) :
    gaussFun P < 3 ↔
      IsCyclic P ∨
      (p = 2 ∧ ∃ k ≥ 1, Nonempty (P ≃* Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2))) ∨
      (p = 2 ∧ ∃ n ≥ 4, Nonempty (P ≃* ModularPGroup 2 n)) := by
  constructor
  · intro hlt
    by_contra hnot
    linarith [pgroup_gaussFun_gt_three_of_not_classified hp hP hnot]
  · rintro (hcyc | ⟨rfl, k, hk, ⟨e⟩⟩ | ⟨rfl, n, hn, ⟨e⟩⟩)
    · rw [(gaussFun_eq_one_iff_isCyclic P).mpr hcyc]
      norm_num
    · rw [gaussFun_congr e, gaussFun_two_pow_mul_two hk]
      have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ k := by positivity
      linarith
    · rw [gaussFun_congr e, gaussFun_modularTwoGroup hn]
      have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ (n - 1) := by positivity
      linarith

/-- No finite `p`-group achieves `gaussFun P = 3`. -/
theorem pgroup_gaussFun_ne_three {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P) :
    gaussFun P ≠ 3 := by
  intro heq
  have hnot : ¬ (IsCyclic P ∨
      (p = 2 ∧ ∃ k ≥ 1, Nonempty (P ≃* Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2))) ∨
      (p = 2 ∧ ∃ n ≥ 4, Nonempty (P ≃* ModularPGroup 2 n))) := fun h => by
    have hlt := (pgroup_gaussFun_lt_three_iff hp hP).mpr h
    linarith
  linarith [pgroup_gaussFun_gt_three_of_not_classified hp hP hnot]

/-- Any finite `p`-group with `3 ≤ gaussFun P` in fact satisfies strictly `3 < gaussFun P`. -/
theorem pgroup_gaussFun_gt_three_of_ge_three {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P) (hge : 3 ≤ gaussFun P) :
    3 < gaussFun P :=
  lt_of_le_of_ne hge (pgroup_gaussFun_ne_three hp hP).symm

/-- Every noncyclic finite `p`-group satisfies `5 / 2 ≤ gaussFun P`. -/
theorem pgroup_noncyclic_gaussFun_ge_five_halves {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P) (hnc : ¬ IsCyclic P) :
    (5 : ℚ) / 2 ≤ gaussFun P := by
  by_cases hlt : gaussFun P < 3
  · rcases (pgroup_gaussFun_lt_three_iff hp hP).mp hlt with
      hcyc | ⟨rfl, k, hk, ⟨e⟩⟩ | ⟨rfl, n, hn, ⟨e⟩⟩
    · exact absurd hcyc hnc
    · rw [gaussFun_congr e, gaussFun_two_pow_mul_two hk]
      have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ k := by
        calc (2 : ℚ) = (2 : ℚ) ^ 1 := by norm_num
          _ ≤ (2 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      have hle : 1 / (2 : ℚ) ^ k ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      linarith
    · rw [gaussFun_congr e, gaussFun_modularTwoGroup hn]
      have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ (n - 1) := by
        calc (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
          _ ≤ (2 : ℚ) ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hle : 1 / (2 : ℚ) ^ (n - 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      linarith
  · linarith

/-- Equality `gaussFun P = 5 / 2` among finite `p`-groups holds if and only if `p = 2` and
`P` is isomorphic to the Klein four-group `Z_2 × Z_2`. -/
theorem pgroup_gaussFun_eq_five_halves_iff {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P) :
    gaussFun P = 5 / 2 ↔
      p = 2 ∧ Nonempty (P ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  constructor
  · intro heq
    have hlt : gaussFun P < 3 := by linarith
    rcases (pgroup_gaussFun_lt_three_iff hp hP).mp hlt with
      hcyc | ⟨rfl, k, hk, ⟨e⟩⟩ | ⟨rfl, n, hn, ⟨e⟩⟩
    · have h1 := (gaussFun_eq_one_iff_isCyclic P).mpr hcyc
      linarith
    · rw [gaussFun_congr e, gaussFun_two_pow_mul_two hk] at heq
      have hinv : (1 : ℚ) / (2 : ℚ) ^ k = 1 / 2 := by linarith
      have hpow_q : ((2 : ℚ) ^ k) = (2 : ℚ) ^ 1 := by
        have hpos : (2 : ℚ) ^ k ≠ 0 := by positivity
        field_simp at hinv
        linarith
      have hpow_nat : 2 ^ k = 2 ^ 1 := by exact_mod_cast hpow_q
      have hk1 : k = 1 := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow_nat
      subst hk1
      exact ⟨rfl, ⟨e⟩⟩
    · rw [gaussFun_congr e, gaussFun_modularTwoGroup hn] at heq
      have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ (n - 1) := by
        calc (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
          _ ≤ (2 : ℚ) ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hle : 1 / (2 : ℚ) ^ (n - 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      linarith
  · rintro ⟨rfl, ⟨e⟩⟩
    rw [gaussFun_congr e]
    have h := gaussFun_two_pow_mul_two (k := 1) le_rfl
    simpa [pow_one] using (show gaussFun (Multiplicative (ZMod (2 ^ 1)) × Multiplicative (ZMod 2)) =
      5 / 2 by rw [h]; norm_num)

/-! ### Complete classification of finite nilpotent groups with `gaussFun G < 3` -/

private def piInsertEquivProd {α : Type*} [DecidableEq α]
    (a : α) (s : Finset α) (ha : a ∉ s) (A : α → Type*) [∀ i, Group (A i)] :
    (∀ i : (insert a s : Finset α), A i) ≃* A a × (∀ i : s, A i) where
  toFun f := (f ⟨a, Finset.mem_insert_self a s⟩, fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
  invFun q i :=
    if h : i.1 = a then cast (congrArg A h.symm) q.1
    else q.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
  left_inv f := by
    funext ⟨i, hi⟩
    by_cases h : i = a
    · subst h; simp
    · simp [h]
  right_inv := fun ⟨x, g⟩ => by
    apply Prod.ext
    · simp
    · funext ⟨i, hi⟩
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      simp [hne]
  map_mul' _ _ := rfl

private theorem gaussFun_pi_of_pairwise_coprime {α : Type*} [DecidableEq α]
    (s : Finset α) (A : α → Type*) [∀ i, Group (A i)] [∀ i, Fintype (A i)]
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (Fintype.card (A i)) (Fintype.card (A j))) :
    gaussFun (∀ i : s, A i) = ∏ i ∈ s, gaussFun (A i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hcyc : IsCyclic (∀ i : (∅ : Finset α), A i) :=
      ⟨⟨1, fun x => ⟨0, funext fun ⟨_, hi⟩ => False.elim (Finset.notMem_empty _ hi)⟩⟩⟩
    exact (gaussFun_eq_one_iff_isCyclic _).mpr hcyc
  | @insert a s ha ih =>
    let e := piInsertEquivProd a s ha A
    have hcop_a : Nat.Coprime (Fintype.card (A a)) (Fintype.card (∀ i : s, A i)) := by
      rw [Fintype.card_pi]
      exact Nat.Coprime.prod_right fun i _ =>
        hcop a (Finset.mem_insert_self a s) i.1 (Finset.mem_insert_of_mem i.2)
          (fun h => ha (h ▸ i.2))
    have hcop_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        Nat.Coprime (Fintype.card (A i)) (Fintype.card (A j)) := fun i hi j hj hne =>
      hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne
    rw [gaussFun_congr e, gaussFun_prod_of_coprime hcop_a, ih hcop_s, Finset.prod_insert ha]

private theorem isCyclic_prod_of_coprime {A B : Type*} [Group A] [Fintype A]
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

private theorem isCyclic_pi_of_pairwise_coprime {α : Type*} [DecidableEq α]
    (s : Finset α) (A : α → Type*) [∀ i, Group (A i)] [∀ i, Fintype (A i)]
    (hcyc : ∀ i ∈ s, IsCyclic (A i))
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (Fintype.card (A i)) (Fintype.card (A j))) :
    IsCyclic (∀ i : s, A i) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨1, fun x => ⟨0, funext fun ⟨_, hi⟩ => False.elim (Finset.notMem_empty _ hi)⟩⟩⟩
  | @insert a s ha ih =>
    let e := piInsertEquivProd a s ha A
    have hcop_a : Nat.Coprime (Fintype.card (A a)) (Fintype.card (∀ i : s, A i)) := by
      rw [Fintype.card_pi]
      exact Nat.Coprime.prod_right fun i _ =>
        hcop a (Finset.mem_insert_self a s) i.1 (Finset.mem_insert_of_mem i.2)
          (fun h => ha (h ▸ i.2))
    have hcyc_s : IsCyclic (∀ i : s, A i) :=
      ih (fun i hi => hcyc i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hne =>
          hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne)
    exact (isCyclic_iff_of_mulEquiv e).mpr
      (isCyclic_prod_of_coprime (hcyc a (Finset.mem_insert_self a s)) hcyc_s hcop_a)

private theorem isCyclic_multiplicative_zmod (m : ℕ) [NeZero m] :
    IsCyclic (Multiplicative (ZMod m)) :=
  ⟨⟨Multiplicative.ofAdd 1, fun x =>
    ⟨(Multiplicative.toAdd x).val, by
      apply Multiplicative.toAdd.injective
      simp [zsmul_eq_mul]⟩⟩⟩

/-- Complete classification of finite nilpotent groups with `gaussFun G < 3`: they are precisely
cyclic groups, `(Z_{2^k} × Z_2) × Z_m` (`k ≥ 1`, `m ≥ 1` odd), and `ModularPGroup 2 n × Z_m`
(`n ≥ 4`, `m ≥ 1` odd). -/
theorem nilpotent_gaussFun_lt_three_iff {G : Type*} [Group G] [Fintype G]
    [Group.IsNilpotent G] :
    gaussFun G < 3 ↔
      IsCyclic G ∨
      (∃ k ≥ 1, ∃ m ≥ 1, Odd m ∧
        Nonempty (G ≃* (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)) ×
          Multiplicative (ZMod m))) ∨
      (∃ n ≥ 4, ∃ m ≥ 1, Odd m ∧
        Nonempty (G ≃* ModularPGroup 2 n × Multiplicative (ZMod m))) := by
  classical
  constructor
  · intro hlt
    set S : Finset ℕ := (Nat.card G).primeFactors
    let Psub : ℕ → Subgroup G := fun p =>
      if hp : p.Prime then
        have : Fact p.Prime := ⟨hp⟩
        (default : Sylow p G).toSubgroup
      else ⊥
    have hPsub_pgroup : ∀ p ∈ S, IsPGroup p (Psub p) := by
      intro p hp
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
      have : Fact p.Prime := ⟨hp'⟩
      have heq : Psub p = (default : Sylow p G).toSubgroup := by simp [Psub, hp']
      rw [heq]
      exact (default : Sylow p G).isPGroup'
    have hPsub_coprime : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        Nat.Coprime (Fintype.card (Psub p)) (Fintype.card (Psub q)) := by
      intro p hp q hq hne
      have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact IsPGroup.coprime_card_of_ne p q hne (Psub p) (Psub q)
        (hPsub_pgroup p hp) (hPsub_pgroup q hq)
    -- Direct product decomposition `(∀ p : S, Psub p) ≃* G` from normality of Sylow subgroups.
    have eDirect : (∀ p : S, Psub p) ≃* G := by
      let eSylow : (∀ p : S, ∀ Q : Sylow p.1 G, Q) ≃* G :=
        Sylow.directProductOfNormal (fun {p} _ Q => (inferInstance : Q.Normal))
      let eFlat : (∀ p : S, Psub p) ≃* (∀ p : S, ∀ Q : Sylow p.1 G, Q) :=
        { toFun := fun f p Q =>
            ⟨(f p).1, by
              have hp' : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
              have : Fact p.1.Prime := ⟨hp'⟩
              have : Unique (Sylow p.1 G) := Sylow.unique_of_normal default inferInstance
              have hQ : Q = default := Subsingleton.elim Q default
              rw [hQ]
              have hmem : (f p).1 ∈ (default : Sylow p.1 G).toSubgroup := by
                simpa [Psub, hp'] using (f p).2
              exact hmem⟩
          invFun := fun g p =>
            ⟨(g p (have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩; default)).1, by
              have hp' : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
              have : Fact p.1.Prime := ⟨hp'⟩
              simp only [Psub, hp', ↓reduceDIte]
              exact (g p default).2⟩
          left_inv := fun f => by funext p; exact Subtype.ext rfl
          right_inv := fun g => by
            funext p Q
            have hp' : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
            have : Fact p.1.Prime := ⟨hp'⟩
            have : Unique (Sylow p.1 G) := Sylow.unique_of_normal default inferInstance
            have hQ : Q = default := Subsingleton.elim Q default
            subst hQ
            exact Subtype.ext rfl
          map_mul' := fun _ _ => rfl }
      exact eFlat.trans eSylow
    have hprod_eq : gaussFun G = ∏ p ∈ S, gaussFun (Psub p) := by
      rw [← gaussFun_congr eDirect]
      exact gaussFun_pi_of_pairwise_coprime S (fun p => (Psub p : Type _)) hPsub_coprime
    -- Every odd Sylow subgroup is cyclic (otherwise its Gauss value is `≥ 37 / 9 > 3`).
    have hodd_cyc : ∀ p ∈ S, p ≠ 2 → IsCyclic (Psub p) := by
      intro p hp hp2
      by_contra hnc
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hge37 : (37 : ℚ) / 9 ≤ gaussFun (Psub p) :=
        odd_pgroup_noncyclic_gaussFun_ge hp' hp2 (hPsub_pgroup p hp) hnc
      have hle_prod : gaussFun (Psub p) ≤ ∏ q ∈ S, gaussFun (Psub q) := by
        rw [← Finset.mul_prod_erase S (fun q => gaussFun (Psub q)) hp]
        have h1 : (1 : ℚ) ≤ ∏ q ∈ S.erase p, gaussFun (Psub q) :=
          Finset.prod_induction (fun q => gaussFun (Psub q)) (fun x => (1 : ℚ) ≤ x)
            (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
            (fun q _ => one_le_gaussFun (Psub q))
        have hpos : (0 : ℚ) ≤ gaussFun (Psub p) := by linarith [one_le_gaussFun (Psub p)]
        nlinarith
      linarith
    by_cases h2S : 2 ∈ S
    · -- Split `S = insert 2 (S.erase 2)` into the `2`-Sylow subgroup and the odd Hall subgroup.
      set Sodd : Finset ℕ := S.erase 2
      let eSplit : (∀ p : S, Psub p) ≃* Psub 2 × (∀ p : Sodd, Psub p) :=
        { toFun := fun f =>
            (f ⟨2, h2S⟩, fun p => f ⟨p.1, Finset.mem_of_mem_erase p.2⟩)
          invFun := fun q p =>
            if h : p.1 = 2 then cast (congrArg (fun k => (Psub k : Type _)) h.symm) q.1
            else q.2 ⟨p.1, Finset.mem_erase.mpr ⟨h, p.2⟩⟩
          left_inv := fun f => by
            funext ⟨p, hp⟩
            by_cases h : p = 2
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨x, g⟩ => by
            apply Prod.ext
            · simp
            · funext ⟨p, hp⟩
              have hne : p ≠ 2 := (Finset.mem_erase.mp hp).1
              simp [hne]
          map_mul' := fun _ _ => rfl }
      let eProd : G ≃* Psub 2 × (∀ p : Sodd, Psub p) := eDirect.symm.trans eSplit
      have hOdd_cyc : IsCyclic (∀ p : Sodd, Psub p) :=
        isCyclic_pi_of_pairwise_coprime Sodd (fun p => (Psub p : Type _))
          (fun p hp => hodd_cyc p (Finset.mem_of_mem_erase hp) (Finset.mem_erase.mp hp).1)
          (fun p hp q hq hne =>
            hPsub_coprime p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) hne)
      have hcop_2odd : Nat.Coprime (Fintype.card (Psub 2))
          (Fintype.card (∀ p : Sodd, Psub p)) := by
        rw [Fintype.card_pi]
        exact Nat.Coprime.prod_right fun p _ =>
          hPsub_coprime 2 h2S p.1 (Finset.mem_of_mem_erase p.2) (Finset.mem_erase.mp p.2).1.symm
      have hOdd_card_odd : Odd (Fintype.card (∀ p : Sodd, Psub p)) := by
        rw [Fintype.card_pi]
        refine Finset.prod_induction (fun p : Sodd => Fintype.card (Psub p.1)) Odd
          (fun _ _ ha hb => ha.mul hb) odd_one ?_
        intro p _
        have hpS : p.1 ∈ S := Finset.mem_of_mem_erase p.2
        have hp2 : p.1 ≠ 2 := (Finset.mem_erase.mp p.2).1
        have hp' : p.1.Prime := Nat.prime_of_mem_primeFactors hpS
        have : Fact p.1.Prime := ⟨hp'⟩
        obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hPsub_pgroup p.1 hpS)
        rw [Nat.card_eq_fintype_card] at hk
        rw [hk]
        exact (hp'.odd_of_ne_two hp2).pow
      have hgauss_2 : gaussFun (Psub 2) < 3 := by
        rw [gaussFun_congr eProd, gaussFun_prod_of_coprime hcop_2odd,
          (gaussFun_eq_one_iff_isCyclic _).mpr hOdd_cyc, mul_one] at hlt
        exact hlt
      set m := Fintype.card (∀ p : Sodd, Psub p)
      have hm1 : 1 ≤ m := Fintype.card_pos
      have hm_nat : Nat.card (∀ p : Sodd, Psub p) = m := Nat.card_eq_fintype_card
      let eOdd : (∀ p : Sodd, Psub p) ≃* Multiplicative (ZMod m) :=
        hm_nat ▸ (zmodCyclicMulEquiv hOdd_cyc).symm
      rcases (pgroup_gaussFun_lt_three_iff Nat.prime_two (hPsub_pgroup 2 h2S)).mp hgauss_2 with
        h2cyc | ⟨-, k, hk, ⟨e2⟩⟩ | ⟨-, n, hn, ⟨e2⟩⟩
      · exact Or.inl ((isCyclic_iff_of_mulEquiv eProd).mpr
          (isCyclic_prod_of_coprime h2cyc hOdd_cyc hcop_2odd))
      · exact Or.inr (Or.inl ⟨k, hk, m, hm1, hOdd_card_odd, ⟨eProd.trans (e2.prodCongr eOdd)⟩⟩)
      · exact Or.inr (Or.inr ⟨n, hn, m, hm1, hOdd_card_odd, ⟨eProd.trans (e2.prodCongr eOdd)⟩⟩)
    · -- `2 ∉ S`: every Sylow subgroup is cyclic, so `G` is cyclic.
      have hall_cyc : ∀ p ∈ S, IsCyclic (Psub p) := fun p hp =>
        hodd_cyc p hp (fun h => h2S (h ▸ hp))
      exact Or.inl ((isCyclic_iff_of_mulEquiv eDirect).mp
        (isCyclic_pi_of_pairwise_coprime S (fun p => (Psub p : Type _)) hall_cyc hPsub_coprime))
  · rintro (hcyc | ⟨k, hk, m, hm, hm_odd, ⟨e⟩⟩ | ⟨n, hn, m, hm, hm_odd, ⟨e⟩⟩)
    · rw [(gaussFun_eq_one_iff_isCyclic G).mpr hcyc]
      norm_num
    · have : NeZero m := ⟨by omega⟩
      have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
      have hcop : Nat.Coprime
          (Fintype.card (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)))
          (Fintype.card (Multiplicative (ZMod m))) := by
        simp only [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, ← pow_succ]
        have h2m : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
          (fun h2 => by obtain ⟨q, hq⟩ := hm_odd; obtain ⟨r, hr⟩ := h2; omega)
        exact h2m.pow_left (k + 1)
      rw [gaussFun_congr e, gaussFun_prod_of_coprime hcop, gaussFun_two_pow_mul_two hk,
        (gaussFun_eq_one_iff_isCyclic _).mpr (isCyclic_multiplicative_zmod m), mul_one]
      have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ k := by positivity
      linarith
    · have : NeZero m := ⟨by omega⟩
      have hcop : Nat.Coprime (Fintype.card (ModularPGroup 2 n))
          (Fintype.card (Multiplicative (ZMod m))) := by
        rw [card_modularPGroup (by omega), Fintype.card_multiplicative, ZMod.card]
        have h2m : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
          (fun h2 => by obtain ⟨q, hq⟩ := hm_odd; obtain ⟨r, hr⟩ := h2; omega)
        exact h2m.pow_left n
      rw [gaussFun_congr e, gaussFun_prod_of_coprime hcop, gaussFun_modularTwoGroup hn,
        (gaussFun_eq_one_iff_isCyclic _).mpr (isCyclic_multiplicative_zmod m), mul_one]
      have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ (n - 1) := by positivity
      linarith

/-- Exact value set below `3` on all finite nilpotent groups: every value is either `1` or
`3 - 1 / 2 ^ k` for some `k ≥ 1`, so `3` is the smallest accumulation point on finite nilpotent
groups. -/
theorem nilpotent_gaussFun_values_lt_three {G : Type*} [Group G] [Fintype G]
    [Group.IsNilpotent G] (hlt : gaussFun G < 3) :
    gaussFun G = 1 ∨ ∃ k ≥ 1, gaussFun G = 3 - 1 / (2 : ℚ) ^ k := by
  rcases nilpotent_gaussFun_lt_three_iff.mp hlt with
    hcyc | ⟨k, hk, m, hm, hm_odd, ⟨e⟩⟩ | ⟨n, hn, m, hm, hm_odd, ⟨e⟩⟩
  · exact Or.inl ((gaussFun_eq_one_iff_isCyclic G).mpr hcyc)
  · right
    refine ⟨k, hk, ?_⟩
    have : NeZero m := ⟨by omega⟩
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    have hcop : Nat.Coprime
        (Fintype.card (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)))
        (Fintype.card (Multiplicative (ZMod m))) := by
      simp only [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, ← pow_succ]
      have h2m : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
        (fun h2 => by obtain ⟨q, hq⟩ := hm_odd; obtain ⟨r, hr⟩ := h2; omega)
      exact h2m.pow_left (k + 1)
    rw [gaussFun_congr e, gaussFun_prod_of_coprime hcop, gaussFun_two_pow_mul_two hk,
      (gaussFun_eq_one_iff_isCyclic _).mpr (isCyclic_multiplicative_zmod m), mul_one]
  · right
    refine ⟨n - 1, by omega, ?_⟩
    have : NeZero m := ⟨by omega⟩
    have hcop : Nat.Coprime (Fintype.card (ModularPGroup 2 n))
        (Fintype.card (Multiplicative (ZMod m))) := by
      rw [card_modularPGroup (by omega), Fintype.card_multiplicative, ZMod.card]
      have h2m : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
        (fun h2 => by obtain ⟨q, hq⟩ := hm_odd; obtain ⟨r, hr⟩ := h2; omega)
      exact h2m.pow_left n
    rw [gaussFun_congr e, gaussFun_prod_of_coprime hcop, gaussFun_modularTwoGroup hn,
      (gaussFun_eq_one_iff_isCyclic _).mpr (isCyclic_multiplicative_zmod m), mul_one]

end GaussGroupFunction
