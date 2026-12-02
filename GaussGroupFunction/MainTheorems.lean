module

public import GaussGroupFunction.Defs
public import GaussGroupFunction.Embedding
public import GaussGroupFunction.ModularGroup
public import GaussGroupFunction.PGroupClassification
public import GaussGroupFunction.ZGroupFormula
public import GaussGroupFunction.SemidirectMonotonicity
public import GaussGroupFunction.CenterlessSpectrum
public import GaussGroupFunction.CyclicMaximalSylowTwo

/-!
# Headline Theorems for the Group-Theoretical Gauss Function

Collects and re-exports the principal classification theorems, structural lower bounds, and
sharp boundary witness families for the group-theoretical Gauss function
`gaussFun G = (∑ H : Subgroup G, Nat.card (MulAut H)) / Fintype.card G`:

* Finite `p`-groups below `3`, avoiding `3`, odd `p`-group lower bound `37 / 9`, and normal
  elementary abelian rank-three `2`-subgroup lower bound `137 / 32`.
* Finite nilpotent groups below `3` and their exact value set `{1} ∪ {3 - 2 ^ (-k) | k ≥ 1}`.
* All-Sylow-cyclic (`Z`-) groups below `4`: no gap in `(2, 3) ∪ (3, 4)` and exact
  classifications at `< 3`, `= 2`, and `= 3`.
* Coprime semidirect monotonicity `gaussFun P ≤ gaussFun (K ⋊ P)` and strict lower bound
  `3 < gaussFun (K ⋊ P)` for nontrivial coprime `p`-group action with noncyclic `P`.
* Automatic normal `2`-complement for `Z_{2^k} × Z_2` (`k ≥ 2`) and `M_{2^n}` (`n ≥ 4`),
  no-normal-`2`-complement lower bound `3 ≤ gaussFun G` across all cyclic-maximal Sylow
  `2`-subgroup families, and unconditional `3 ≤ gaussFun G` for dihedral, generalized
  quaternion, and semidihedral Sylow `2`-subgroups.
* Universal centerless-spectrum lower bound `1 + k ≤ gaussFun G` and `3 ≤ gaussFun G` for
  every finite group containing an even-order non-abelian simple subgroup (in particular every
  even-order finite non-abelian simple group).
* Sharp infinite witness families attaining `2`, `3 - 2 ^ (-k)`, `3`, and `7 / 2`.
-/

set_option autoImplicit false

@[expose] public section

namespace GaussGroupFunction

/-! ### Finite `p`-groups and nilpotent groups -/

/-- Complete classification of finite `p`-groups with `gaussFun P < 3`. -/
theorem pgroup_gaussFun_lt_three_classification {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P) :
    gaussFun P < 3 ↔
      IsCyclic P ∨
      (p = 2 ∧ ∃ k ≥ 1, Nonempty (P ≃* Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2))) ∨
      (p = 2 ∧ ∃ n ≥ 4, Nonempty (P ≃* ModularPGroup 2 n)) :=
  pgroup_gaussFun_lt_three_iff hp hP

/-- No finite `p`-group attains `gaussFun P = 3`. -/
theorem pgroup_gaussFun_not_three {p : ℕ} (hp : p.Prime)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P) :
    gaussFun P ≠ 3 :=
  pgroup_gaussFun_ne_three hp hP

/-- Every noncyclic odd-order finite `p`-group satisfies `37 / 9 ≤ gaussFun P`. -/
theorem odd_pgroup_noncyclic_gaussFun_ge_thirtyseven_ninths {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Type*} [Group P] [Fintype P] (hP : IsPGroup p P) (hnc : ¬ IsCyclic P) :
    (37 : ℚ) / 9 ≤ gaussFun P :=
  odd_pgroup_noncyclic_gaussFun_ge hp hp2 hP hnc

/-- Every finite `2`-group containing a normal elementary abelian subgroup of order `8`
satisfies `137 / 32 ≤ gaussFun P`. -/
theorem twoGroup_normal_elemAb_three_gaussFun_ge_bound {P : Type*} [Group P] [Fintype P]
    (hP : IsPGroup 2 P) (E : Subgroup P) [E.Normal]
    (hE : Nonempty (E ≃* (Fin 3 → Multiplicative (ZMod 2)))) :
    (137 : ℚ) / 32 ≤ gaussFun P :=
  pgroup_normal_elemAb_three_gaussFun_ge hP E hE

/-- Complete classification of finite nilpotent groups with `gaussFun G < 3`. -/
theorem nilpotent_gaussFun_lt_three_classification {G : Type*} [Group G] [Fintype G]
    [Group.IsNilpotent G] :
    gaussFun G < 3 ↔
      IsCyclic G ∨
      (∃ k ≥ 1, ∃ m ≥ 1, Odd m ∧
        Nonempty (G ≃* (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)) ×
          Multiplicative (ZMod m))) ∨
      (∃ n ≥ 4, ∃ m ≥ 1, Odd m ∧
        Nonempty (G ≃* ModularPGroup 2 n × Multiplicative (ZMod m))) :=
  nilpotent_gaussFun_lt_three_iff

/-- Exact value set below `3` on finite nilpotent groups: every value is `1` or `3 - 1 / 2 ^ k`
for some `k ≥ 1`. -/
theorem nilpotent_gaussFun_values_below_three {G : Type*} [Group G] [Fintype G]
    [Group.IsNilpotent G] (hlt : gaussFun G < 3) :
    gaussFun G = 1 ∨ ∃ k ≥ 1, gaussFun G = 3 - 1 / (2 : ℚ) ^ k :=
  nilpotent_gaussFun_values_lt_three hlt

/-! ### All-Sylow-cyclic (`Z`-) groups -/

/-- No all-Sylow-cyclic finite group has Gauss function value in `(2, 3) ∪ (3, 4)`. -/
theorem allSylowCyclic_gaussFun_no_gap_lt_four {G : Type*} [Group G] [Fintype G]
    (hG : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) :
    gaussFun G = 1 ∨ gaussFun G = 2 ∨ gaussFun G = 3 ∨ (4 : ℚ) ≤ gaussFun G :=
  allSylowCyclic_gaussFun_no_gap_below_four hG

/-- Exact classification of all-Sylow-cyclic finite groups with `gaussFun G < 3`. -/
theorem allSylowCyclic_gaussFun_lt_three_classification {G : Type*} [Group G] [Fintype G]
    (hG : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) :
    gaussFun G < 3 ↔
      IsCyclic G ∨
        ∃ k ≥ 1, ∃ m ≥ 1, Nat.Coprime m 6 ∧
          Nonempty (G ≃* CoprimeMetacyclic 3 (2 ^ k) (-1) × Multiplicative (ZMod m)) :=
  allSylowCyclic_gaussFun_lt_three_iff hG

/-- Exact characterization of all-Sylow-cyclic finite groups with `gaussFun G = 2`. -/
theorem allSylowCyclic_gaussFun_eq_two_classification {G : Type*} [Group G] [Fintype G]
    (hG : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) :
    gaussFun G = 2 ↔
      ∃ k ≥ 1, ∃ m ≥ 1, Nat.Coprime m 6 ∧
        Nonempty (G ≃* CoprimeMetacyclic 3 (2 ^ k) (-1) × Multiplicative (ZMod m)) :=
  allSylowCyclic_gaussFun_eq_two_iff hG

/-- Exact characterization of all-Sylow-cyclic finite groups with `gaussFun G = 3`. -/
theorem allSylowCyclic_gaussFun_eq_three_classification {G : Type*} [Group G] [Fintype G]
    (hG : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) :
    gaussFun G = 3 ↔
      (∃ p q k m : ℕ, p.Prime ∧ q.Prime ∧ p = 2 * q + 1 ∧ 1 ≤ k ∧ 1 ≤ m ∧
        Nat.Coprime m (p * q) ∧
        ∃ r : (ZMod p)ˣ, orderOf r = q ∧
          Nonempty (G ≃* CoprimeMetacyclic p (q ^ k) r × Multiplicative (ZMod m))) ∨
      (∃ k m : ℕ, 2 ≤ k ∧ 1 ≤ m ∧ Nat.Coprime m 10 ∧
        Nonempty (G ≃* CoprimeMetacyclic 5 (2 ^ k) zmodFiveUnitTwo × Multiplicative (ZMod m))) :=
  allSylowCyclic_gaussFun_eq_three_iff hG

/-! ### Coprime semidirect products -/

/-- Exact monotonicity of `gaussFun` for internal coprime semidirect products. -/
theorem coprime_semidirect_gaussFun_mono {G : Type*} [Group G] [Fintype G]
    (K P : Subgroup G) [K.Normal] [Fintype K] [Fintype P]
    (hinf : K ⊓ P = ⊥) (hsup : K ⊔ P = ⊤)
    (hcop : Nat.Coprime (Fintype.card K) (Fintype.card P)) :
    gaussFun P ≤ gaussFun G :=
  gaussFun_le_of_coprime_complement K P hinf hsup hcop

/-- Exact monotonicity of `gaussFun` for external coprime semidirect products. -/
theorem coprime_semidirectProduct_gaussFun_mono {N H : Type*}
    [Group N] [Fintype N] [Group H] [Fintype H]
    (φ : H →* MulAut N) [Fintype (SemidirectProduct N H φ)]
    (hcop : Nat.Coprime (Fintype.card N) (Fintype.card H)) :
    gaussFun H ≤ gaussFun (SemidirectProduct N H φ) :=
  gaussFun_le_semidirectProduct_of_coprime φ hcop

/-- Strict lower bound `3 < gaussFun G` for coprime semidirect products `G = K ⋊ P` where
`P` is a noncyclic `p`-group acting nontrivially on `K`. -/
theorem coprime_semidirect_nontrivial_action_gt_three
    {G : Type*} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (K P : Subgroup G) [K.Normal] [Fintype K] [Fintype P]
    (hP : IsPGroup p P) (hPnc : ¬ IsCyclic P)
    (hinf : K ⊓ P = ⊥) (hsup : K ⊔ P = ⊤)
    (hcop : Nat.Coprime (Fintype.card K) (Fintype.card P))
    (hact : ¬ ∀ k ∈ K, ∀ x ∈ P, x * k = k * x) :
    (3 : ℚ) < gaussFun G :=
  coprime_semidirect_nontrivial_action_gaussFun_gt_three hp K P hP hPnc hinf hsup hcop hact

/-! ### Cyclic-maximal Sylow `2`-subgroups -/

/-- Every finite group whose Sylow `2`-subgroup is `Z_{2^k} × Z_2` (`k ≥ 2`) or
`ModularPGroup 2 n` (`n ≥ 4`) admits a normal `2`-complement. -/
theorem automatic_normal_two_complement_twoPowMulTwo_or_modular
    {G : Type*} [Group G] [Fintype G] (P : Sylow 2 G)
    (hP : (∃ k : ℕ, 2 ≤ k ∧
            Nonempty (P ≃* (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)))) ∨
          (∃ n : ℕ, 4 ≤ n ∧ Nonempty (P ≃* ModularPGroup 2 n))) :
    ∃ K : Subgroup G, K.Normal ∧ K.IsComplement' (P : Subgroup G) ∧ Odd (Nat.card K) :=
  exists_normal_two_complement_of_sylowTwo_twoPowMulTwo_or_modular P hP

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
    (3 : ℚ) ≤ gaussFun G :=
  no_normal_two_complement_cyclicMaximal_sylowTwo_gaussFun_ge_three P hno hP

/-- Unconditional lower bound `3 ≤ gaussFun G` whenever the Sylow `2`-subgroup of `G` is
dihedral (`n ≥ 3`), generalized quaternion (`n ≥ 3`), or semidihedral (`n ≥ 4`). -/
theorem dihedral_quaternion_semidihedral_sylowTwo_ge_three
    {G : Type*} [Group G] [Fintype G] (P : Sylow 2 G)
    (hP : (∃ n : ℕ, 3 ≤ n ∧ Nonempty (P ≃* DihedralGroup (2 ^ (n - 1)))) ∨
          (∃ n : ℕ, 3 ≤ n ∧ Nonempty (P ≃* QuaternionGroup (2 ^ (n - 2)))) ∨
          (∃ n : ℕ, 4 ≤ n ∧ Nonempty (P ≃* SemidihedralGroup n))) :
    (3 : ℚ) ≤ gaussFun G :=
  dihedral_quaternion_semidihedral_sylowTwo_gaussFun_ge_three P hP

/-! ### Centerless spectrum and even-order non-abelian simple groups -/

/-- Universal centerless-spectrum lower bound: `k` pairwise non-isomorphic nontrivial centerless
subgroups force `1 + k ≤ gaussFun G`. -/
theorem centerless_spectrum_ge_one_add_card {G : Type*} [Group G] [Fintype G]
    (s : Finset (Subgroup G))
    (hne : ∀ H ∈ s, H ≠ ⊥)
    (hcenter : ∀ H ∈ s, Subgroup.center H = ⊥)
    (hni : ∀ H₁ ∈ s, ∀ H₂ ∈ s, H₁ ≠ H₂ → ¬ Nonempty (H₁ ≃* H₂)) :
    1 + (s.card : ℚ) ≤ gaussFun G :=
  centerless_spectrum_gaussFun_ge s hne hcenter hni

/-- Every finite group containing an even-order non-abelian simple subgroup satisfies
`3 ≤ gaussFun G`. -/
theorem even_simple_subgroup_ge_three {G : Type*} [Group G] [Fintype G]
    (T : Subgroup G) [Fintype T] [IsSimpleGroup T]
    (hnonab : ¬ IsMulCommutative T) (heven : Even (Fintype.card T)) :
    (3 : ℚ) ≤ gaussFun G :=
  even_simple_subgroup_gaussFun_ge_three T hnonab heven

/-- Every finite even-order non-abelian simple group satisfies `3 ≤ gaussFun G`. -/
theorem even_nonabelian_simple_ge_three {G : Type*} [Group G] [Fintype G]
    [IsSimpleGroup G] (hnonab : ¬ IsMulCommutative G) (heven : Even (Fintype.card G)) :
    (3 : ℚ) ≤ gaussFun G :=
  even_nonabelian_simple_gaussFun_ge_three hnonab heven

/-! ### Explicit sharp witness families -/

/-- Infinite family attaining `gaussFun = 2`: `Z_3 ⋊ Z_{2^k}` (`k ≥ 1`). -/
theorem witness_gaussFun_eq_two {k : ℕ} (hk : 1 ≤ k) :
    gaussFun (CoprimeMetacyclic 3 (2 ^ k) (-1)) = 2 :=
  gaussFun_three_semidirect_two_pow hk

/-- Infinite abelian family attaining `gaussFun = 3 - 2 ^ (-k)`: `Z_{2^k} × Z_2` (`k ≥ 1`). -/
theorem witness_abelian_gaussFun_eq_three_sub_inv_two_pow {k : ℕ} (hk : 1 ≤ k) :
    gaussFun (Multiplicative (ZMod (2 ^ k)) × Multiplicative (ZMod 2)) =
      3 - 1 / (2 : ℚ) ^ k :=
  gaussFun_two_pow_mul_two hk

/-- Infinite non-abelian `2`-group family attaining `gaussFun = 3 - 2 ^ (-(n - 1))`:
`ModularPGroup 2 n` (`n ≥ 4`). -/
theorem witness_modular_gaussFun_eq_three_sub_inv_two_pow {n : ℕ} (hn : 4 ≤ n) :
    gaussFun (ModularPGroup 2 n) = 3 - 1 / (2 : ℚ) ^ (n - 1) :=
  gaussFun_modularTwoGroup hn

/-- Infinite `Z`-group family attaining `gaussFun = 3`: `Z_5 ⋊ Z_{2^k}` with order-`4` action
(`k ≥ 2`). -/
theorem witness_zgroup_gaussFun_eq_three {k : ℕ} (hk : 2 ≤ k) :
    gaussFun (CoprimeMetacyclic 5 (2 ^ k) zmodFiveUnitTwo) = 3 :=
  gaussFun_five_semidirect_order_four hk rfl

/-- Infinite non-`Z`-group boundary family attaining `gaussFun = 3`: `Q_8 ⋊ Z_{3^k}` (`k ≥ 1`). -/
theorem witness_qeight_semidirect_gaussFun_eq_three {k : ℕ} (hk : 1 ≤ k) :
    gaussFun (QEightSemidirectThreePow k) = 3 :=
  gaussFun_qeight_semidirect_three_pow hk

/-- Infinite boundary family attaining `gaussFun = 7 / 2`: `V_4 ⋊ Z_{3^k}` (`k ≥ 1`). -/
theorem witness_vfour_semidirect_gaussFun_eq_seven_halves {k : ℕ} (hk : 1 ≤ k) :
    gaussFun (VFourSemidirectThreePow k) = 7 / 2 :=
  gaussFun_vfour_semidirect_three_pow hk

end GaussGroupFunction
