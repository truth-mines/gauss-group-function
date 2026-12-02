# Group-theoretical Gauss function below three (Lean 4)

This repository contains a standalone Lean 4.35.0 formalization of structural classification theorems, lower bounds, and explicit witness families for the group-theoretical Gauss function `f(G) = (1 / |G|) * sum_{H <= G} |Aut(H)|`. It targets Problem 7.2 and Conjecture 7.1 (`conj:below-72`) of Alejandro Rey Sanchez, *Accumulation points and small values of the group-theoretical Gauss function* ([`arXiv:2611.36760v1`](https://arxiv.org/abs/2611.36760v1), November 2026). Every proof uses elementary finite group theory and standard Lean axioms only, with no Feit-Thompson odd-order theorem, no classification of finite simple groups, and no reliance on the automorphism-order conjecture (`|Aut(P)| >= |P|`).

## Main statements

For a finite group `G`, define the subgroup-automorphism sum `gaussSum G = sum_{H <= G} |Aut(H)|`, its noncyclic part `noncyclicGaussSum G = sum_{H <= G, ¬ IsCyclic H} |Aut(H)|`, and the rational value `gaussFun G = gaussSum G / |G|`. Because the cyclic subgroups contribute `|G|` to `gaussSum G` (`cyclic_gaussSum_eq_card`), the function satisfies

```text
gaussFun G = 1 + noncyclicGaussSum G / |G| >= 1,
```

with equality if and only if `G` is cyclic (`gaussFun_eq_one_iff_isCyclic`). On coprime direct products, `gaussFun` is multiplicative (`gaussFun_prod_of_coprime`).

In Section 7.4 of `arXiv:2611.36760v1`, Rey Sanchez poses two open problems for general finite groups:

1. Problem 7.2 asks for all finite groups `G` with `gaussFun G < 3`. The candidate complete list consists of cyclic groups `Z_m`, abelian direct products `(Z_{2^k} x Z_2) x Z_m` (`k >= 1`, `m >= 1` odd), modular `2`-group products `M_{2^n} x Z_m` (`n >= 4`, `m >= 1` odd), and metacyclic products `(Z_3 ⋊ Z_{2^k}) x Z_m` (`k >= 1`, `m >= 1`, `gcd(m, 6) = 1`) where `Z_{2^k}` acts on `Z_3` by inversion.
2. Conjecture 7.1 (`conj:below-72`) states that `Im(gaussFun) ∩ [1, 7 / 2) = {1, 2, 3} ∪ {3 - 2^(-k) : k >= 1}`, and in particular that `3` is the smallest accumulation point of `Im(gaussFun)`.

The foundational embedding identity, coprime multiplicativity, abelian classification below `3`, and modular `p`-group formula were previously formalized in Lean 4 by Rey Sanchez (Section 7.1 of `arXiv:2611.36760v1`, [`alex-reysa/gauss-group-function-lean`](https://github.com/alex-reysa/gauss-group-function-lean)) and are developed self-contained here in `Defs.lean`, `Embedding.lean`, and `ModularGroup.lean`.

The 25 compared theorems in `comparator.json` are grouped into six themes:

### Finite `p`-groups and nilpotent groups

1. `GaussGroupFunction.pgroup_gaussFun_lt_three_classification`. A finite `p`-group `P` satisfies `gaussFun P < 3` if and only if `P` is cyclic, `Z_{2^k} x Z_2` (`p = 2`, `k >= 1`), or `ModularPGroup 2 n` (`p = 2`, `n >= 4`).
2. `GaussGroupFunction.pgroup_gaussFun_not_three`. No finite `p`-group attains `gaussFun P = 3`.
3. `GaussGroupFunction.odd_pgroup_noncyclic_gaussFun_ge_thirtyseven_ninths`. Every noncyclic odd-order finite `p`-group satisfies `37 / 9 <= gaussFun P`.
4. `GaussGroupFunction.twoGroup_normal_elemAb_three_gaussFun_ge_bound`. Every finite `2`-group containing a normal elementary abelian subgroup of order `8` satisfies `137 / 32 <= gaussFun P`.
5. `GaussGroupFunction.nilpotent_gaussFun_lt_three_classification`. A finite nilpotent group `G` satisfies `gaussFun G < 3` if and only if `G` is cyclic, `(Z_{2^k} x Z_2) x Z_m` (`k >= 1`, `m >= 1` odd), or `ModularPGroup 2 n x Z_m` (`n >= 4`, `m >= 1` odd).
6. `GaussGroupFunction.nilpotent_gaussFun_values_below_three`. Every finite nilpotent group `G` with `gaussFun G < 3` satisfies `gaussFun G = 1` or `gaussFun G = 3 - 1 / 2^k` for some `k >= 1`.

### All-Sylow-cyclic (`Z`-) groups

7. `GaussGroupFunction.allSylowCyclic_gaussFun_no_gap_lt_four`. Every all-Sylow-cyclic finite group satisfies `gaussFun G ∈ {1, 2, 3}` or `4 <= gaussFun G`, ruling out values in `(2, 3) ∪ (3, 4)`.
8. `GaussGroupFunction.allSylowCyclic_gaussFun_lt_three_classification`. An all-Sylow-cyclic finite group satisfies `gaussFun G < 3` if and only if `G` is cyclic or `CoprimeMetacyclic 3 (2^k) (-1) x Z_m` (`k >= 1`, `m >= 1`, `gcd(m, 6) = 1`).
9. `GaussGroupFunction.allSylowCyclic_gaussFun_eq_two_classification`. An all-Sylow-cyclic finite group satisfies `gaussFun G = 2` if and only if `G` is isomorphic to `CoprimeMetacyclic 3 (2^k) (-1) x Z_m` (`k >= 1`, `m >= 1`, `gcd(m, 6) = 1`).
10. `GaussGroupFunction.allSylowCyclic_gaussFun_eq_three_classification`. An all-Sylow-cyclic finite group satisfies `gaussFun G = 3` if and only if `G` is isomorphic to `CoprimeMetacyclic p (q^k) r x Z_m` (primes `p = 2q + 1`, `ord(r) = q`, `k >= 1`, `m >= 1`, `gcd(m, p * q) = 1`) or `CoprimeMetacyclic 5 (2^k) zmodFiveUnitTwo x Z_m` (`k >= 2`, `m >= 1`, `gcd(m, 10) = 1`).

### Coprime semidirect products

11. `GaussGroupFunction.coprime_semidirect_gaussFun_mono`. For every internal coprime semidirect product `G = K ⋊ P`, `gaussFun P <= gaussFun G`.
12. `GaussGroupFunction.coprime_semidirectProduct_gaussFun_mono`. For every external coprime semidirect product `SemidirectProduct N H φ`, `gaussFun H <= gaussFun (SemidirectProduct N H φ)`.
13. `GaussGroupFunction.coprime_semidirect_nontrivial_action_gt_three`. If `G = K ⋊ P` is a coprime semidirect product where a noncyclic `p`-group `P` acts nontrivially on `K`, then `3 < gaussFun G`.

### Cyclic-maximal Sylow `2`-subgroups

14. `GaussGroupFunction.automatic_normal_two_complement_twoPowMulTwo_or_modular`. Every finite group whose Sylow `2`-subgroup is `Z_{2^k} x Z_2` (`k >= 2`) or `ModularPGroup 2 n` (`n >= 4`) admits a normal odd-order `2`-complement.
15. `GaussGroupFunction.no_normal_two_complement_cyclicMaximal_sylowTwo_ge_three`. Every finite group with no normal `2`-complement whose Sylow `2`-subgroup is `V_4`, `Z_{2^k} x Z_2` (`k >= 2`), `ModularPGroup 2 n` (`n >= 4`), `DihedralGroup (2^(n-1))` (`n >= 3`), `QuaternionGroup (2^(n-2))` (`n >= 3`), or `SemidihedralGroup n` (`n >= 4`) satisfies `3 <= gaussFun G`.
16. `GaussGroupFunction.dihedral_quaternion_semidihedral_sylowTwo_ge_three`. Every finite group whose Sylow `2`-subgroup is dihedral (`n >= 3`), generalized quaternion (`n >= 3`), or semidihedral (`n >= 4`) satisfies `3 <= gaussFun G` unconditionally.

### Centerless spectrum and even-order non-abelian simple groups

17. `GaussGroupFunction.centerless_spectrum_ge_one_add_card`. If `G` contains `k` pairwise non-isomorphic nontrivial centerless subgroups, then `1 + k <= gaussFun G`.
18. `GaussGroupFunction.even_simple_subgroup_ge_three`. Every finite group containing an even-order non-abelian simple subgroup satisfies `3 <= gaussFun G`.
19. `GaussGroupFunction.even_nonabelian_simple_ge_three`. Every finite even-order non-abelian simple group satisfies `3 <= gaussFun G`.

### Explicit witness families

20. `GaussGroupFunction.witness_gaussFun_eq_two`. `gaussFun (CoprimeMetacyclic 3 (2^k) (-1)) = 2` for `k >= 1`.
21. `GaussGroupFunction.witness_abelian_gaussFun_eq_three_sub_inv_two_pow`. `gaussFun (Z_{2^k} x Z_2) = 3 - 1 / 2^k` for `k >= 1`.
22. `GaussGroupFunction.witness_modular_gaussFun_eq_three_sub_inv_two_pow`. `gaussFun (ModularPGroup 2 n) = 3 - 1 / 2^(n - 1)` for `n >= 4`.
23. `GaussGroupFunction.witness_zgroup_gaussFun_eq_three`. `gaussFun (CoprimeMetacyclic 5 (2^k) zmodFiveUnitTwo) = 3` for `k >= 2`.
24. `GaussGroupFunction.witness_qeight_semidirect_gaussFun_eq_three`. `gaussFun (QEightSemidirectThreePow k) = 3` for `k >= 1`.
25. `GaussGroupFunction.witness_vfour_semidirect_gaussFun_eq_seven_halves`. `gaussFun (VFourSemidirectThreePow k) = 7 / 2` for `k >= 1`.

### Scope and remaining open problems

The full classification of arbitrary finite groups with `gaussFun G < 3` (Problem 7.2) and the forward inclusion `Im(gaussFun) ∩ [1, 7 / 2) ⊆ {1, 2, 3} ∪ {3 - 2^(-k) : k >= 1}` of Conjecture 7.1 remain open. The reverse inclusion `{1, 2, 3} ∪ {3 - 2^(-k) : k >= 1} ⊆ Im(gaussFun) ∩ [1, 7 / 2)` is established by the cyclic characterization and the explicit witness families above.

## Repository layout

- `Challenge.lean`. Minimal Mathlib-only statement module defining `gaussSum`, `gaussFun`, `ModularPGroup`, `SemidihedralGroup`, `CoprimeMetacyclic`, `zmodFiveUnitTwo`, `VFourSemidirectOdd` / `VFourSemidirectThreePow`, `QEightSemidirectOdd` / `QEightSemidirectThreePow`, and the 25 compared theorems with `sorry`.
- `Solution.lean`. Imports `GaussGroupFunction` and provides sorry-free proofs using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `GaussGroupFunction.lean`. Root library module re-exporting all 10 submodules.
- `GaussGroupFunction/ChallengeDefs.lean`. Shared core definitions kept byte-identical to `Challenge.lean` with identical minimal imports.
- `GaussGroupFunction/Defs.lean`. Defines `noncyclicGaussSum` and proves isomorphism invariance, `cyclic_gaussSum_eq_card`, `gaussFun_eq_one_iff_isCyclic`, coprime direct-product multiplicativity (`gaussFun_prod_of_coprime`), and basic automorphism lower bounds.
- `GaussGroupFunction/Embedding.lean`. Proves the embedding identity (`sum_card_mulAut_iso_eq_card_inj`), central rank-two lower bounds, the exact formula for `Z_{p^k} x Z_p` (`gaussFun_zmod_pow_mul_zmod`), and the abelian `p`-group classifications below `7 / 2` and below `3`.
- `GaussGroupFunction/ModularGroup.lean`. Proves exact `gaussFun` formulas for `ModularPGroup p n` (`gaussFun_modularPGroup`, `gaussFun_modularTwoGroup`) and lower bounds `7 / 2`, `4`, and `17 / 4` for dihedral (`n >= 3`), generalized quaternion (`n >= 3`), and semidihedral (`n >= 4`) `2`-groups.
- `GaussGroupFunction/PGroupClassification.lean`. Proves the `137 / 32` normal-`Z_2^3` bound, the `37 / 9` odd `p`-group bound, the classical classification of `p`-groups with no normal `Z_p x Z_p`, the complete `p`-group and nilpotent classifications below `3`, `pgroup_gaussFun_ne_three`, and the `5 / 2` minimum bound for noncyclic `p`-groups.
- `GaussGroupFunction/ZGroupFormula.lean`. Proves Burnside's normal `p`-complement theorem (`exists_normal_complement_of_sylow_le_center_normalizer`), Holder's structure theorem for all-Sylow-cyclic groups (`allSylowCyclic_equiv_coprimeMetacyclic`), the closed-form formula `gaussFun_coprimeMetacyclic_eq`, and the complete classification of `Z`-groups below `4`.
- `GaussGroupFunction/SemidirectMonotonicity.lean`. Proves internal and external coprime semidirect monotonicity (`gaussFun_le_of_coprime_complement`, `gaussFun_le_semidirectProduct_of_coprime`).
- `GaussGroupFunction/CenterlessSpectrum.lean`. Proves the universal centerless-spectrum lower bound `1 + s.card <= gaussFun G`, an elementary Baer-Suzuki involution theorem (`baer_suzuki_involution`), and `3 <= gaussFun G` for finite groups containing an even-order non-abelian simple subgroup.
- `GaussGroupFunction/CyclicMaximalSylowTwo.lean`. Proves `coprime_semidirect_nontrivial_action_gaussFun_gt_three`, exact evaluations for `VFourSemidirectThreePow k` (`7 / 2`) and `QEightSemidirectThreePow k` (`3`), Frobenius's normal `p`-complement criterion for `Z_{2^k} x Z_2` (`k >= 2`) and `M_{2^n}` (`n >= 4`), and the cyclic-maximal Sylow `2`-subgroup bounds.
- `GaussGroupFunction/MainTheorems.lean`. Re-exports all 25 headline theorems.
- `PROOF.md`. Self-contained mathematical exposition with a cross-reference table mapping every lemma and theorem to its Lean declaration.
- `comparator.json`, `formalization.yaml`, `.zenodo.json`, `.github/workflows/palomar-preflight.yml`. Palomar Comparator configuration, v0.4 formalization metadata, Zenodo metadata, and Palomar mechanical preflight workflow.

## Verification

Requires Lean `v4.35.0` (pinned in `lean-toolchain`) and Mathlib `v4.35.0` (pinned in `lake-manifest.json`).

```bash
lake build Challenge Solution
lake comparator --config comparator.json
```

All 25 compared theorems compile without `sorry` or compiler warnings in `Solution` and depend only on the standard Lean axioms `propext`, `Quot.sound`, and `Classical.choice`.

## References and disclosure

- Alejandro Rey Sanchez, *Accumulation points and small values of the group-theoretical Gauss function*, [`arXiv:2611.36760v1`](https://arxiv.org/abs/2611.36760v1) (November 2026).
- Alejandro Rey Sanchez, companion Lean 4 repository [`alex-reysa/gauss-group-function-lean`](https://github.com/alex-reysa/gauss-group-function-lean).

The proofs and Lean formalization were developed with automated assistance under human supervision and audited against `arXiv:2611.36760v1`. No independent human peer review has been performed yet.

## License

MIT. See [LICENSE](LICENSE).
