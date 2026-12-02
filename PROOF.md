# Group-Theoretical Gauss Function Below Three: Structural Classifications, Lower Bounds, and Witness Families

This document gives a self-contained mathematical exposition of the theorems formalized in Lean 4 in this repository, followed by a cross-reference table mapping every mathematical result to its Lean declaration.

---

## 1. Definitions and foundational identities

For a finite group $G$, define the subgroup-automorphism sum (`gaussSum`), its noncyclic part (`noncyclicGaussSum`), and the group-theoretical Gauss function (`gaussFun`):
$$
S(G) = \sum_{H \le G} |\operatorname{Aut}(H)|, \qquad S_{\mathrm{nc}}(G) = \sum_{\substack{H \le G \\ H \text{ noncyclic}}} |\operatorname{Aut}(H)|, \qquad f(G) = \frac{S(G)}{|G|} \in \mathbb{Q}.
$$

Three elementary identities in `Defs.lean` and `Embedding.lean` organize all subsequent estimates (these foundational properties and the abelian classification below $3$ were originally formalized by Alejandro Rey Sanchez in Section 7.1 of `arXiv:2611.36760v1` and are proved self-contained here):

1. **Cyclic contribution.** Grouping elements $g \in G$ by the cyclic subgroup $\langle g \rangle$ they generate gives $\sum_{H \le G \text{ cyclic}} |\operatorname{Aut}(H)| = \sum_{H \text{ cyclic}} \varphi(|H|) = |G|$ (`cyclic_gaussSum_eq_card`). Therefore (`gaussFun_eq_one_add`, `gaussFun_eq_one_iff_isCyclic`)
$$
f(G) = 1 + \frac{S_{\mathrm{nc}}(G)}{|G|} \ge 1,
$$
with equality if and only if $G$ is cyclic, and $f(G) < 3$ if and only if $S_{\mathrm{nc}}(G) < 2|G|$ (`gaussFun_lt_three_iff`).
2. **Coprime multiplicativity.** When $\gcd(|G|, |H|) = 1$, every subgroup of $G \times H$ splits as $A \times B$ (`subgroupProdEquivOfCoprime`) and $\operatorname{Aut}(A \times B) \cong \operatorname{Aut}(A) \times \operatorname{Aut}(B)$ (`mulAutProdEquivOfCoprime`), so $f(G \times H) = f(G) f(H)$ (`gaussFun_prod_of_coprime`).
3. **Embedding identity.** For any finite group $H$, every injective homomorphism $\iota : H \hookrightarrow G$ has image $K \cong H$, and two injections have the same image if and only if they differ by precomposition with an element of $\operatorname{Aut}(H)$. Consequently (`sum_card_mulAut_iso_eq_card_inj`),
$$
\sum_{\substack{K \le G \\ K \cong H}} |\operatorname{Aut}(K)| = |\operatorname{Inj}(H, G)|.
$$
Summing over pairwise non-isomorphic noncyclic models $H_1, \dots, H_m$ gives $S_{\mathrm{nc}}(G) \ge \sum_{i=1}^m |\operatorname{Inj}(H_i, G)|$ (`noncyclicGaussSum_ge_sum_inj`).

In Section 7.4 of `arXiv:2611.36760v1`, Rey Sanchez poses two open problems for general finite groups:
- **Problem 7.2.** Determine all finite groups $G$ with $f(G) < 3$.
- **Conjecture 7.1 (`conj:below-72`).** Show that $\operatorname{Im}(f) \cap [1, 7/2) = \{1, 2, 3\} \cup \{3 - 2^{-k} : k \ge 1\}$.

Every proof in this repository uses only elementary finite group theory and standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`), with no Feit-Thompson odd-order theorem, no classification of finite simple groups, and no reliance on the automorphism-order conjecture ($|\operatorname{Aut}(P)| \ge |P|$).

---

## 2. Abelian $p$-groups, modular $p$-groups, and cyclic-index-$2$ $2$-groups

### Abelian $p$-groups (`Embedding.lean`)
Counting homomorphisms into $G = \mathbb{Z}_{p^k} \times \mathbb{Z}_p$ ($k \ge 1$) via the embedding identity yields the exact formula (`gaussFun_zmod_pow_mul_zmod`)
$$
f(\mathbb{Z}_{p^k} \times \mathbb{Z}_p) = 2p - 1 - \frac{p - 1}{p^k}.
$$
In particular, for $p = 2$, $f(\mathbb{Z}_{2^k} \times \mathbb{Z}_2) = 3 - 2^{-k}$ (`gaussFun_two_pow_mul_two`, `witness_abelian_gaussFun_eq_three_sub_inv_two_pow`). For any abelian $p$-group $P$ of rank at least $3$ or type $(p^a, p^b)$ with $b \ge 2$, counting embeddings of $\mathbb{Z}_p^3$ or $\mathbb{Z}_{p^2} \times \mathbb{Z}_{p^2}$ forces $f(P) \ge 7/2$ (`abelian_pgroup_gaussFun_lt_seven_halves`, `abelian_pgroup_gaussFun_lt_three`).

### Modular $p$-groups and cyclic-index-$2$ $2$-groups (`ModularGroup.lean`)
For a prime $p$ and $n \ge 3$ (with $n \ge 4$ when $p = 2$), the modular $p$-group $M_{p^n}$ (`ModularPGroup p n`) is constructed explicitly on $\mathbb{Z}_{p^{n-1}} \times \mathbb{Z}_p$ with twist $1 + b \cdot p^{n-2}$. Computing its automorphism group gives $|\operatorname{Aut}(M_{p^n})| = (p - 1) p^{2n - 3}$ (`card_mulAut_modularPGroup`), and enumerating its noncyclic subgroups yields (`gaussFun_modularPGroup`, `gaussFun_modularTwoGroup`, `witness_modular_gaussFun_eq_three_sub_inv_two_pow`):
$$
f(M_{p^n}) = 2p - 1 - \frac{p - 1}{p^{n-1}}, \qquad f(M_{2^n}) = 3 - 2^{-(n-1)} \quad (n \ge 4).
$$

For the three remaining non-abelian $2$-groups of order $2^n$ having a cyclic subgroup of index $2$, explicit automorphism counts and noncyclic subgroup towers yield strict lower bounds above $3$:
- Dihedral $2$-groups $D_{2^n}$ (`DihedralGroup (2^(n-1))`, $n \ge 3$): $|\operatorname{Aut}(D_{2^n})| = 2^{2n - 3}$ (`card_mulAut_dihedral_two_pow`) and $f(D_{2^n}) \ge 7/2$ (`gaussFun_dihedral_two_pow_ge`).
- Generalized quaternion groups $Q_{2^n}$ (`QuaternionGroup (2^(n-2))`, $n \ge 3$): $|\operatorname{Aut}(Q_8)| = 24$, $|\operatorname{Aut}(Q_{2^n})| = 2^{2n - 3}$ for $n \ge 4$, and $f(Q_{2^n}) \ge 4$ (`gaussFun_quaternion_two_pow_ge`).
- Semidihedral groups $SD_{2^n}$ (`SemidihedralGroup n`, $n \ge 4$): $|\operatorname{Aut}(SD_{2^n})| = 2^{2n - 3}$ (`card_mulAut_semidihedral`) and $f(SD_{2^n}) \ge 17/4$ (`gaussFun_semidihedral_ge`).

---

## 3. Complete classification of finite $p$-groups and nilpotent groups below $3$ (`PGroupClassification.lean`)

### Elementary abelian rank-three and odd $p$-group lower bounds
1. **Normal $\mathbb{Z}_2^3$ bound (`pgroup_normal_elemAb_three_gaussFun_ge`, `twoGroup_normal_elemAb_three_gaussFun_ge_bound`).** Suppose a finite $2$-group $P$ contains a normal elementary abelian subgroup $E \cong \mathbb{Z}_2^3$. Using $|\operatorname{Aut}(E)| = |\operatorname{GL}_3(\mathbb{F}_2)| = 168$, counting noncyclic subgroups in the centralizer $C_P(E)$ and outer layers above $E$ yields
$$
f(P) \ge \frac{137}{32} > 4.
$$
2. **Odd noncyclic $p$-group bound (`odd_pgroup_noncyclic_gaussFun_ge_sharp`, `odd_pgroup_noncyclic_gaussFun_ge`, `odd_pgroup_noncyclic_gaussFun_ge_thirtyseven_ninths`).** Every noncyclic finite $p$-group $P$ of odd prime order $p \ge 3$ has a normal elementary abelian subgroup of order $p^2$ (via the classical classification `exists_normal_elemAb_two_or_dihedral_quaternion_semidihedral`). Analyzing $C_P(E)$ and the embedding count of $\mathbb{Z}_p \times \mathbb{Z}_p$ proves
$$
f(P) \ge 1 + \frac{(p^2 - 1)(p^2 - p)}{p^2} \cdot \frac{1}{p} \quad \text{and globally} \quad f(P) \ge \frac{37}{9} > 4.
$$

### Complete $p$-group and nilpotent classifications
For a noncyclic finite $2$-group $P$ not isomorphic to $\mathbb{Z}_{2^k} \times \mathbb{Z}_2$ ($k \ge 1$) or $M_{2^n}$ ($n \ge 4$), we prove $f(P) > 3$ (`pgroup_gaussFun_gt_three_of_not_classified`) by splitting according to maximal normal elementary abelian rank:
- No normal $V_4$: `exists_normal_elemAb_two_or_dihedral_quaternion_semidihedral` classifies $P$ as $D_{2^n}$, $Q_{2^n}$, or $SD_{2^n}$, where $f(P) \ge 7/2 > 3$.
- Normal $\mathbb{Z}_2^3$: $f(P) \ge 137/32 > 3$.
- Maximal normal elementary abelian subgroup $E \cong V_4$: the centralizer $C = C_P(E)$ has index $1$ or $2$ in $P$ and contains no normal $\mathbb{Z}_2^3$ in $P$. Analyzing the structure of $C$ (cyclic-over-$V_4$ and $T_{2^{c+2}} = V_4 \rtimes \mathbb{Z}_{2^c}$ via explicit generators and $\operatorname{Aut}$ bounds) forces $f(P) > 3$ outside the classified families.

Combining all cases settles Problem 7.2 on finite $p$-groups and finite nilpotent groups (`pgroup_gaussFun_lt_three_classification`, `pgroup_gaussFun_not_three`, `nilpotent_gaussFun_lt_three_classification`, `nilpotent_gaussFun_values_below_three`):
- A finite $p$-group $P$ satisfies $f(P) < 3$ if and only if $P$ is cyclic, $\mathbb{Z}_{2^k} \times \mathbb{Z}_2$ ($p = 2$, $k \ge 1$), or $M_{2^n}$ ($p = 2$, $n \ge 4$). Moreover, $f(P) \ne 3$ for every finite $p$-group $P$.
- Every noncyclic $p$-group satisfies $f(P) \ge 5/2$, with equality if and only if $P \cong V_4$ (`pgroup_noncyclic_gaussFun_ge_five_halves`, `pgroup_gaussFun_eq_five_halves_iff`).
- By Sylow decomposition of finite nilpotent groups and coprime multiplicativity, a finite nilpotent group $G$ satisfies $f(G) < 3$ if and only if $G$ is cyclic, $(\mathbb{Z}_{2^k} \times \mathbb{Z}_2) \times \mathbb{Z}_m$ ($k \ge 1$, $m \ge 1$ odd), or $M_{2^n} \times \mathbb{Z}_m$ ($n \ge 4$, $m \ge 1$ odd), and every such value equals $1$ or $3 - 2^{-k}$ ($k \ge 1$).

---

## 4. Exact formula and classification below $4$ for all-Sylow-cyclic ($Z$-) groups (`ZGroupFormula.lean`)

A finite group $G$ is a **$Z$-group** if every Sylow subgroup of $G$ is cyclic.

1. **Burnside's normal $p$-complement theorem and Holder's structure theorem.** Using the transfer homomorphism `MonoidHom.transfer`, we prove Burnside's theorem (`exists_normal_complement_of_sylow_le_center_normalizer`): if a Sylow $p$-subgroup $P$ lies in the center of $N_G(P)$, then $G$ has a normal $p$-complement. Iterated at the smallest prime divisor of $|G|$, this yields Holder's theorem (`allSylowCyclic_equiv_coprimeMetacyclic`): every finite $Z$-group is isomorphic to a split coprime metacyclic group $\mathbb{Z}_u \rtimes_r \mathbb{Z}_v$ (`CoprimeMetacyclic u v r`) with $\gcd(u, v) = 1$, $u$ odd, $r^v = 1$, and nontrivial action on every prime divisor of $u$ (when $u = |[G, G]|$).
2. **Exact closed-form formula (`gaussFun_coprimeMetacyclic_eq`).** For $G = \mathbb{Z}_u \rtimes_r \mathbb{Z}_v$ with $\gcd(u, v) = 1$, $r^v = 1$, and nontrivial action on each $p \mid u$, classifying all subgroups of $G$ by their intersection $d \mid u$ with $\mathbb{Z}_u$ and projection $e \mid v$ onto $\mathbb{Z}_v$, and computing $|\operatorname{Aut}(\mathbb{Z}_d \rtimes \mathbb{Z}_e)|$, gives
$$
f(\mathbb{Z}_u \rtimes_r \mathbb{Z}_v) = 1 + \frac{1}{v} \sum_{e \mid v} \varphi(e) \sum_{\emptyset \ne T \subseteq P_{\mathrm{act}}(e)} \frac{\prod_{p \in T} (p^{v_p(u)} - 1)}{\varphi\bigl(\operatorname{lcm}_{p \in T} \operatorname{ord}_p(r^{v/e})\bigr)},
$$
where $P_{\mathrm{act}}(e)$ (`activePrimes`) is the set of primes $p \mid u$ on which $r^{v/e}$ acts nontrivially.
3. **Singleton lower bound and classification below $4$.** Dropping subsets $T$ with $|T| \ge 2$ gives (`gaussFun_coprimeMetacyclic_ge_singleton`, `gaussFun_coprimeMetacyclic_gt_singleton_of_two_le_primeFactors`)
$$
f(\mathbb{Z}_u \rtimes_r \mathbb{Z}_v) \ge 1 + \sum_{p \mid u} \frac{(d(m_p) - 1)(p^{v_p(u)} - 1)}{m_p},
$$
with strict inequality whenever $u$ has at least two distinct prime divisors, where $m_p = \operatorname{ord}_p(r) \ge 2$ (`primeActionOrder`). Since $m_p \mid p - 1$, each summand is a positive integer when $v_p(u) = 1$ and strictly larger when $v_p(u) \ge 2$. Exhausting small values of that sum establishes (`allSylowCyclic_gaussFun_no_gap_lt_four`, `allSylowCyclic_gaussFun_lt_three_classification`, `allSylowCyclic_gaussFun_eq_two_classification`, `allSylowCyclic_gaussFun_eq_three_classification`):
- Every $Z$-group satisfies $f(G) \in \{1, 2, 3\}$ or $f(G) \ge 4$. No $Z$-group takes a value in $(2, 3) \cup (3, 4)$.
- $f(G) = 2$ if and only if $G \cong (\mathbb{Z}_3 \rtimes_{-1} \mathbb{Z}_{2^k}) \times \mathbb{Z}_m$ ($k \ge 1$, $m \ge 1$, $\gcd(m, 6) = 1$).
- $f(G) = 3$ if and only if $G \cong (\mathbb{Z}_p \rtimes_r \mathbb{Z}_{q^k}) \times \mathbb{Z}_m$ ($p = 2q + 1$ primes, $\operatorname{ord}(r) = q$, $k \ge 1$, $m \ge 1$, $\gcd(m, pq) = 1$) or $G \cong (\mathbb{Z}_5 \rtimes_2 \mathbb{Z}_{2^k}) \times \mathbb{Z}_m$ ($k \ge 2$, $m \ge 1$, $\gcd(m, 10) = 1$).

---

## 5. Coprime semidirect products and cyclic-maximal Sylow $2$-subgroups (`SemidirectMonotonicity.lean`, `CyclicMaximalSylowTwo.lean`)

### Coprime semidirect monotonicity (`SemidirectMonotonicity.lean`)
Suppose $G = K \rtimes P$ with $K \trianglelefteq G$ and $\gcd(|K|, |P|) = 1$. Define the family of **coprime direct subgroups** (`IsCoprimeDirectSubgroup K P M`): subgroups of the form $(L \sqcup J)^t$ where $L \le P$ is noncyclic, $J \le C_K(L)$, and $t \in K$. Each such subgroup is noncyclic, and counting its automorphisms via coprime splitting together with conjugation orbits under $K$ proves (`card_mul_noncyclicGaussSum_le_sum_coprimeDirect`, `coprime_semidirect_gaussFun_mono`, `coprime_semidirectProduct_gaussFun_mono`)
$$
|K| \cdot S_{\mathrm{nc}}(P) \le \sum_{M \in \mathcal{S}_{\mathrm{direct}}} |\operatorname{Aut}(M)| \le S_{\mathrm{nc}}(G), \qquad \text{hence} \qquad f(P) \le f(G).
$$

### Nontrivial coprime action of a noncyclic $p$-group (`CyclicMaximalSylowTwo.lean`)
If $G = K \rtimes P$ with $\gcd(|K|, |P|) = 1$, $P$ a noncyclic $p$-group, and $P$ acting nontrivially on $K$, then `coprime_semidirect_nontrivial_action_gt_three` proves strictly $f(G) > 3$:
- If $P$ is not isomorphic to $\mathbb{Z}_{2^k} \times \mathbb{Z}_2$ ($k \ge 1$) or $M_{2^n}$ ($n \ge 4$), then $f(P) > 3$ by the $p$-group classification, and monotonicity gives $f(G) \ge f(P) > 3$.
- Otherwise $p = 2$ and $P$ is $\mathbb{Z}_{2^k} \times \mathbb{Z}_2$ or $M_{2^n}$. Since $P$ acts nontrivially on the odd-order group $K$, we extract a minimal $P$-invariant subgroup $Q \le K$ (an elementary abelian $q$-group for an odd prime $q$) on which some $2$-element $x \in P$ acts by inversion. The resulting noncyclic subgroups of $Q \rtimes P$ outside $\mathcal{S}_{\mathrm{direct}}$ contribute more than $2^{-k} |G|$ (respectively $2^{-(n-1)} |G|$) to $S_{\mathrm{nc}}(G)$, pushing $f(G)$ strictly above $3$.

### Sharp boundary witness families $V_4 \rtimes \mathbb{Z}_{3^k}$ and $Q_8 \rtimes \mathbb{Z}_{3^k}$
For $k \ge 1$, letting $\mathbb{Z}_{3^k}$ act via the canonical order-$3$ automorphism on $V_4$ (`VFourSemidirectThreePow k`) and on $Q_8$ (`QEightSemidirectThreePow k`), direct classification of all noncyclic subgroups and their automorphism counts establishes (`witness_vfour_semidirect_gaussFun_eq_seven_halves`, `witness_qeight_semidirect_gaussFun_eq_three`):
$$
f(V_4 \rtimes \mathbb{Z}_{3^k}) = \frac{7}{2}, \qquad f(Q_8 \rtimes \mathbb{Z}_{3^k}) = 3 \qquad (k \ge 1).
$$

### Cyclic-maximal Sylow $2$-subgroups
Using a self-contained minimal-counterexample proof of Frobenius's normal $p$-complement criterion via transfer, every finite group whose Sylow $2$-subgroup $P$ is $\mathbb{Z}_{2^k} \times \mathbb{Z}_2$ ($k \ge 2$) or $M_{2^n}$ ($n \ge 4$) has only $2$-power automorphism groups on every non-$\Omega_1$ $2$-subgroup and no odd-order fusion on $\Omega_1(P)$ in $N_G(Q)/C_G(Q)$, so $G$ automatically admits a normal $2$-complement (`automatic_normal_two_complement_twoPowMulTwo_or_modular`).

When $G$ has **no** normal $2$-complement and its Sylow $2$-subgroup $P$ is one of the six cyclic-maximal noncyclic families ($V_4$, $\mathbb{Z}_{2^k} \times \mathbb{Z}_2$ for $k \ge 2$, $M_{2^n}$ for $n \ge 4$, $D_{2^n}$ for $n \ge 3$, $Q_{2^n}$ for $n \ge 3$, or $SD_{2^n}$ for $n \ge 4$):
- $\mathbb{Z}_{2^k} \times \mathbb{Z}_2$ ($k \ge 2$) and $M_{2^n}$ ($n \ge 4$) are impossible by the automatic normal $2$-complement theorem.
- For $V_4$, Frobenius's theorem supplies a $2$-local subgroup $N_G(V_4)/C_G(V_4)$ of order $3$, producing a local $V_4 \rtimes H$ tower whose noncyclic subgroups force $f(G) \ge 7/2 \ge 3$.
- For $D_{2^n}$, $Q_{2^n}$, and $SD_{2^n}$, either $G$ has a normal $2$-complement (where coprime monotonicity gives $f(G) \ge f(P) \ge 7/2 > 3$) or Frobenius's theorem forces an odd-order local automorphism of a $2$-subgroup $Q \le P$ (reducing to a $V_4 \rtimes H$ or $Q_8 \rtimes H$ normalizer tower), which forces $f(G) \ge 3$ unconditionally (`no_normal_two_complement_cyclicMaximal_sylowTwo_ge_three`, `dihedral_quaternion_semidihedral_sylowTwo_ge_three`).

---

## 6. Universal centerless-spectrum bound and even-order simple groups (`CenterlessSpectrum.lean`)

1. **Universal centerless-spectrum lower bound (`centerless_spectrum_gaussFun_ge`, `centerless_spectrum_ge_one_add_card`).** For any nontrivial centerless subgroup $H \le G$ ($Z(H) = 1$) and any abelian subgroup $L \le C_G(H)$, we prove $|\operatorname{Aut}(H)| \cdot |\operatorname{Aut}(L)| \cdot |\operatorname{Hom}(H, L)| \le |\operatorname{Aut}(H \times L)|$ (`card_mulAut_prod_ge_of_centerless`). Summing over `centerlessProducts G H` (all subgroups $M = H^g \cdot L$ with $g \in G$ and $L \le C_G(H^g)$ cyclic) yields a full contribution of at least $|G|$ to $S_{\mathrm{nc}}(G)$ (`card_le_sum_centerlessProducts`). Because $M / Z(M) \cong H$ (`quotient_center_mulEquiv_of_mem_centerlessProducts`), pairwise non-isomorphic nontrivial centerless subgroups $H_1, \dots, H_k$ have pairwise disjoint product families (`disjoint_centerlessProducts`), yielding
$$
1 + k \le f(G).
$$
2. **Elementary Baer-Suzuki involution theorem (`baer_suzuki_involution`).** Using the pure finite-group-theoretic $2$-Zipper Lemma (no character theory and no Feit-Thompson theorem), if $t \in G$ is an involution such that $t \cdot t^g$ has $2$-power order for every $g \in G$, then $\langle t^G \rangle$ is a $2$-group.
3. **Even-order non-abelian simple subgroups (`even_simple_subgroup_ge_three`, `even_nonabelian_simple_ge_three`).** If $T \le G$ is a finite even-order non-abelian simple subgroup, Cauchy's theorem gives an involution $t \in T$. Because $T$ is simple and not a $2$-group, `baer_suzuki_involution` produces $g \in T$ such that $t \cdot t^g$ has an odd prime factor $p$ in its order, yielding a dihedral subgroup $D_{2p} \le T$ (`exists_dihedral_odd_prime_of_even_nonabelian_simple`). Now $D_{2p}$ and $T$ are two non-isomorphic nontrivial centerless subgroups of $G$ (as $D_{2p}$ is solvable of order $2p$ while $T$ is non-abelian simple), so the centerless-spectrum theorem with $k = 2$ gives $f(G) \ge 1 + 2 = 3$.

---

## 7. Cross-reference table

| Mathematical result | Lean file | Declaration (`GaussGroupFunction.*`) |
|---|---|---|
| Core definitions (`gaussSum`, `gaussFun`, `ModularPGroup`, `SemidihedralGroup`, `CoprimeMetacyclic`, `zmodFiveUnitTwo`, `VFourSemidirectThreePow`, `QEightSemidirectThreePow`) | `Challenge.lean`, `GaussGroupFunction/ChallengeDefs.lean` | `gaussSum`, `gaussFun`, `ModularPGroup`, `SemidihedralGroup`, `CoprimeMetacyclic`, `zmodFiveUnitTwo`, `VFourSemidirectOdd`, `VFourSemidirectThreePow`, `QEightSemidirectOdd`, `QEightSemidirectThreePow` |
| Cyclic identity, $f(G) = 1 \iff G$ cyclic, coprime multiplicativity | `GaussGroupFunction/Defs.lean` | `noncyclicGaussSum`, `cyclic_gaussSum_eq_card`, `gaussFun_eq_one_add`, `gaussFun_eq_one_iff_isCyclic`, `gaussFun_lt_three_iff`, `mulAutProdEquivOfCoprime`, `subgroupProdEquivOfCoprime`, `gaussFun_prod_of_coprime` |
| Embedding identity, rank-2 abelian formula, abelian $p$-group classification below $7/2$ and $3$ | `GaussGroupFunction/Embedding.lean`, `GaussGroupFunction/MainTheorems.lean` | `sum_card_mulAut_iso_eq_card_inj`, `noncyclicGaussSum_ge_sum_inj`, `gaussFun_zmod_pow_mul_zmod`, `gaussFun_two_pow_mul_two`, `abelian_pgroup_gaussFun_lt_seven_halves`, `abelian_pgroup_gaussFun_lt_three`, `witness_abelian_gaussFun_eq_three_sub_inv_two_pow` |
| Modular $p$-group formula and dihedral / quaternion / semidihedral lower bounds | `GaussGroupFunction/ModularGroup.lean`, `GaussGroupFunction/MainTheorems.lean` | `card_mulAut_modularPGroup`, `gaussFun_modularPGroup`, `gaussFun_modularTwoGroup`, `gaussFun_dihedral_two_pow_ge`, `gaussFun_quaternion_two_pow_ge`, `gaussFun_semidihedral_ge`, `witness_modular_gaussFun_eq_three_sub_inv_two_pow` |
| Normal $\mathbb{Z}_2^3$ bound ($137/32$), odd $p$-group bound ($37/9$), complete $p$-group and nilpotent classifications below $3$, $f(P) \ne 3$ | `GaussGroupFunction/PGroupClassification.lean`, `GaussGroupFunction/MainTheorems.lean` | `pgroup_normal_elemAb_three_gaussFun_ge`, `twoGroup_normal_elemAb_three_gaussFun_ge_bound`, `odd_pgroup_noncyclic_gaussFun_ge`, `odd_pgroup_noncyclic_gaussFun_ge_thirtyseven_ninths`, `exists_normal_elemAb_two_or_dihedral_quaternion_semidihedral`, `pgroup_gaussFun_lt_three_classification`, `pgroup_gaussFun_not_three`, `pgroup_noncyclic_gaussFun_ge_five_halves`, `pgroup_gaussFun_eq_five_halves_iff`, `nilpotent_gaussFun_lt_three_classification`, `nilpotent_gaussFun_values_below_three` |
| Burnside normal $p$-complement, Holder $Z$-group theorem, exact $Z$-group formula, classification below $4$, witnesses at $2$ and $3$ | `GaussGroupFunction/ZGroupFormula.lean`, `GaussGroupFunction/MainTheorems.lean` | `exists_normal_complement_of_sylow_le_center_normalizer`, `allSylowCyclic_equiv_coprimeMetacyclic`, `gaussFun_coprimeMetacyclic_eq`, `gaussFun_coprimeMetacyclic_ge_singleton`, `allSylowCyclic_gaussFun_no_gap_lt_four`, `allSylowCyclic_gaussFun_lt_three_classification`, `allSylowCyclic_gaussFun_eq_two_classification`, `allSylowCyclic_gaussFun_eq_three_classification`, `witness_gaussFun_eq_two`, `witness_zgroup_gaussFun_eq_three` |
| Internal and external coprime semidirect monotonicity | `GaussGroupFunction/SemidirectMonotonicity.lean`, `GaussGroupFunction/MainTheorems.lean` | `IsCoprimeDirectSubgroup`, `card_mul_noncyclicGaussSum_le_sum_coprimeDirect`, `coprime_semidirect_gaussFun_mono`, `coprime_semidirectProduct_gaussFun_mono` |
| Nontrivial coprime $p$-group action bound ($> 3$), $Q_8 \rtimes \mathbb{Z}_{3^k}$ ($= 3$), $V_4 \rtimes \mathbb{Z}_{3^k}$ ($= 7/2$), cyclic-maximal Sylow $2$-subgroup theorems | `GaussGroupFunction/CyclicMaximalSylowTwo.lean`, `GaussGroupFunction/MainTheorems.lean` | `coprime_semidirect_nontrivial_action_gt_three`, `witness_qeight_semidirect_gaussFun_eq_three`, `witness_vfour_semidirect_gaussFun_eq_seven_halves`, `automatic_normal_two_complement_twoPowMulTwo_or_modular`, `no_normal_two_complement_cyclicMaximal_sylowTwo_ge_three`, `dihedral_quaternion_semidihedral_sylowTwo_ge_three` |
| Universal centerless-spectrum bound ($1 + k \le f(G)$), Baer-Suzuki involution theorem, even-order simple group bound ($3 \le f(G)$) | `GaussGroupFunction/CenterlessSpectrum.lean`, `GaussGroupFunction/MainTheorems.lean` | `card_mulAut_prod_ge_of_centerless`, `centerlessProducts`, `disjoint_centerlessProducts`, `centerless_spectrum_ge_one_add_card`, `baer_suzuki_involution`, `exists_dihedral_odd_prime_of_even_nonabelian_simple`, `even_simple_subgroup_ge_three`, `even_nonabelian_simple_ge_three` |

---

## 8. References and verification note

- A. Rey Sanchez, *Accumulation points and small values of the group-theoretical Gauss function*, `arXiv:2611.36760v1` (November 2026). [arXiv:2611.36760v1](https://arxiv.org/abs/2611.36760v1)
- A. Rey Sanchez, companion Lean 4 repository [alex-reysa/gauss-group-function-lean](https://github.com/alex-reysa/gauss-group-function-lean).

**Verification and disclosure.** The formalization in `Challenge.lean`, `Solution.lean`, and `GaussGroupFunction/*.lean` compiles sorry-free in `Solution` under Lean `v4.35.0` using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`) and is configured for Palomar Comparator verification (`comparator.json`). The proofs and Lean formalization were developed with automated assistance under human supervision and audited against `arXiv:2611.36760v1`. No independent human peer review has been performed yet.
