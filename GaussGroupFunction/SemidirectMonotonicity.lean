module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import GaussGroupFunction.Defs

/-!
# Coprime Semidirect Monotonicity for the Group-Theoretical Gauss Function

Proves exact coprime semidirect monotonicity `gaussFun P ≤ gaussFun G` whenever
`G = K ⋊ P` with `K` normal in `G` and `gcd(|K|, |P|) = 1` (both internally for a
coprime complement `P` of `K ◅ G`, and externally for `SemidirectProduct N H φ`).

Also exports the direct-subgroup predicate `IsCoprimeDirectSubgroup K P M` (capturing
subgroups `(L ⊔ J)^t` with `L ≤ P` noncyclic, `t ∈ K`, and `J ≤ C_K(L)`), its
noncyclic quotient-projection property, and the sharp lower bound
`|K| * noncyclicGaussSum P ≤ ∑_{M ∈ S_direct} |Aut(M)|`.
-/

set_option autoImplicit false

@[expose] public section

namespace GaussGroupFunction

open scoped BigOperators

/-! ### Internal direct product and coprime order helpers -/

private theorem eq_one_of_pow_coprime' {G : Type*} [Group G] {g : G} {m n : ℕ}
    (hm : g ^ m = 1) (hn : g ^ n = 1) (hcop : Nat.Coprime m n) : g = 1 := by
  have hd1 : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hm
  have hd2 : orderOf g ∣ n := orderOf_dvd_of_pow_eq_one hn
  have h1 : orderOf g = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
  exact orderOf_eq_one_iff.mp h1

/-- If `L ⊓ J = ⊥` and `J` centralizes `L`, then every element of `L ⊔ J` factors as `l * j`
with `l ∈ L` and `j ∈ J`. -/
private theorem mem_sup_iff_exists_mul_of_le_centralizer {G : Type*} [Group G]
    {L J : Subgroup G} (hcent : J ≤ Subgroup.centralizer (L : Set G)) {x : G} :
    x ∈ L ⊔ J ↔ ∃ l ∈ L, ∃ j ∈ J, x = l * j := by
  have hcomm : ∀ l ∈ L, ∀ j ∈ J, l * j = j * l := fun l hl j hj =>
    Subgroup.mem_centralizer_iff.mp (hcent hj) l hl
  let S : Subgroup G :=
    { carrier := {x : G | ∃ l ∈ L, ∃ j ∈ J, x = l * j}
      one_mem' := ⟨1, L.one_mem, 1, J.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨l₁, hl₁, j₁, hj₁, rfl⟩ ⟨l₂, hl₂, j₂, hj₂, rfl⟩
        refine ⟨l₁ * l₂, L.mul_mem hl₁ hl₂, j₁ * j₂, J.mul_mem hj₁ hj₂, ?_⟩
        calc
          l₁ * j₁ * (l₂ * j₂) = l₁ * (j₁ * l₂) * j₂ := by group
          _ = l₁ * (l₂ * j₁) * j₂ := by rw [← hcomm l₂ hl₂ j₁ hj₁]
          _ = l₁ * l₂ * (j₁ * j₂) := by group
      inv_mem' := by
        rintro _ ⟨l, hl, j, hj, rfl⟩
        refine ⟨l⁻¹, L.inv_mem hl, j⁻¹, J.inv_mem hj, ?_⟩
        rw [mul_inv_rev, hcomm l⁻¹ (L.inv_mem hl) j⁻¹ (J.inv_mem hj)] }
  have hEq : L ⊔ J = S := by
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · intro l hl
        exact ⟨l, hl, 1, J.one_mem, by simp⟩
      · intro j hj
        exact ⟨1, L.one_mem, j, hj, by simp⟩
    · rintro _ ⟨l, hl, j, hj, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hl) (Subgroup.mem_sup_right hj)
  rw [hEq]
  rfl

/-- Internal direct product equivalence `L × J ≃* (L ⊔ J)` when `L ⊓ J = ⊥` and `J ≤ C_G(L)`. -/
private noncomputable def supMulEquivProdOfCentralizer {G : Type*} [Group G]
    (L J : Subgroup G) (hinf : L ⊓ J = ⊥) (hcent : J ≤ Subgroup.centralizer (L : Set G)) :
    L × J ≃* (L ⊔ J : Subgroup G) := by
  have hcomm : ∀ l ∈ L, ∀ j ∈ J, l * j = j * l := fun l hl j hj =>
    Subgroup.mem_centralizer_iff.mp (hcent hj) l hl
  let φ : L × J →* (L ⊔ J : Subgroup G) :=
    { toFun := fun p => ⟨(p.1 : G) * (p.2 : G),
        Subgroup.mul_mem _ (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun ⟨l₁, j₁⟩ ⟨l₂, j₂⟩ => by
        apply Subtype.ext
        change ((l₁ : G) * (l₂ : G)) * ((j₁ : G) * (j₂ : G)) =
          ((l₁ : G) * (j₁ : G)) * ((l₂ : G) * (j₂ : G))
        calc
          (l₁ : G) * (l₂ : G) * ((j₁ : G) * (j₂ : G)) =
              (l₁ : G) * ((l₂ : G) * (j₁ : G)) * (j₂ : G) := by group
          _ = (l₁ : G) * ((j₁ : G) * (l₂ : G)) * (j₂ : G) := by rw [hcomm l₂ l₂.2 j₁ j₁.2]
          _ = (l₁ : G) * (j₁ : G) * ((l₂ : G) * (j₂ : G)) := by group }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one']
    intro ⟨l, j⟩
    constructor
    · intro h
      have hval : (l : G) * (j : G) = 1 := congrArg Subtype.val h
      have hlj : (l : G) = (j : G)⁻¹ := eq_inv_of_mul_eq_one_left hval
      have hl_mem : (l : G) ∈ L ⊓ J := ⟨l.2, hlj.symm ▸ J.inv_mem j.2⟩
      rw [hinf, Subgroup.mem_bot] at hl_mem
      have hj_mem : (j : G) = 1 := by
        rw [hl_mem] at hval
        simpa using hval
      exact Prod.ext (Subtype.ext hl_mem) (Subtype.ext hj_mem)
    · intro h
      rw [h, map_one]
  have hsurj : Function.Surjective φ := by
    intro ⟨x, hx⟩
    obtain ⟨l, hl, j, hj, rfl⟩ := (mem_sup_iff_exists_mul_of_le_centralizer hcent).mp hx
    exact ⟨(⟨l, hl⟩, ⟨j, hj⟩), rfl⟩
  exact MulEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-! ### Direct-subgroup family for coprime semidirect complements -/

/-- A subgroup `M ≤ G` of the form `(L ⊔ J)^t` where `L ≤ P` is noncyclic, `t ∈ K`,
and `J ≤ K ⊓ C_G(L)`. -/
def IsCoprimeDirectSubgroup {G : Type*} [Group G] (K P M : Subgroup G) : Prop :=
  ∃ (L J : Subgroup G) (t : K),
    L ≤ P ∧ ¬ IsCyclic L ∧ J ≤ K ⊓ Subgroup.centralizer (L : Set G) ∧
      M = (L ⊔ J).map (MulAut.conj (t : G)).toMonoidHom

theorem not_isCyclic_map_mk'_of_isCoprimeDirectSubgroup {G : Type*} [Group G]
    (K P M : Subgroup G) [K.Normal] (hinf : K ⊓ P = ⊥)
    (hM : IsCoprimeDirectSubgroup K P M) :
    ¬ IsCyclic (M.map (QuotientGroup.mk' K)) := by
  obtain ⟨L, J, t, hLP, hLnc, hJKC, rfl⟩ := hM
  have hJK : J ≤ K := hJKC.trans inf_le_left
  have hmap_eq :
      ((L ⊔ J).map (MulAut.conj (t : G)).toMonoidHom).map (QuotientGroup.mk' K) =
        L.map (QuotientGroup.mk' K) := by
    ext q
    simp only [Subgroup.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨l, hl, j, hj, rfl⟩ :=
        (mem_sup_iff_exists_mul_of_le_centralizer (hJKC.trans inf_le_right)).mp hx
      refine ⟨l, hl, ?_⟩
      have htK : QuotientGroup.mk' K (t : G) = 1 :=
        (QuotientGroup.eq_one_iff (t : G)).mpr t.2
      have hjK : QuotientGroup.mk' K j = 1 :=
        (QuotientGroup.eq_one_iff j).mpr (hJK hj)
      simp [map_mul, map_inv, htK, hjK]
    · rintro ⟨l, hl, rfl⟩
      refine ⟨(t : G) * l * (t : G)⁻¹, ⟨l, Subgroup.mem_sup_left hl, rfl⟩, ?_⟩
      have htK : QuotientGroup.mk' K (t : G) = 1 :=
        (QuotientGroup.eq_one_iff (t : G)).mpr t.2
      simp [map_mul, map_inv, htK]
  rw [hmap_eq]
  let f : L →* G ⧸ K := (QuotientGroup.mk' K).comp L.subtype
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_one']
    intro ⟨l, hl⟩
    constructor
    · intro h
      have hlK : l ∈ K := (QuotientGroup.eq_one_iff l).mp h
      have hlKP : l ∈ K ⊓ P := ⟨hlK, hLP hl⟩
      rw [hinf, Subgroup.mem_bot] at hlKP
      exact Subtype.ext hlKP
    · intro h
      rw [h, map_one]
  have hfrange : f.range = L.map (QuotientGroup.mk' K) := by
    ext q
    simp [f, Subgroup.mem_map]
  have e : L ≃* L.map (QuotientGroup.mk' K) :=
    (MonoidHom.ofInjective hfinj).trans (MulEquiv.subgroupCongr hfrange)
  intro hcyc
  exact hLnc ((isCyclic_iff_of_mulEquiv e).mpr hcyc)

theorem not_isCyclic_of_isCoprimeDirectSubgroup {G : Type*} [Group G]
    (K P M : Subgroup G) [K.Normal] (hinf : K ⊓ P = ⊥)
    (hM : IsCoprimeDirectSubgroup K P M) :
    ¬ IsCyclic M := by
  intro hcyc
  have hmap_cyc : IsCyclic (M.map (QuotientGroup.mk' K)) := by
    let φ : M →* M.map (QuotientGroup.mk' K) :=
      { toFun := fun m => ⟨QuotientGroup.mk' K m.1, Subgroup.mem_map_of_mem _ m.2⟩
        map_one' := by apply Subtype.ext; simp
        map_mul' := fun x y => by apply Subtype.ext; simp }
    have hsurj : Function.Surjective φ := by
      rintro ⟨_, ⟨m, hm, rfl⟩⟩
      exact ⟨⟨m, hm⟩, rfl⟩
    exact isCyclic_of_surjective φ hsurj
  exact not_isCyclic_map_mk'_of_isCoprimeDirectSubgroup K P M hinf hM hmap_cyc

/-! ### Uniqueness and cardinality of the direct-subgroup family -/

private theorem conj_inf_eq_of_le {G : Type*} [Group G]
    {K L J : Subgroup G} {t : K} (hinf : K ⊓ L = ⊥)
    (hJK : J ≤ K) (hcent : J ≤ Subgroup.centralizer (L : Set G)) :
    (L ⊔ J).map (MulAut.conj (t : G)).toMonoidHom ⊓ K =
      J.map (MulAut.conj (t : G)).toMonoidHom := by
  ext y
  simp only [Subgroup.mem_inf, Subgroup.mem_map]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hconjK⟩
    obtain ⟨l, hl, j, hj, rfl⟩ := (mem_sup_iff_exists_mul_of_le_centralizer hcent).mp hx
    have hljK : l * j ∈ K := by
      have h1 := K.mul_mem (K.inv_mem t.2) (K.mul_mem hconjK t.2)
      simpa [mul_assoc] using h1
    have hlK : l ∈ K := by
      have h1 := K.mul_mem hljK (K.inv_mem (hJK hj))
      simpa [mul_assoc] using h1
    have hl1 : l = 1 := by
      have hmem : l ∈ K ⊓ L := ⟨hlK, hl⟩
      rwa [hinf, Subgroup.mem_bot] at hmem
    subst hl1
    exact ⟨j, hj, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨j, Subgroup.mem_sup_right hj, rfl⟩, ?_⟩
    exact K.mul_mem (K.mul_mem t.2 (hJK hj)) (K.inv_mem t.2)

private theorem mem_conj_left_iff_pow_eq_one {G : Type*} [Group G] [Fintype G]
    {K P L J : Subgroup G} [Fintype K] [Fintype P] {t : K}
    (hLP : L ≤ P) (hJK : J ≤ K) (hcent : J ≤ Subgroup.centralizer (L : Set G))
    (hcop : Nat.Coprime (Fintype.card K) (Fintype.card P)) (y : G) :
    y ∈ L.map (MulAut.conj (t : G)).toMonoidHom ↔
      y ∈ (L ⊔ J).map (MulAut.conj (t : G)).toMonoidHom ∧ y ^ Fintype.card P = 1 := by
  have hcomm : ∀ l ∈ L, ∀ j ∈ J, l * j = j * l := fun l hl j hj =>
    Subgroup.mem_centralizer_iff.mp (hcent hj) l hl
  have hpowP : ∀ l ∈ L, l ^ Fintype.card P = 1 := by
    intro l hl
    have h := congrArg Subtype.val (pow_card_eq_one (x := (⟨l, hLP hl⟩ : P)))
    rw [Subgroup.coe_pow] at h
    exact h
  have hpowK : ∀ j ∈ J, j ^ Fintype.card K = 1 := by
    intro j hj
    have h := congrArg Subtype.val (pow_card_eq_one (x := (⟨j, hJK hj⟩ : K)))
    rw [Subgroup.coe_pow] at h
    exact h
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨⟨l, Subgroup.mem_sup_left hl, rfl⟩, ?_⟩
    change ((MulAut.conj (t : G)) l) ^ Fintype.card P = 1
    rw [← map_pow, hpowP l hl, map_one]
  · rintro ⟨⟨x, hx, rfl⟩, hpow⟩
    obtain ⟨l, hl, j, hj, rfl⟩ := (mem_sup_iff_exists_mul_of_le_centralizer hcent).mp hx
    have hlj_pow : (l * j) ^ Fintype.card P = 1 := by
      have h1 : (MulAut.conj (t : G)) ((l * j) ^ Fintype.card P) = 1 := by
        rw [map_pow]
        exact hpow
      exact (MulAut.conj (t : G)).injective (h1.trans (map_one _).symm)
    have hj_powP : j ^ Fintype.card P = 1 := by
      have hc : Commute l j := hcomm l hl j hj
      rw [hc.mul_pow, hpowP l hl, one_mul] at hlj_pow
      exact hlj_pow
    have hj1 : j = 1 := eq_one_of_pow_coprime' (hpowK j hj) hj_powP hcop
    subst hj1
    exact ⟨l, hl, by simp⟩

open Classical in
theorem card_mul_noncyclicGaussSum_le_sum_coprimeDirect {G : Type*} [Group G] [Fintype G]
    (K P : Subgroup G) [K.Normal] [Fintype K] [Fintype P]
    (hinf : K ⊓ P = ⊥) (hcop : Nat.Coprime (Fintype.card K) (Fintype.card P)) :
    Fintype.card K * noncyclicGaussSum P ≤
      ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => IsCoprimeDirectSubgroup K P M),
        Nat.card (MulAut M) := by
  let L_G : Subgroup P → Subgroup G := fun L => L.map P.subtype
  let C_K : Subgroup P → Subgroup K :=
    fun L => (Subgroup.centralizer (L_G L : Set G)).subgroupOf K
  let J_G : ∀ L : Subgroup P, Subgroup (C_K L) → Subgroup G :=
    fun L J => (J.map (C_K L).subtype).map K.subtype
  have hLG_le : ∀ L : Subgroup P, L_G L ≤ P := by
    intro L x hx
    rcases hx with ⟨⟨p, hp⟩, _, rfl⟩
    exact hp
  have hJG_le_K : ∀ (L : Subgroup P) (J : Subgroup (C_K L)), J_G L J ≤ K := by
    intro L J x hx
    rcases hx with ⟨k, _, rfl⟩
    exact k.2
  have hJG_le_cent : ∀ (L : Subgroup P) (J : Subgroup (C_K L)),
      J_G L J ≤ Subgroup.centralizer (L_G L : Set G) := by
    intro L J x hx
    rcases hx with ⟨k, ⟨c, _, rfl⟩, rfl⟩
    exact c.2
  let NC := {L : Subgroup P // ¬ IsCyclic L}
  let Dom := Σ L : NC, (K ⧸ C_K L.1) × Subgroup (C_K L.1)
  let Ψ : Dom → Subgroup G := fun ⟨L, q, J⟩ =>
    (L_G L.1 ⊔ J_G L.1 J).map (MulAut.conj ((Quotient.out q : K) : G)).toMonoidHom
  have hΨ_mem : ∀ d : Dom, IsCoprimeDirectSubgroup K P (Ψ d) := by
    rintro ⟨⟨L, hLnc⟩, q, J⟩
    have hLG_nc : ¬ IsCyclic (L_G L) := by
      intro hcyc
      exact hLnc ((isCyclic_iff_of_mulEquiv
        (Subgroup.equivMapOfInjective L P.subtype P.subtype_injective)).mpr hcyc)
    exact ⟨L_G L, J_G L J, Quotient.out q, hLG_le L, hLG_nc,
      le_inf (hJG_le_K L J) (hJG_le_cent L J), rfl⟩
  have hΨ_inj : Function.Injective Ψ := by
    rintro ⟨⟨L₁, hL₁⟩, q₁, J₁⟩ ⟨⟨L₂, hL₂⟩, q₂, J₂⟩ hEq
    set t₁ : K := Quotient.out q₁
    set t₂ : K := Quotient.out q₂
    have hconjL : (L_G L₁).map (MulAut.conj (t₁ : G)).toMonoidHom =
        (L_G L₂).map (MulAut.conj (t₂ : G)).toMonoidHom := by
      ext y
      rw [mem_conj_left_iff_pow_eq_one (hLG_le L₁) (hJG_le_K L₁ J₁) (hJG_le_cent L₁ J₁) hcop,
        mem_conj_left_iff_pow_eq_one (hLG_le L₂) (hJG_le_K L₂ J₂) (hJG_le_cent L₂ J₂) hcop]
      change (y ∈ Ψ ⟨⟨L₁, hL₁⟩, q₁, J₁⟩ ∧ y ^ Fintype.card P = 1) ↔
        (y ∈ Ψ ⟨⟨L₂, hL₂⟩, q₂, J₂⟩ ∧ y ^ Fintype.card P = 1)
      rw [hEq]
    have hLG_eq : L_G L₁ = L_G L₂ := by
      have hsub : ∀ {A B : Subgroup G} {u v : K}, A ≤ P → B ≤ P →
          A.map (MulAut.conj (u : G)).toMonoidHom = B.map (MulAut.conj (v : G)).toMonoidHom →
          A ≤ B := by
        intro A B u v hAP hBP hab a ha
        have hmem : (u : G) * a * (u : G)⁻¹ ∈ B.map (MulAut.conj (v : G)).toMonoidHom := by
          rw [← hab]
          exact ⟨a, ha, rfl⟩
        rcases hmem with ⟨b, hb, hba⟩
        change (v : G) * b * (v : G)⁻¹ = (u : G) * a * (u : G)⁻¹ at hba
        set k : G := (u : G)⁻¹ * (v : G)
        have hkK : k ∈ K := K.mul_mem (K.inv_mem u.2) v.2
        have hka : k * b * k⁻¹ = a := by
          calc
            k * b * k⁻¹ = (u : G)⁻¹ * ((v : G) * b * (v : G)⁻¹) * (u : G) := by
              simp [k, mul_assoc]
            _ = (u : G)⁻¹ * ((u : G) * a * (u : G)⁻¹) * (u : G) := by rw [hba]
            _ = a := by group
        have hba_K : b⁻¹ * a ∈ K := by
          have h1 : b⁻¹ * k * b ∈ K := by
            have := ‹K.Normal›.conj_mem k hkK b⁻¹
            simpa using this
          have h2 : b⁻¹ * k * b * k⁻¹ ∈ K := K.mul_mem h1 (K.inv_mem hkK)
          have h3 : b⁻¹ * a = b⁻¹ * k * b * k⁻¹ := by
            rw [← hka]
            group
          rwa [h3]
        have hba_P : b⁻¹ * a ∈ P := P.mul_mem (P.inv_mem (hBP hb)) (hAP ha)
        have hba1 : b⁻¹ * a = 1 := by
          have hmem : b⁻¹ * a ∈ K ⊓ P := ⟨hba_K, hba_P⟩
          rwa [hinf, Subgroup.mem_bot] at hmem
        have hab_eq : a = b := eq_of_inv_mul_eq_one hba1 |>.symm
        exact hab_eq ▸ hb
      exact le_antisymm
        (hsub (hLG_le L₁) (hLG_le L₂) hconjL)
        (hsub (hLG_le L₂) (hLG_le L₁) hconjL.symm)
    have hL_eq : L₁ = L₂ := Subgroup.map_injective P.subtype_injective hLG_eq
    subst hL_eq
    have hq_eq : q₁ = q₂ := by
      have hk_mem : t₂⁻¹ * t₁ ∈ C_K L₁ := by
        show ((t₂⁻¹ * t₁ : K) : G) ∈ Subgroup.centralizer (L_G L₁ : Set G)
        rw [Subgroup.mem_centralizer_iff]
        intro l hl
        set k : G := ((t₂⁻¹ * t₁ : K) : G)
        have hkK : k ∈ K := (t₂⁻¹ * t₁).2
        have hkl_mem : k * l * k⁻¹ ∈ L_G L₁ := by
          have h1 : (t₁ : G) * l * (t₁ : G)⁻¹ ∈ (L_G L₁).map (MulAut.conj (t₂ : G)).toMonoidHom := by
            rw [← hconjL]
            exact ⟨l, hl, rfl⟩
          rcases h1 with ⟨l', hl', hl'eq⟩
          change (t₂ : G) * l' * (t₂ : G)⁻¹ = (t₁ : G) * l * (t₁ : G)⁻¹ at hl'eq
          have heq : k * l * k⁻¹ = l' := by
            calc
              k * l * k⁻¹ = (t₂ : G)⁻¹ * ((t₁ : G) * l * (t₁ : G)⁻¹) * (t₂ : G) := by
                simp [k, mul_assoc]
              _ = (t₂ : G)⁻¹ * ((t₂ : G) * l' * (t₂ : G)⁻¹) * (t₂ : G) := by rw [← hl'eq]
              _ = l' := by group
          exact heq.symm ▸ hl'
        have hcomm_P : k * l * k⁻¹ * l⁻¹ ∈ P :=
          P.mul_mem (hLG_le L₁ hkl_mem) (P.inv_mem (hLG_le L₁ hl))
        have hcomm_K : k * l * k⁻¹ * l⁻¹ ∈ K := by
          have h1 : l * k⁻¹ * l⁻¹ ∈ K := ‹K.Normal›.conj_mem k⁻¹ (K.inv_mem hkK) l
          have h2 : k * (l * k⁻¹ * l⁻¹) ∈ K := K.mul_mem hkK h1
          simpa [mul_assoc] using h2
        have hcomm1 : k * l * k⁻¹ * l⁻¹ = 1 := by
          have hmem : k * l * k⁻¹ * l⁻¹ ∈ K ⊓ P := ⟨hcomm_K, hcomm_P⟩
          rwa [hinf, Subgroup.mem_bot] at hmem
        calc
          l * k = 1 * (l * k) := by simp
          _ = (k * l * k⁻¹ * l⁻¹) * (l * k) := by rw [hcomm1]
          _ = k * l := by group
      have hmk : (QuotientGroup.mk t₁ : K ⧸ C_K L₁) = QuotientGroup.mk t₂ := by
        rw [QuotientGroup.eq]
        simpa using (C_K L₁).inv_mem hk_mem
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact hmk
    subst hq_eq
    have hinfL : K ⊓ L_G L₁ = ⊥ := by
      refine le_antisymm ?_ bot_le
      exact (inf_le_inf_left K (hLG_le L₁)).trans hinf.le
    have hconjJ : (J_G L₁ J₁).map (MulAut.conj (t₁ : G)).toMonoidHom =
        (J_G L₁ J₂).map (MulAut.conj (t₁ : G)).toMonoidHom := by
      rw [← conj_inf_eq_of_le hinfL (hJG_le_K L₁ J₁) (hJG_le_cent L₁ J₁),
        ← conj_inf_eq_of_le hinfL (hJG_le_K L₁ J₂) (hJG_le_cent L₁ J₂)]
      exact congrArg (· ⊓ K) hEq
    have hJG_eq : J_G L₁ J₁ = J_G L₁ J₂ :=
      Subgroup.map_injective (MulAut.conj (t₁ : G)).injective hconjJ
    have hJ_eq : J₁ = J₂ := by
      have h1 := Subgroup.map_injective K.subtype_injective hJG_eq
      exact Subgroup.map_injective (C_K L₁).subtype_injective h1
    subst hJ_eq
    rfl
  have hAut : ∀ d : Dom,
      Nat.card (MulAut (Ψ d)) = Nat.card (MulAut d.1.1) * Nat.card (MulAut d.2.2) := by
    rintro ⟨⟨L, hLnc⟩, q, J⟩
    set t : K := Quotient.out q
    have hinfLJ : L_G L ⊓ J_G L J = ⊥ := by
      refine le_antisymm ?_ bot_le
      calc
        L_G L ⊓ J_G L J ≤ P ⊓ K := inf_le_inf (hLG_le L) (hJG_le_K L J)
        _ = K ⊓ P := inf_comm P K
        _ = ⊥ := hinf
    have eL : L ≃* L_G L := Subgroup.equivMapOfInjective L P.subtype P.subtype_injective
    have eJ : J ≃* J_G L J :=
      (Subgroup.equivMapOfInjective J (C_K L).subtype (C_K L).subtype_injective).trans
        (Subgroup.equivMapOfInjective (J.map (C_K L).subtype) K.subtype K.subtype_injective)
    have eProd : L × J ≃* (L_G L ⊔ J_G L J : Subgroup G) :=
      (MulEquiv.prodCongr eL eJ).trans
        (supMulEquivProdOfCentralizer (L_G L) (J_G L J) hinfLJ (hJG_le_cent L J))
    have eM : L × J ≃* Ψ ⟨⟨L, hLnc⟩, q, J⟩ :=
      eProd.trans ((MulAut.conj (t : G)).subgroupMap (L_G L ⊔ J_G L J))
    have hcopLJ : Nat.Coprime (Nat.card L) (Nat.card J) := by
      have hdL : Nat.card L ∣ Fintype.card P := by
        rw [← Nat.card_eq_fintype_card]
        exact Subgroup.card_subgroup_dvd_card L
      have hdJ : Nat.card J ∣ Fintype.card K := by
        have h1 : Nat.card J ∣ Nat.card (C_K L) := Subgroup.card_subgroup_dvd_card J
        have h2 : Nat.card (C_K L) ∣ Nat.card K := Subgroup.card_subgroup_dvd_card (C_K L)
        rw [← Nat.card_eq_fintype_card]
        exact h1.trans h2
      exact (hcop.symm.coprime_dvd_left hdL).coprime_dvd_right hdJ
    rw [← card_mulAut_congr eM, card_mulAut_prod_of_coprime hcopLJ]
  have hsum_le : ∑ d : Dom, Nat.card (MulAut (Ψ d)) ≤
      ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => IsCoprimeDirectSubgroup K P M),
        Nat.card (MulAut M) := by
    rw [← Finset.sum_image (f := fun M : Subgroup G => Nat.card (MulAut M))
      (g := Ψ) (fun a _ b _ h => hΨ_inj h)]
    refine Finset.sum_le_sum_of_subset ?_
    intro M hM
    rcases Finset.mem_image.mp hM with ⟨d, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΨ_mem d⟩
  refine le_trans ?_ hsum_le
  simp_rw [hAut]
  rw [Fintype.sum_sigma]
  have hL_bound : ∀ L : NC,
      Fintype.card K * Nat.card (MulAut L.1) ≤
        ∑ p : (K ⧸ C_K L.1) × Subgroup (C_K L.1),
          Nat.card (MulAut L.1) * Nat.card (MulAut p.2) := by
    intro L
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have hconst : ∑ _q : K ⧸ C_K L.1, ∑ J : Subgroup (C_K L.1), Nat.card (MulAut J) =
        Fintype.card (K ⧸ C_K L.1) * ∑ J : Subgroup (C_K L.1), Nat.card (MulAut J) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hconst]
    have hgauss : Fintype.card (C_K L.1) ≤ ∑ J : Subgroup (C_K L.1), Nat.card (MulAut J) := by
      change Fintype.card (C_K L.1) ≤ gaussSum (C_K L.1)
      rw [gaussSum_eq_card_add_noncyclic]
      exact Nat.le_add_right _ _
    have hlag : Fintype.card (K ⧸ C_K L.1) * Fintype.card (C_K L.1) = Fintype.card K := by
      have h1 := Subgroup.card_mul_index (C_K L.1)
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, mul_comm] at h1
      exact h1
    calc
      Fintype.card K * Nat.card (MulAut L.1)
          = Nat.card (MulAut L.1) * (Fintype.card (K ⧸ C_K L.1) * Fintype.card (C_K L.1)) := by
            rw [← hlag]; ring
      _ ≤ Nat.card (MulAut L.1) *
            (Fintype.card (K ⧸ C_K L.1) * ∑ J : Subgroup (C_K L.1), Nat.card (MulAut J)) := by
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hgauss)
  calc
    Fintype.card K * noncyclicGaussSum P
        = ∑ L ∈ Finset.univ.filter (fun L : Subgroup P => ¬ IsCyclic L),
            Fintype.card K * Nat.card (MulAut L) := by
          unfold noncyclicGaussSum
          rw [Finset.mul_sum]
    _ = ∑ L : NC, Fintype.card K * Nat.card (MulAut L.1) := by
          exact Finset.sum_subtype (p := fun L : Subgroup P => ¬ IsCyclic L)
            (Finset.univ.filter (fun L : Subgroup P => ¬ IsCyclic L))
            (by intro L; simp) (fun L : Subgroup P => Fintype.card K * Nat.card (MulAut L))
    _ ≤ ∑ L : NC, ∑ p : (K ⧸ C_K L.1) × Subgroup (C_K L.1),
            Nat.card (MulAut L.1) * Nat.card (MulAut p.2) :=
          Finset.sum_le_sum (fun L _ => hL_bound L)

theorem card_mul_noncyclicGaussSum_le_of_coprime_complement {G : Type*} [Group G] [Fintype G]
    (K P : Subgroup G) [K.Normal] [Fintype K] [Fintype P]
    (hinf : K ⊓ P = ⊥) (hcop : Nat.Coprime (Fintype.card K) (Fintype.card P)) :
    Fintype.card K * noncyclicGaussSum P ≤ noncyclicGaussSum G := by
  classical
  refine (card_mul_noncyclicGaussSum_le_sum_coprimeDirect K P hinf hcop).trans ?_
  unfold noncyclicGaussSum
  refine Finset.sum_le_sum_of_subset ?_
  intro M hM
  rw [Finset.mem_filter] at hM ⊢
  exact ⟨Finset.mem_univ _, not_isCyclic_of_isCoprimeDirectSubgroup K P M hinf hM.2⟩

theorem card_eq_card_mul_card_of_complement {G : Type*} [Group G] [Fintype G]
    (K P : Subgroup G) [K.Normal] [Fintype K] [Fintype P]
    (hinf : K ⊓ P = ⊥) (hsup : K ⊔ P = ⊤) :
    Fintype.card G = Fintype.card K * Fintype.card P := by
  let S : Subgroup G :=
    { carrier := {g : G | ∃ k ∈ K, ∃ p ∈ P, g = k * p}
      one_mem' := ⟨1, K.one_mem, 1, P.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨k₁, hk₁, p₁, hp₁, rfl⟩ ⟨k₂, hk₂, p₂, hp₂, rfl⟩
        have hconj : p₁ * k₂ * p₁⁻¹ ∈ K := ‹K.Normal›.conj_mem k₂ hk₂ p₁
        refine ⟨k₁ * (p₁ * k₂ * p₁⁻¹), K.mul_mem hk₁ hconj, p₁ * p₂, P.mul_mem hp₁ hp₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨k, hk, p, hp, rfl⟩
        have hconj : p⁻¹ * k⁻¹ * p ∈ K := by
          have := ‹K.Normal›.conj_mem k⁻¹ (K.inv_mem hk) p⁻¹
          simpa using this
        refine ⟨p⁻¹ * k⁻¹ * p, hconj, p⁻¹, P.inv_mem hp, ?_⟩
        group }
  have hStop : S = ⊤ := by
    refine top_unique ?_
    rw [← hsup]
    refine sup_le ?_ ?_
    · intro k hk
      exact ⟨k, hk, 1, P.one_mem, by simp⟩
    · intro p hp
      exact ⟨1, K.one_mem, p, hp, by simp⟩
  let f : K × P → G := fun x => (x.1 : G) * (x.2 : G)
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨k₁, p₁⟩ ⟨k₂, p₂⟩ h
      change (k₁ : G) * (p₁ : G) = (k₂ : G) * (p₂ : G) at h
      have heq : (k₂ : G)⁻¹ * (k₁ : G) = (p₂ : G) * (p₁ : G)⁻¹ := by
        calc
          (k₂ : G)⁻¹ * (k₁ : G) = (k₂ : G)⁻¹ * ((k₁ : G) * (p₁ : G)) * (p₁ : G)⁻¹ := by group
          _ = (k₂ : G)⁻¹ * ((k₂ : G) * (p₂ : G)) * (p₁ : G)⁻¹ := by rw [h]
          _ = (p₂ : G) * (p₁ : G)⁻¹ := by group
      have hmem : (k₂ : G)⁻¹ * (k₁ : G) ∈ K ⊓ P :=
        ⟨K.mul_mem (K.inv_mem k₂.2) k₁.2, heq.symm ▸ P.mul_mem p₂.2 (P.inv_mem p₁.2)⟩
      rw [hinf, Subgroup.mem_bot] at hmem
      have hk : k₁ = k₂ := Subtype.ext (eq_of_inv_mul_eq_one hmem).symm
      have hp : p₁ = p₂ := by
        rw [hmem] at heq
        exact Subtype.ext (eq_of_mul_inv_eq_one heq.symm).symm
      exact Prod.ext hk hp
    · intro g
      have hg : g ∈ S := hStop.symm ▸ Subgroup.mem_top g
      rcases hg with ⟨k, hk, p, hp, rfl⟩
      exact ⟨(⟨k, hk⟩, ⟨p, hp⟩), rfl⟩
  rw [← Fintype.card_prod]
  exact (Fintype.card_of_bijective hbij).symm

/-- Exact coprime semidirect monotonicity: if `K ◅ G` has a coprime complement `P`,
then `gaussFun P ≤ gaussFun G`. -/
theorem gaussFun_le_of_coprime_complement {G : Type*} [Group G] [Fintype G]
    (K P : Subgroup G) [K.Normal] [Fintype K] [Fintype P]
    (hinf : K ⊓ P = ⊥) (hsup : K ⊔ P = ⊤)
    (hcop : Nat.Coprime (Fintype.card K) (Fintype.card P)) :
    gaussFun P ≤ gaussFun G := by
  rw [gaussFun_eq_one_add P, gaussFun_eq_one_add G]
  have hcardG : Fintype.card G = Fintype.card K * Fintype.card P :=
    card_eq_card_mul_card_of_complement K P hinf hsup
  have hKpos : (0 : ℚ) < (Fintype.card K : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hPpos : (0 : ℚ) < (Fintype.card P : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hGpos : (0 : ℚ) < (Fintype.card G : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnc : ((Fintype.card K * noncyclicGaussSum P : ℕ) : ℚ) ≤ (noncyclicGaussSum G : ℚ) := by
    exact_mod_cast card_mul_noncyclicGaussSum_le_of_coprime_complement K P hinf hcop
  have hdiv : (noncyclicGaussSum P : ℚ) / (Fintype.card P : ℚ) ≤
      (noncyclicGaussSum G : ℚ) / (Fintype.card G : ℚ) := by
    rw [div_le_div_iff₀ hPpos hGpos, hcardG, Nat.cast_mul]
    rw [Nat.cast_mul] at hnc
    nlinarith
  linarith

/-- External semidirect product corollary: if `gcd(|N|, |H|) = 1`, then
`gaussFun H ≤ gaussFun (N ⋊[φ] H)`. -/
theorem gaussFun_le_semidirectProduct_of_coprime {N H : Type*}
    [Group N] [Fintype N] [Group H] [Fintype H]
    (φ : H →* MulAut N) [Fintype (SemidirectProduct N H φ)]
    (hcop : Nat.Coprime (Fintype.card N) (Fintype.card H)) :
    gaussFun H ≤ gaussFun (SemidirectProduct N H φ) := by
  classical
  let G := SemidirectProduct N H φ
  let K : Subgroup G := (SemidirectProduct.inl : N →* G).range
  let P : Subgroup G := (SemidirectProduct.inr : H →* G).range
  have hKnorm : K.Normal := by
    have hker : K = (SemidirectProduct.rightHom : G →* H).ker :=
      SemidirectProduct.range_inl_eq_ker_rightHom
    rw [hker]
    infer_instance
  have hinf : K ⊓ P = ⊥ := by
    refine le_antisymm ?_ bot_le
    rintro x ⟨⟨n, hn⟩, ⟨h, hh⟩⟩
    rw [Subgroup.mem_bot]
    have hleft : x.left = 1 := by
      rw [← hh]
      rfl
    have hright : x.right = 1 := by
      rw [← hn]
      rfl
    ext
    · exact hleft
    · exact hright
  have hsup : K ⊔ P = ⊤ := by
    refine top_unique ?_
    intro x _
    rw [← SemidirectProduct.inl_left_mul_inr_right x]
    exact Subgroup.mul_mem _
      (Subgroup.mem_sup_left ⟨x.left, rfl⟩)
      (Subgroup.mem_sup_right ⟨x.right, rfl⟩)
  let eN : N ≃* K := MonoidHom.ofInjective SemidirectProduct.inl_injective
  let eH : H ≃* P := MonoidHom.ofInjective SemidirectProduct.inr_injective
  have hcardK : Fintype.card K = Fintype.card N := (Fintype.card_congr eN.toEquiv).symm
  have hcardP : Fintype.card P = Fintype.card H := (Fintype.card_congr eH.toEquiv).symm
  have hcop' : Nat.Coprime (Fintype.card K) (Fintype.card P) := by
    rwa [hcardK, hcardP]
  rw [gaussFun_congr eH]
  exact gaussFun_le_of_coprime_complement K P hinf hsup hcop'

end GaussGroupFunction
