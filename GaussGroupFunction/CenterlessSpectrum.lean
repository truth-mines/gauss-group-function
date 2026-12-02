module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Subgroup.Simple
public import GaussGroupFunction.Defs

/-!
# Universal Centerless-Spectrum Theorem and Elementary Baer–Suzuki Involution Corollary

Proves:
- The automorphism lower bound `|Aut(H)| * |Aut(L)| * |Hom(H, L)| ≤ |Aut(H × L)|` for
  finite groups `H, L` with centerless `H` and abelian `L`.
- The single centerless-class lower bound
  `|G| * (|Aut(H)| / |im(N_G(H) → Aut(H))|) ≤ ∑_{M ∈ centerlessProducts G H} |Aut(M)|`,
  together with disjointness of `centerlessProducts G H₁` and `centerlessProducts G H₂`
  for non-isomorphic nontrivial centerless subgroups `H₁, H₂`.
- The Universal Centerless-Spectrum Theorem: if `s` is a finset of pairwise non-isomorphic
  nontrivial centerless subgroups of `G`, then `1 + s.card ≤ gaussFun G`.
- The elementary Baer–Suzuki theorem for involutions (pure finite group theory via the
  2-Zipper Lemma, with no character theory and no Feit–Thompson theorem): if every pair of
  conjugates of an involution `t ∈ G` has product of `2`-power order, then
  `Subgroup.normalClosure {t}` is a `2`-group.
- Every finite non-abelian simple group of even order contains a dihedral subgroup `D_{2p}`
  for some odd prime `p`, hence every finite group containing an even-order non-abelian
  simple subgroup satisfies `3 ≤ gaussFun G`.
-/

set_option autoImplicit false

@[expose] public section

namespace GaussGroupFunction

open scoped BigOperators

/-! ### Internal direct products and center helpers -/

private theorem orderOf_conj_eq {G : Type*} [Group G] (g x : G) :
    orderOf (g * x * g⁻¹) = orderOf x :=
  orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x

private theorem mem_center_iff_of_eq {G : Type*} [Group G] {A B : Subgroup G}
    (h : A = B) {x : G} (hxA : x ∈ A) (hxB : x ∈ B) :
    (⟨x, hxA⟩ : A) ∈ Subgroup.center A ↔ (⟨x, hxB⟩ : B) ∈ Subgroup.center B := by
  subst h
  rfl

private theorem mem_sup_iff_exists_mul_of_le_centralizer' {G : Type*} [Group G]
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
      · intro a ha
        exact ⟨a, ha, 1, B.one_mem, by simp⟩
      · intro b hb
        exact ⟨1, A.one_mem, b, hb, by simp⟩
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)
  rw [hEq]
  rfl

private noncomputable def supMulEquivProdOfCentralizer' {G : Type*} [Group G]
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
      have hb_mem : (b : G) = 1 := by
        rw [ha_mem] at hval
        simpa using hval
      exact Prod.ext (Subtype.ext ha_mem) (Subtype.ext hb_mem)
    · intro h
      rw [h, map_one]
  have hsurj : Function.Surjective φ := by
    intro ⟨x, hx⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sup_iff_exists_mul_of_le_centralizer' hcent).mp hx
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  exact MulEquiv.ofBijective φ ⟨hinj, hsurj⟩

private theorem supMulEquivProdOfCentralizer'_coe {G : Type*} [Group G]
    (A B : Subgroup G) (hinf : A ⊓ B = ⊥) (hcent : B ≤ Subgroup.centralizer (A : Set G))
    (p : A × B) :
    ((supMulEquivProdOfCentralizer' A B hinf hcent p : (A ⊔ B : Subgroup G)) : G) =
      (p.1 : G) * (p.2 : G) := rfl

private theorem center_eq_bot_of_mulEquiv {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (hA : Subgroup.center A = ⊥) : Subgroup.center B = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro b hb
  rw [Subgroup.mem_bot]
  have ha : e.symm b ∈ Subgroup.center A := by
    rw [Subgroup.mem_center_iff]
    intro x
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact Subgroup.mem_center_iff.mp hb (e x)
  rw [hA, Subgroup.mem_bot] at ha
  have h1 := congrArg e ha
  simpa using h1

private theorem inf_eq_bot_of_center_bot_of_le_centralizer {G : Type*} [Group G]
    {H L : Subgroup G} (hH : Subgroup.center H = ⊥)
    (hcent : L ≤ Subgroup.centralizer (H : Set G)) : H ⊓ L = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro x ⟨hxH, hxL⟩
  rw [Subgroup.mem_bot]
  have hmem : (⟨x, hxH⟩ : H) ∈ Subgroup.center H := by
    rw [Subgroup.mem_center_iff]
    intro ⟨h, hh⟩
    apply Subtype.ext
    exact Subgroup.mem_centralizer_iff.mp (hcent hxL) h hh
  rw [hH, Subgroup.mem_bot] at hmem
  exact congrArg Subtype.val hmem

private theorem mem_center_sup_iff_mem_right {G : Type*} [Group G]
    {H L : Subgroup G} (hH : Subgroup.center H = ⊥) [IsMulCommutative L]
    (hcent : L ≤ Subgroup.centralizer (H : Set G)) (m : (H ⊔ L : Subgroup G)) :
    m ∈ Subgroup.center (H ⊔ L : Subgroup G) ↔ (m : G) ∈ L := by
  have hinf : H ⊓ L = ⊥ := inf_eq_bot_of_center_bot_of_le_centralizer hH hcent
  let e : H × L ≃* (H ⊔ L : Subgroup G) := supMulEquivProdOfCentralizer' H L hinf hcent
  have hcomm : ∀ h ∈ H, ∀ l ∈ L, h * l = l * h := fun h hh l hl =>
    Subgroup.mem_centralizer_iff.mp (hcent hl) h hh
  constructor
  · intro hm
    obtain ⟨⟨h, l⟩, heq⟩ := e.surjective m
    have hZ : (h, l) ∈ Subgroup.center (H × L) := by
      rw [Subgroup.mem_center_iff]
      intro p
      apply e.injective
      rw [map_mul, map_mul, heq]
      exact Subgroup.mem_center_iff.mp hm (e p)
    have hhZ : h ∈ Subgroup.center H := by
      rw [Subgroup.mem_center_iff]
      intro x
      exact congrArg Prod.fst (Subgroup.mem_center_iff.mp hZ (x, 1))
    rw [hH, Subgroup.mem_bot] at hhZ
    have hval : (m : G) = (h : G) * (l : G) := by
      rw [← heq]
      exact supMulEquivProdOfCentralizer'_coe H L hinf hcent (h, l)
    rw [hval, hhZ, Subgroup.coe_one, one_mul]
    exact l.2
  · intro hmL
    rw [Subgroup.mem_center_iff]
    intro x
    obtain ⟨h, hh, l, hl, hx⟩ := (mem_sup_iff_exists_mul_of_le_centralizer' hcent).mp x.2
    apply Subtype.ext
    change (x : G) * (m : G) = (m : G) * (x : G)
    rw [hx]
    have hml : l * (m : G) = (m : G) * l := by
      have := ‹IsMulCommutative L›.is_comm.comm ⟨l, hl⟩ ⟨m.1, hmL⟩
      exact congrArg Subtype.val this
    calc
      h * l * (m : G) = h * (l * (m : G)) := by group
      _ = h * ((m : G) * l) := by rw [hml]
      _ = (h * (m : G)) * l := by group
      _ = ((m : G) * h) * l := by rw [hcomm h hh m.1 hmL]
      _ = (m : G) * (h * l) := by group

/-! ### Automorphism lower bound for `H × L` with centerless `H` and abelian `L` -/

/-- For finite groups `H, L` with `Subgroup.center H = ⊥` and `IsMulCommutative L`,
`|Aut(H)| * |Aut(L)| * |Hom(H, L)| ≤ |Aut(H × L)|`. -/
theorem card_mulAut_prod_ge_of_centerless {H L : Type*} [Group H] [Finite H]
    [Group L] [Finite L] (_hH : Subgroup.center H = ⊥) [IsMulCommutative L] :
    Nat.card (MulAut H) * Nat.card (MulAut L) * Nat.card (H →* L) ≤
      Nat.card (MulAut (H × L)) := by
  let Φ : (MulAut H × MulAut L) × (H →* L) → MulAut (H × L) := fun ⟨⟨α, β⟩, χ⟩ =>
    { toFun := fun p => (α p.1, χ p.1 * β p.2)
      invFun := fun q => (α.symm q.1, β.symm ((χ (α.symm q.1))⁻¹ * q.2))
      left_inv := fun ⟨h, l⟩ => by
        apply Prod.ext
        · simp
        · simp
      right_inv := fun ⟨h, l⟩ => by
        apply Prod.ext
        · simp
        · simp
      map_mul' := fun ⟨h₁, l₁⟩ ⟨h₂, l₂⟩ => by
        apply Prod.ext
        · simp
        · simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
          have hcomm : χ h₂ * β l₁ = β l₁ * χ h₂ := ‹IsMulCommutative L›.is_comm.comm _ _
          calc
            χ h₁ * χ h₂ * (β l₁ * β l₂) = χ h₁ * (χ h₂ * β l₁) * β l₂ := by group
            _ = χ h₁ * (β l₁ * χ h₂) * β l₂ := by rw [hcomm]
            _ = χ h₁ * β l₁ * (χ h₂ * β l₂) := by group }
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨⟨α₁, β₁⟩, χ₁⟩ ⟨⟨α₂, β₂⟩, χ₂⟩ hEq
    have hβ : β₁ = β₂ := by
      ext l
      have h := congrArg (fun f : MulAut (H × L) => (f (1, l)).2) hEq
      simpa [Φ] using h
    have hα : α₁ = α₂ := by
      ext h
      have h1 := congrArg (fun f : MulAut (H × L) => (f (h, 1)).1) hEq
      simpa [Φ] using h1
    have hχ : χ₁ = χ₂ := by
      ext h
      have h2 := congrArg (fun f : MulAut (H × L) => (f (h, 1)).2) hEq
      simpa [Φ] using h2
    simp [hα, hβ, hχ]
  have : Finite (MulAut (H × L)) :=
    Finite.of_injective (fun f : MulAut (H × L) => (f : H × L → H × L)) DFunLike.coe_injective
  have hle := Nat.card_le_card_of_injective Φ hΦ_inj
  rw [Nat.card_prod, Nat.card_prod] at hle
  exact hle

/-! ### Centerless-product classes and the centerless-spectrum bound -/

/-- The family of internal direct products `H^g ⊔ L` where `L ≤ C_G(H^g)` is cyclic. -/
def centerlessProducts (G : Type*) [Group G] (H : Subgroup G) : Set (Subgroup G) :=
  {M : Subgroup G | ∃ (g : G) (L : Subgroup G),
    IsCyclic L ∧
    L ≤ Subgroup.centralizer (H.map (MulAut.conj g).toMonoidHom : Set G) ∧
    M = H.map (MulAut.conj g).toMonoidHom ⊔ L}

theorem quotient_center_mulEquiv_of_mem_centerlessProducts {G : Type*} [Group G]
    {H M : Subgroup G} (hH : Subgroup.center H = ⊥) (hM : M ∈ centerlessProducts G H) :
    Nonempty ((M ⧸ Subgroup.center M) ≃* H) := by
  obtain ⟨g, L, hLcyc, hcent, rfl⟩ := hM
  let H' := H.map (MulAut.conj g).toMonoidHom
  have eH : H ≃* H' := (MulAut.conj g).subgroupMap H
  have hH' : Subgroup.center H' = ⊥ := center_eq_bot_of_mulEquiv eH hH
  have hinf : H' ⊓ L = ⊥ := inf_eq_bot_of_center_bot_of_le_centralizer hH' hcent
  let e : H' × L ≃* (H' ⊔ L : Subgroup G) := supMulEquivProdOfCentralizer' H' L hinf hcent
  let φ : (H' ⊔ L : Subgroup G) →* H' := (MonoidHom.fst H' L).comp e.symm.toMonoidHom
  have hsurj : Function.Surjective φ := fun h' => ⟨e (h', 1), by simp [φ]⟩
  have hker : φ.ker = Subgroup.center (H' ⊔ L : Subgroup G) := by
    ext m
    rw [MonoidHom.mem_ker, mem_center_sup_iff_mem_right hH' hcent]
    obtain ⟨⟨h', l⟩, rfl⟩ := e.surjective m
    have hφ : φ (e (h', l)) = h' := by simp [φ]
    have hev : ((e (h', l) : (H' ⊔ L : Subgroup G)) : G) = (h' : G) * (l : G) :=
      supMulEquivProdOfCentralizer'_coe H' L hinf hcent (h', l)
    rw [hφ, hev]
    constructor
    · intro h1
      rw [h1, Subgroup.coe_one, one_mul]
      exact l.2
    · intro hl
      have hh'L : (h' : G) ∈ L := by
        have h1 := L.mul_mem hl (L.inv_mem l.2)
        simpa [mul_assoc] using h1
      have hmem : (h' : G) ∈ H' ⊓ L := ⟨h'.2, hh'L⟩
      rw [hinf, Subgroup.mem_bot] at hmem
      exact Subtype.ext hmem
  have eQ : ((H' ⊔ L : Subgroup G) ⧸ Subgroup.center (H' ⊔ L : Subgroup G)) ≃* H' :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
  exact ⟨eQ.trans eH.symm⟩

theorem not_isMulCommutative_of_mem_centerlessProducts {G : Type*} [Group G]
    {H M : Subgroup G} (hHne : H ≠ ⊥) (hH : Subgroup.center H = ⊥)
    (hM : M ∈ centerlessProducts G H) : ¬ IsMulCommutative M := by
  intro hcomm
  obtain ⟨e⟩ := quotient_center_mulEquiv_of_mem_centerlessProducts hH hM
  have hZtop : Subgroup.center M = ⊤ := by
    refine top_unique ?_
    intro x _
    rw [Subgroup.mem_center_iff]
    intro y
    exact hcomm.is_comm.comm y x
  have : Subsingleton (M ⧸ Subgroup.center M) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [QuotientGroup.eq, hZtop]
    exact Subgroup.mem_top _
  have : Subsingleton H := e.symm.injective.subsingleton
  apply hHne
  refine le_antisymm ?_ bot_le
  intro x hx
  rw [Subgroup.mem_bot]
  exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) 1)

theorem not_isCyclic_of_mem_centerlessProducts {G : Type*} [Group G]
    {H M : Subgroup G} (hHne : H ≠ ⊥) (hH : Subgroup.center H = ⊥)
    (hM : M ∈ centerlessProducts G H) : ¬ IsCyclic M := fun _hcyc =>
  not_isMulCommutative_of_mem_centerlessProducts hHne hH hM inferInstance

theorem disjoint_centerlessProducts {G : Type*} [Group G]
    {H₁ H₂ : Subgroup G} (h₁ : Subgroup.center H₁ = ⊥) (h₂ : Subgroup.center H₂ = ⊥)
    (hni : ¬ Nonempty (H₁ ≃* H₂)) :
    Disjoint (centerlessProducts G H₁) (centerlessProducts G H₂) := by
  rw [Set.disjoint_left]
  intro M hM₁ hM₂
  obtain ⟨e₁⟩ := quotient_center_mulEquiv_of_mem_centerlessProducts h₁ hM₁
  obtain ⟨e₂⟩ := quotient_center_mulEquiv_of_mem_centerlessProducts h₂ hM₂
  exact hni ⟨e₁.symm.trans e₂⟩

private theorem sum_cyclic_le_eq_card {G : Type*} [Group G] [Fintype G] (C : Subgroup G) :
    open Classical in
    ∑ L ∈ Finset.univ.filter (fun L : Subgroup G => IsCyclic L ∧ L ≤ C),
        Nat.card (MulAut L) = Nat.card C := by
  classical
  let : Fintype C := Fintype.ofFinite C
  rw [Nat.card_eq_fintype_card, ← cyclic_gaussSum_eq_card C]
  refine Finset.sum_bij (fun (L : Subgroup G) _ => L.subgroupOf C) ?_ ?_ ?_ ?_
  · intro L hL
    rw [Finset.mem_filter] at hL ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have e : L.subgroupOf C ≃* L :=
      (Subgroup.equivMapOfInjective (L.subgroupOf C) C.subtype C.subtype_injective).trans
        (MulEquiv.subgroupCongr (Subgroup.map_subgroupOf_eq_of_le hL.2.2))
    exact (isCyclic_iff_of_mulEquiv e).mpr hL.2.1
  · intro L₁ hL₁ L₂ hL₂ hEq
    rw [Finset.mem_filter] at hL₁ hL₂
    have h1 := congrArg (Subgroup.map C.subtype) hEq
    rwa [Subgroup.map_subgroupOf_eq_of_le hL₁.2.2,
      Subgroup.map_subgroupOf_eq_of_le hL₂.2.2] at h1
  · intro K hK
    rw [Finset.mem_filter] at hK
    refine ⟨K.map C.subtype, ?_, by
      ext ⟨c, hc⟩
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
      exact ⟨fun ⟨⟨_, _⟩, h, hEq⟩ => by cases hEq; exact h, fun h => ⟨⟨c, hc⟩, h, rfl⟩⟩⟩
    rw [Finset.mem_filter]
    have e : K ≃* K.map C.subtype :=
      Subgroup.equivMapOfInjective K C.subtype C.subtype_injective
    refine ⟨Finset.mem_univ _, (isCyclic_iff_of_mulEquiv e).mp hK.2, ?_⟩
    rintro x ⟨c, _, rfl⟩
    exact c.2
  · intro L hL
    rw [Finset.mem_filter] at hL
    have e : L.subgroupOf C ≃* L :=
      (Subgroup.equivMapOfInjective (L.subgroupOf C) C.subtype C.subtype_injective).trans
        (MulEquiv.subgroupCongr (Subgroup.map_subgroupOf_eq_of_le hL.2.2))
    exact (card_mulAut_congr e).symm

-- Exact lower bound for a single centerless subgroup class:
-- `|G| * (|Aut(H)| / |im(N_G(H) → Aut(H))|) ≤ ∑_{M ∈ centerlessProducts G H} |Aut(M)|`.
open Classical in
theorem centerless_class_sum_ge {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (hH : Subgroup.center H = ⊥) :
    Fintype.card G * (Nat.card (MulAut H) / Nat.card H.normalizerMonoidHom.range) ≤
      ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ centerlessProducts G H),
        Nat.card (MulAut M) := by
  let ConjClass := {H' : Subgroup G // ∃ g : G, H' = H.map (MulAut.conj g).toMonoidHom}
  let Pairs := Σ H' : ConjClass,
    {L : Subgroup G // IsCyclic L ∧ L ≤ Subgroup.centralizer (H'.1 : Set G)}
  let Ψ : Pairs → Subgroup G := fun p => p.1.1 ⊔ p.2.1
  let S : Finset (Subgroup G) :=
    Finset.univ.filter (fun M : Subgroup G => M ∈ centerlessProducts G H)
  have hΨ_mem : ∀ p ∈ (Finset.univ : Finset Pairs), Ψ p ∈ S := by
    intro ⟨⟨H', g, hg⟩, ⟨L, hLcyc, hLcent⟩⟩ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, g, L, hLcyc, ?_, ?_⟩
    · simpa [hg] using hLcent
    · simp [Ψ, hg]
  -- Step 1: Fiber bound for each M ∈ S
  have hfiber_le : ∀ M ∈ S,
      ∑ p ∈ Finset.univ.filter (fun p : Pairs => Ψ p = M),
        Nat.card (MulAut p.1.1) * Nat.card (MulAut p.2.1) ≤ Nat.card (MulAut M) := by
    intro M hM
    rw [Finset.mem_filter] at hM
    obtain ⟨g₀, L₀, hL₀cyc, hL₀cent, hMeq⟩ := hM.2
    let H₀ : Subgroup G := H.map (MulAut.conj g₀).toMonoidHom
    have eH₀ : H ≃* H₀ := (MulAut.conj g₀).subgroupMap H
    have hH₀_center : Subgroup.center H₀ = ⊥ := center_eq_bot_of_mulEquiv eH₀ hH
    have hinf₀ : H₀ ⊓ L₀ = ⊥ := inf_eq_bot_of_center_bot_of_le_centralizer hH₀_center hL₀cent
    let eM : H₀ × L₀ ≃* M :=
      (supMulEquivProdOfCentralizer' H₀ L₀ hinf₀ hL₀cent).trans
        (MulEquiv.subgroupCongr hMeq.symm)
    have heM_val : ∀ q : H₀ × L₀, (eM q : G) = (q.1 : G) * (q.2 : G) := fun _ => rfl
    -- Every p in the fiber has p.2.1 = L₀
    have hp_L : ∀ p : Pairs, Ψ p = M → p.2.1 = L₀ := by
      intro ⟨⟨H', g', hg'⟩, ⟨L', hL'cyc, hL'cent⟩⟩ hpM
      have hEq' : H' ⊔ L' = M := hpM
      have hH'_center : Subgroup.center H' = ⊥ :=
        center_eq_bot_of_mulEquiv ((MulAut.conj g').subgroupMap H |>.trans
          (MulEquiv.subgroupCongr hg'.symm)) hH
      have hL'_le_M : L' ≤ M := hEq' ▸ le_sup_right
      have hL₀_le_M : L₀ ≤ M := hMeq.symm ▸ le_sup_right
      ext x
      constructor
      · intro hx
        have hxM : x ∈ M := hL'_le_M hx
        have hx1 : x ∈ H' ⊔ L' := hEq'.symm ▸ hxM
        have hx0 : x ∈ H₀ ⊔ L₀ := hMeq ▸ hxM
        have h1 : (⟨x, hx1⟩ : (H' ⊔ L' : Subgroup G)) ∈
            Subgroup.center (H' ⊔ L' : Subgroup G) :=
          (mem_center_sup_iff_mem_right hH'_center hL'cent _).mpr hx
        have h2 : (⟨x, hxM⟩ : M) ∈ Subgroup.center M :=
          (mem_center_iff_of_eq hEq' hx1 hxM).mp h1
        have h3 : (⟨x, hx0⟩ : (H₀ ⊔ L₀ : Subgroup G)) ∈
            Subgroup.center (H₀ ⊔ L₀ : Subgroup G) :=
          (mem_center_iff_of_eq hMeq hxM hx0).mp h2
        exact (mem_center_sup_iff_mem_right hH₀_center hL₀cent _).mp h3
      · intro hx
        have hxM : x ∈ M := hL₀_le_M hx
        have hx0 : x ∈ H₀ ⊔ L₀ := hMeq ▸ hxM
        have hx1 : x ∈ H' ⊔ L' := hEq'.symm ▸ hxM
        have h1 : (⟨x, hx0⟩ : (H₀ ⊔ L₀ : Subgroup G)) ∈
            Subgroup.center (H₀ ⊔ L₀ : Subgroup G) :=
          (mem_center_sup_iff_mem_right hH₀_center hL₀cent _).mpr hx
        have h2 : (⟨x, hxM⟩ : M) ∈ Subgroup.center M :=
          (mem_center_iff_of_eq hMeq.symm hx0 hxM).mp h1
        have h3 : (⟨x, hx1⟩ : (H' ⊔ L' : Subgroup G)) ∈
            Subgroup.center (H' ⊔ L' : Subgroup G) :=
          (mem_center_iff_of_eq hEq'.symm hxM hx1).mp h2
        exact (mem_center_sup_iff_mem_right hH'_center hL'cent _).mp h3
    -- Inject fiber into (H₀ →* L₀)
    let Fib := {p : Pairs // Ψ p = M}
    have h_toHom : ∀ p : Fib, ∃ χ : H₀ →* L₀,
        ∀ x : G, x ∈ p.1.1.1 ↔ ∃ h₀ : H₀, x = (h₀ : G) * (χ h₀ : G) := by
      rintro ⟨⟨⟨H', g', hg'⟩, ⟨L', hL'cyc, hL'cent⟩⟩, hpM⟩
      have hL'eq : L' = L₀ := hp_L _ hpM
      have hH'_le_M : H' ≤ M := hpM ▸ le_sup_left
      have hH'_center : Subgroup.center H' = ⊥ :=
        center_eq_bot_of_mulEquiv ((MulAut.conj g').subgroupMap H |>.trans
          (MulEquiv.subgroupCongr hg'.symm)) hH
      have hinf' : H' ⊓ L' = ⊥ := inf_eq_bot_of_center_bot_of_le_centralizer hH'_center hL'cent
      let π₁ : H' →* H₀ :=
        { toFun := fun h' => (eM.symm ⟨h'.1, hH'_le_M h'.2⟩).1
          map_one' := by
            have h1 : (⟨(1 : H'), hH'_le_M H'.one_mem⟩ : M) = 1 := rfl
            rw [h1, map_one]
            rfl
          map_mul' := fun a b => by
            have h1 : (⟨(a * b : H'), hH'_le_M (a * b).2⟩ : M) =
                ⟨a.1, hH'_le_M a.2⟩ * ⟨b.1, hH'_le_M b.2⟩ := rfl
            rw [h1, map_mul, Prod.fst_mul] }
      have hπ₁_inj : Function.Injective π₁ := by
        rw [injective_iff_map_eq_one']
        intro h'
        constructor
        · intro h1
          set q := eM.symm ⟨h'.1, hH'_le_M h'.2⟩
          have hq1 : q.1 = 1 := h1
          have heq : (h'.1 : G) = (q.1 : G) * (q.2 : G) := by
            have h2 := congrArg Subtype.val (eM.apply_symm_apply ⟨h'.1, hH'_le_M h'.2⟩)
            rw [heM_val q] at h2
            exact h2.symm
          rw [hq1, Subgroup.coe_one, one_mul] at heq
          have hmem : (h'.1 : G) ∈ H' ⊓ L' := ⟨h'.2, hL'eq.symm ▸ (heq ▸ q.2.2)⟩
          rw [hinf', Subgroup.mem_bot] at hmem
          exact Subtype.ext hmem
        · intro h1
          rw [h1, map_one]
      have hcard_eq : Nat.card H' = Nat.card H₀ := by
        have e1 : H ≃* H' := (MulAut.conj g').subgroupMap H |>.trans
          (MulEquiv.subgroupCongr hg'.symm)
        rw [← Nat.card_congr e1.toEquiv, Nat.card_congr eH₀.toEquiv]
      have hπ₁_bij : Function.Bijective π₁ := by
        let : Fintype H' := Fintype.ofFinite H'
        let : Fintype H₀ := Fintype.ofFinite H₀
        have hfc : Fintype.card H' = Fintype.card H₀ := by
          simpa [Nat.card_eq_fintype_card] using hcard_eq
        exact (Fintype.bijective_iff_injective_and_card π₁).mpr ⟨hπ₁_inj, hfc⟩
      let α : H' ≃* H₀ := MulEquiv.ofBijective π₁ hπ₁_bij
      let χ : H₀ →* L₀ :=
        { toFun := fun h₀ => (eM.symm ⟨(α.symm h₀ : G), hH'_le_M (α.symm h₀).2⟩).2
          map_one' := by
            have h1 : (⟨(α.symm 1 : G), hH'_le_M (α.symm 1).2⟩ : M) = 1 := by
              apply Subtype.ext
              simp
            rw [h1, map_one]
            rfl
          map_mul' := fun a b => by
            have h1 : (⟨(α.symm (a * b) : G), hH'_le_M (α.symm (a * b)).2⟩ : M) =
                ⟨(α.symm a : G), hH'_le_M (α.symm a).2⟩ *
                ⟨(α.symm b : G), hH'_le_M (α.symm b).2⟩ := by
              apply Subtype.ext
              simp
            rw [h1, map_mul, Prod.snd_mul] }
      refine ⟨χ, fun x => ?_⟩
      constructor
      · intro hx
        let h₀ : H₀ := α ⟨x, hx⟩
        refine ⟨h₀, ?_⟩
        have hsymm : α.symm h₀ = ⟨x, hx⟩ := α.symm_apply_apply ⟨x, hx⟩
        have hpair : eM.symm ⟨x, hH'_le_M hx⟩ = (h₀, χ h₀) := by
          apply Prod.ext
          · rfl
          · change (eM.symm ⟨x, hH'_le_M hx⟩).2 =
              (eM.symm ⟨(α.symm h₀ : G), hH'_le_M (α.symm h₀).2⟩).2
            congr 2
            exact Subtype.ext (congrArg Subtype.val hsymm).symm
        have happ := congrArg (fun q : H₀ × L₀ => (eM q : G)) hpair
        rw [eM.apply_symm_apply, heM_val (h₀, χ h₀)] at happ
        exact happ
      · rintro ⟨h₀, rfl⟩
        have hpair : eM.symm ⟨(α.symm h₀ : G), hH'_le_M (α.symm h₀).2⟩ = (h₀, χ h₀) := by
          apply Prod.ext
          · change α (α.symm h₀) = h₀
            exact α.apply_symm_apply h₀
          · rfl
        have happ := congrArg (fun q : H₀ × L₀ => (eM q : G)) hpair
        rw [eM.apply_symm_apply, heM_val (h₀, χ h₀)] at happ
        exact happ ▸ (α.symm h₀).2
    let toHom : Fib → (H₀ →* L₀) := fun p => Classical.choose (h_toHom p)
    have htoHom_inj : Function.Injective toHom := by
      intro p₁ p₂ hEq
      have hH'_eq : p₁.1.1.1 = p₂.1.1.1 := by
        ext x
        rw [Classical.choose_spec (h_toHom p₁), Classical.choose_spec (h_toHom p₂)]
        change (∃ h₀ : H₀, x = (h₀ : G) * (toHom p₁ h₀ : G)) ↔
          (∃ h₀ : H₀, x = (h₀ : G) * (toHom p₂ h₀ : G))
        rw [hEq]
      have hL'_eq : p₁.1.2.1 = p₂.1.2.1 := (hp_L p₁.1 p₁.2).trans (hp_L p₂.1 p₂.2).symm
      apply Subtype.ext
      rcases p₁ with ⟨⟨⟨H₁, h1⟩, ⟨L₁, hl1⟩⟩, hp1⟩
      rcases p₂ with ⟨⟨⟨H₂, h2⟩, ⟨L₂, hl2⟩⟩, hp2⟩
      dsimp only at hH'_eq hL'_eq
      subst hH'_eq
      subst hL'_eq
      rfl
    have : Finite (H₀ →* L₀) :=
      Finite.of_injective (fun f : H₀ →* L₀ => (f : H₀ → L₀)) DFunLike.coe_injective
    have hfib_card : (Finset.univ.filter (fun p : Pairs => Ψ p = M)).card ≤
        Nat.card (H₀ →* L₀) := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective toHom htoHom_inj
    have hterm_const : ∀ p ∈ Finset.univ.filter (fun p : Pairs => Ψ p = M),
        Nat.card (MulAut p.1.1) * Nat.card (MulAut p.2.1) =
          Nat.card (MulAut H₀) * Nat.card (MulAut L₀) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hL'eq : p.2.1 = L₀ := hp_L p hp.2
      obtain ⟨g', hg'⟩ := p.1.2
      have e1 : H ≃* p.1.1 := (MulAut.conj g').subgroupMap H |>.trans
        (MulEquiv.subgroupCongr hg'.symm)
      rw [← card_mulAut_congr e1, card_mulAut_congr eH₀, hL'eq]
    rw [Finset.sum_congr rfl hterm_const, Finset.sum_const, smul_eq_mul]
    calc
      (Finset.univ.filter (fun p : Pairs => Ψ p = M)).card *
          (Nat.card (MulAut H₀) * Nat.card (MulAut L₀))
          ≤ Nat.card (H₀ →* L₀) * (Nat.card (MulAut H₀) * Nat.card (MulAut L₀)) :=
            Nat.mul_le_mul_right _ hfib_card
      _ = Nat.card (MulAut H₀) * Nat.card (MulAut L₀) * Nat.card (H₀ →* L₀) := by ring
      _ ≤ Nat.card (MulAut (H₀ × L₀)) :=
            card_mulAut_prod_ge_of_centerless hH₀_center
      _ = Nat.card (MulAut M) := card_mulAut_congr eM
  -- Step 2: Sum over all M ∈ S using fiberwise decomposition
  have hsum_le : ∑ p : Pairs, Nat.card (MulAut p.1.1) * Nat.card (MulAut p.2.1) ≤
      ∑ M ∈ S, Nat.card (MulAut M) := by
    rw [← Finset.sum_fiberwise_of_maps_to hΨ_mem]
    exact Finset.sum_le_sum hfiber_le
  refine le_trans ?_ hsum_le
  -- Step 3: Evaluate LHS via Gauss cyclic identity and N/C theorem
  have hLHS : ∑ p : Pairs, Nat.card (MulAut p.1.1) * Nat.card (MulAut p.2.1) =
      Nat.card ConjClass * Nat.card (MulAut H) * Nat.card (Subgroup.centralizer (H : Set G)) := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ H' : ConjClass,
        ∑ L : {L : Subgroup G // IsCyclic L ∧ L ≤ Subgroup.centralizer (H'.1 : Set G)},
            Nat.card (MulAut H'.1) * Nat.card (MulAut L.1) =
          Nat.card (MulAut H) * Nat.card (Subgroup.centralizer (H : Set G)) := by
      intro ⟨H', g, hg⟩
      have eH' : H ≃* H' :=
        (MulAut.conj g).subgroupMap H |>.trans (MulEquiv.subgroupCongr hg.symm)
      rw [← Finset.mul_sum, ← card_mulAut_congr eH']
      congr 1
      have hsub_sum :
          ∑ L : {L : Subgroup G // IsCyclic L ∧ L ≤ Subgroup.centralizer (H' : Set G)},
              Nat.card (MulAut L.1) =
            ∑ L ∈ Finset.univ.filter
              (fun L : Subgroup G => IsCyclic L ∧ L ≤ Subgroup.centralizer (H' : Set G)),
              Nat.card (MulAut L) :=
        (Finset.sum_subtype
          (p := fun L : Subgroup G => IsCyclic L ∧ L ≤ Subgroup.centralizer (H' : Set G))
          (Finset.univ.filter
            (fun L : Subgroup G => IsCyclic L ∧ L ≤ Subgroup.centralizer (H' : Set G)))
          (by intro L; simp)
          (fun L : Subgroup G => Nat.card (MulAut L))).symm
      rw [hsub_sum, sum_cyclic_le_eq_card]
      have hcent_map : (Subgroup.centralizer (H : Set G)).map (MulAut.conj g).toMonoidHom =
          Subgroup.centralizer (H' : Set G) := by
        ext x
        simp only [Subgroup.mem_map, Subgroup.mem_centralizer_iff, hg]
        constructor
        · rintro ⟨c, hc, rfl⟩ h ⟨h₀, hh₀, rfl⟩
          change (g * h₀ * g⁻¹) * (g * c * g⁻¹) = (g * c * g⁻¹) * (g * h₀ * g⁻¹)
          have h1 := hc h₀ hh₀
          calc
            g * h₀ * g⁻¹ * (g * c * g⁻¹) = g * (h₀ * c) * g⁻¹ := by group
            _ = g * (c * h₀) * g⁻¹ := by rw [h1]
            _ = g * c * g⁻¹ * (g * h₀ * g⁻¹) := by group
        · intro hx
          refine ⟨g⁻¹ * x * g, ?_, by change g * (g⁻¹ * x * g) * g⁻¹ = x; group⟩
          intro h₀ hh₀
          have h1 := hx (g * h₀ * g⁻¹) ⟨h₀, hh₀, rfl⟩
          calc
            h₀ * (g⁻¹ * x * g) = g⁻¹ * (g * h₀ * g⁻¹ * x) * g := by group
            _ = g⁻¹ * (x * (g * h₀ * g⁻¹)) * g := by rw [h1]
            _ = g⁻¹ * x * g * h₀ := by group
      have eC : Subgroup.centralizer (H : Set G) ≃* Subgroup.centralizer (H' : Set G) :=
        ((MulAut.conj g).subgroupMap (Subgroup.centralizer (H : Set G))).trans
          (MulEquiv.subgroupCongr hcent_map)
      exact (Nat.card_congr eC.toEquiv).symm
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, mul_assoc]
  rw [hLHS]
  -- Step 4: Orbit-stabilizer for ConjClass and N/C theorem
  have hConj_card : Nat.card ConjClass = (Subgroup.normalizer (H : Set G)).index := by
    rw [Subgroup.index_eq_card]
    let f : (G ⧸ Subgroup.normalizer (H : Set G)) → ConjClass :=
      Quotient.lift (fun g : G => ⟨H.map (MulAut.conj g).toMonoidHom, g, rfl⟩) (by
        intro g₁ g₂ hrel
        apply Subtype.ext
        have hmem : g₁⁻¹ * g₂ ∈ Subgroup.normalizer (H : Set G) :=
          (QuotientGroup.leftRel_apply).mp hrel
        have hmap : H.map (MulAut.conj (g₁⁻¹ * g₂)).toMonoidHom = H :=
          Subgroup.mem_normalizer_iff_map_conj_eq.mp hmem
        calc
          H.map (MulAut.conj g₁).toMonoidHom
              = (H.map (MulAut.conj (g₁⁻¹ * g₂)).toMonoidHom).map
                  (MulAut.conj g₁).toMonoidHom := by rw [hmap]
          _ = H.map ((MulAut.conj g₁).toMonoidHom.comp
                  (MulAut.conj (g₁⁻¹ * g₂)).toMonoidHom) := by rw [Subgroup.map_map]
          _ = H.map (MulAut.conj g₂).toMonoidHom := by
                congr 1; ext x; simp [MulAut.conj_apply, mul_assoc])
    have hf_bij : Function.Bijective f := by
      constructor
      · intro q₁ q₂ hEq
        obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
        rw [QuotientGroup.eq, Subgroup.mem_normalizer_iff_map_conj_eq]
        have hsub : H.map (MulAut.conj g₁).toMonoidHom = H.map (MulAut.conj g₂).toMonoidHom :=
          congrArg Subtype.val hEq
        change H.map (MulAut.conj (g₁⁻¹ * g₂)).toMonoidHom = H
        calc
          H.map (MulAut.conj (g₁⁻¹ * g₂)).toMonoidHom
              = (H.map (MulAut.conj g₂).toMonoidHom).map
                  (MulAut.conj g₁⁻¹).toMonoidHom := by
                rw [Subgroup.map_map]
                congr 1; ext x; simp [MulAut.conj_apply, mul_assoc]
          _ = (H.map (MulAut.conj g₁).toMonoidHom).map
                  (MulAut.conj g₁⁻¹).toMonoidHom := by rw [hsub]
          _ = H := by
                rw [Subgroup.map_map]
                have hid : (MulAut.conj g₁⁻¹).toMonoidHom.comp (MulAut.conj g₁).toMonoidHom =
                    MonoidHom.id G := by
                  ext x; simp [MulAut.conj_apply, mul_assoc]
                rw [hid, Subgroup.map_id]
      · rintro ⟨H', g, rfl⟩
        exact ⟨QuotientGroup.mk g, rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm
  have hNC : Nat.card (Subgroup.normalizer (H : Set G)) =
      Nat.card (Subgroup.centralizer (H : Set G)) * Nat.card H.normalizerMonoidHom.range := by
    have h1 := Subgroup.card_mul_index H.normalizerMonoidHom.ker
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange H.normalizerMonoidHom).toEquiv,
      H.normalizerMonoidHom_ker] at h1
    have eKer : (Subgroup.centralizer (H : Set G)).subgroupOf (Subgroup.normalizer (H : Set G)) ≃*
        Subgroup.centralizer (H : Set G) :=
      (Subgroup.equivMapOfInjective _ (Subgroup.normalizer (H : Set G)).subtype
        (Subgroup.normalizer (H : Set G)).subtype_injective).trans
        (MulEquiv.subgroupCongr
          (Subgroup.map_subgroupOf_eq_of_le (Subgroup.centralizer_le_normalizer (H : Set G))))
    rw [Nat.card_congr eKer.toEquiv] at h1
    exact h1.symm
  have hlag : Nat.card (Subgroup.normalizer (H : Set G)) *
      (Subgroup.normalizer (H : Set G)).index = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card (α := G)]
    exact Subgroup.card_mul_index (Subgroup.normalizer (H : Set G))
  have hdvd : Nat.card H.normalizerMonoidHom.range ∣ Nat.card (MulAut H) :=
    Subgroup.card_subgroup_dvd_card H.normalizerMonoidHom.range
  have hdiv_mul : Nat.card H.normalizerMonoidHom.range *
      (Nat.card (MulAut H) / Nat.card H.normalizerMonoidHom.range) = Nat.card (MulAut H) :=
    Nat.mul_div_cancel' hdvd
  rw [hConj_card]
  have hEq : Fintype.card G * (Nat.card (MulAut H) / Nat.card H.normalizerMonoidHom.range) =
      (Subgroup.normalizer (H : Set G)).index * Nat.card (MulAut H) *
        Nat.card (Subgroup.centralizer (H : Set G)) := by
    calc
      Fintype.card G * (Nat.card (MulAut H) / Nat.card H.normalizerMonoidHom.range)
          = (Nat.card (Subgroup.normalizer (H : Set G)) *
              (Subgroup.normalizer (H : Set G)).index) *
              (Nat.card (MulAut H) / Nat.card H.normalizerMonoidHom.range) := by rw [hlag]
      _ = ((Nat.card (Subgroup.centralizer (H : Set G)) *
              Nat.card H.normalizerMonoidHom.range) *
              (Subgroup.normalizer (H : Set G)).index) *
              (Nat.card (MulAut H) / Nat.card H.normalizerMonoidHom.range) := by rw [hNC]
      _ = (Subgroup.normalizer (H : Set G)).index *
              (Nat.card H.normalizerMonoidHom.range *
                (Nat.card (MulAut H) / Nat.card H.normalizerMonoidHom.range)) *
              Nat.card (Subgroup.centralizer (H : Set G)) := by ring
      _ = (Subgroup.normalizer (H : Set G)).index * Nat.card (MulAut H) *
              Nat.card (Subgroup.centralizer (H : Set G)) := by rw [hdiv_mul]
  exact hEq.le

open Classical in
theorem card_le_sum_centerlessProducts {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (hH : Subgroup.center H = ⊥) :
    Fintype.card G ≤
      ∑ M ∈ Finset.univ.filter (fun M : Subgroup G => M ∈ centerlessProducts G H),
        Nat.card (MulAut M) := by
  have : Finite (MulAut H) :=
    Finite.of_injective (fun f : MulAut H => (f : H → H)) DFunLike.coe_injective
  have hdvd : Nat.card H.normalizerMonoidHom.range ∣ Nat.card (MulAut H) :=
    Subgroup.card_subgroup_dvd_card H.normalizerMonoidHom.range
  have hq_pos : 1 ≤ Nat.card (MulAut H) / Nat.card H.normalizerMonoidHom.range := by
    have hpos : 0 < Nat.card (MulAut H) := Nat.card_pos
    have hle : Nat.card H.normalizerMonoidHom.range ≤ Nat.card (MulAut H) :=
      Nat.le_of_dvd hpos hdvd
    exact Nat.div_pos hle Nat.card_pos
  calc
    Fintype.card G = Fintype.card G * 1 := (mul_one _).symm
    _ ≤ Fintype.card G * (Nat.card (MulAut H) / Nat.card H.normalizerMonoidHom.range) :=
          Nat.mul_le_mul_left _ hq_pos
    _ ≤ _ := centerless_class_sum_ge H hH

/-- Universal Centerless-Spectrum Theorem: if `s` is a finset of pairwise
non-isomorphic nontrivial centerless subgroups of a finite group `G`, then
`1 + s.card ≤ gaussFun G`. -/
theorem centerless_spectrum_gaussFun_ge {G : Type*} [Group G] [Fintype G]
    (s : Finset (Subgroup G))
    (hne : ∀ H ∈ s, H ≠ ⊥)
    (hcenter : ∀ H ∈ s, Subgroup.center H = ⊥)
    (hni : ∀ H₁ ∈ s, ∀ H₂ ∈ s, H₁ ≠ H₂ → ¬ Nonempty (H₁ ≃* H₂)) :
    1 + (s.card : ℚ) ≤ gaussFun G := by
  classical
  let S : Subgroup G → Finset (Subgroup G) :=
    fun H => Finset.univ.filter (fun M : Subgroup G => M ∈ centerlessProducts G H)
  have hdisj : (s : Set (Subgroup G)).PairwiseDisjoint S := by
    intro H₁ h₁ H₂ h₂ hne12
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro M hM₁ hM₂
    rw [Finset.mem_filter] at hM₁ hM₂
    exact Set.disjoint_left.mp
      (disjoint_centerlessProducts (hcenter H₁ h₁) (hcenter H₂ h₂) (hni H₁ h₁ H₂ h₂ hne12))
      hM₁.2 hM₂.2
  have hnc_ge : s.card * Fintype.card G ≤ noncyclicGaussSum G := by
    calc
      s.card * Fintype.card G = ∑ _H ∈ s, Fintype.card G := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ H ∈ s, ∑ M ∈ S H, Nat.card (MulAut M) :=
        Finset.sum_le_sum (fun H hH => card_le_sum_centerlessProducts H (hcenter H hH))
      _ = ∑ M ∈ s.biUnion S, Nat.card (MulAut M) := (Finset.sum_biUnion hdisj).symm
      _ ≤ noncyclicGaussSum G := by
        unfold noncyclicGaussSum
        refine Finset.sum_le_sum_of_subset ?_
        intro M hM
        rw [Finset.mem_biUnion] at hM
        obtain ⟨H, hHs, hMS⟩ := hM
        rw [Finset.mem_filter] at hMS ⊢
        exact ⟨Finset.mem_univ _,
          not_isCyclic_of_mem_centerlessProducts (hne H hHs) (hcenter H hHs) hMS.2⟩
  rw [gaussFun_eq_one_add]
  have hGpos : (0 : ℚ) < (Fintype.card G : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq : ((s.card * Fintype.card G : ℕ) : ℚ) ≤ (noncyclicGaussSum G : ℚ) := by
    exact_mod_cast hnc_ge
  rw [Nat.cast_mul] at hq
  have hdiv : (s.card : ℚ) ≤ (noncyclicGaussSum G : ℚ) / (Fintype.card G : ℚ) :=
    (le_div_iff₀ hGpos).mpr hq
  linarith

/-- If a finite group `G` has two non-isomorphic nontrivial centerless subgroups,
then `3 ≤ gaussFun G`. -/
theorem three_le_gaussFun_of_two_centerless {G : Type*} [Group G] [Fintype G]
    (H₁ H₂ : Subgroup G)
    (h1_ne : H₁ ≠ ⊥) (h2_ne : H₂ ≠ ⊥)
    (h1_center : Subgroup.center H₁ = ⊥) (h2_center : Subgroup.center H₂ = ⊥)
    (hni : ¬ Nonempty (H₁ ≃* H₂)) :
    (3 : ℚ) ≤ gaussFun G := by
  classical
  have h12 : H₁ ≠ H₂ := fun h => hni ⟨MulEquiv.subgroupCongr h⟩
  let s : Finset (Subgroup G) := {H₁, H₂}
  have hscard : s.card = 2 := Finset.card_pair h12
  have h := centerless_spectrum_gaussFun_ge s
    (by
      intro H hH
      rcases Finset.mem_insert.mp hH with rfl | hH2
      · exact h1_ne
      · rw [Finset.mem_singleton.mp hH2]; exact h2_ne)
    (by
      intro H hH
      rcases Finset.mem_insert.mp hH with rfl | hH2
      · exact h1_center
      · rw [Finset.mem_singleton.mp hH2]; exact h2_center)
    (by
      intro A hA B hB hAB
      rcases Finset.mem_insert.mp hA with rfl | hA2 <;>
        rcases Finset.mem_insert.mp hB with rfl | hB2
      · exact absurd rfl hAB
      · rw [Finset.mem_singleton.mp hB2]; exact hni
      · rw [Finset.mem_singleton.mp hA2]; exact fun ⟨e⟩ => hni ⟨e.symm⟩
      · rw [Finset.mem_singleton.mp hA2, Finset.mem_singleton.mp hB2] at hAB
        exact absurd rfl hAB)
  rw [hscard] at h
  norm_num at h
  exact h

/-! ### Elementary Baer–Suzuki Theorem for involutions -/

/-- Two involutions whose product has `2`-power order generate a `2`-group. -/
private theorem isPGroup_closure_pair_of_involution {G : Type*} [Group G] [Finite G]
    {x y : G} {k : ℕ} (hx : x * x = 1) (hy : y * y = 1)
    (hxy : orderOf (x * y) = 2 ^ k) :
    IsPGroup 2 (Subgroup.closure ({x, y} : Set G)) := by
  have hxinv : x⁻¹ = x := eq_inv_of_mul_eq_one_left hx |>.symm
  have hyinv : y⁻¹ = y := eq_inv_of_mul_eq_one_left hy |>.symm
  set r : G := x * y
  have hxr : x * r * x⁻¹ = r⁻¹ := by
    rw [hxinv]
    calc
      x * (x * y) * x = (x * x) * y * x := by group
      _ = y * x := by rw [hx, one_mul]
      _ = y⁻¹ * x⁻¹ := by rw [hxinv, hyinv]
      _ = (x * y)⁻¹ := (mul_inv_rev x y).symm
  let R : Subgroup G := Subgroup.zpowers r
  have hconjR : ∀ a ∈ R, x * a * x⁻¹ = a⁻¹ := by
    rintro _ ⟨m, rfl⟩
    change x * r ^ m * x⁻¹ = (r ^ m)⁻¹
    have h := map_zpow (MulAut.conj x) r m
    simpa [MulAut.conj_apply, hxr, inv_zpow] using h
  let W : Subgroup G :=
    { carrier := {g : G | g ∈ R ∨ g * x ∈ R}
      one_mem' := Or.inl R.one_mem
      mul_mem' := by
        intro a b ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact Or.inl (R.mul_mem ha hb)
        · exact Or.inr (by rw [mul_assoc]; exact R.mul_mem ha hb)
        · refine Or.inr ?_
          have h1 : x * b * x⁻¹ ∈ R := by
            rw [hconjR b hb]
            exact R.inv_mem hb
          have h2 : a * b * x = (a * x) * (x * b * x⁻¹) := by
            rw [hxinv]
            calc
              a * b * x = a * (x * x) * b * x := by rw [hx, mul_one]
              _ = (a * x) * (x * b * x) := by group
          rw [h2]
          exact R.mul_mem ha h1
        · refine Or.inl ?_
          have h1 : x * (b * x) * x⁻¹ ∈ R := by
            rw [hconjR (b * x) hb]
            exact R.inv_mem hb
          have h2 : a * b = (a * x) * (x * (b * x) * x⁻¹) := by
            rw [hxinv]
            calc
              a * b = a * (x * x) * b * (x * x) := by rw [hx, mul_one, mul_one]
              _ = (a * x) * (x * (b * x) * x) := by group
          rw [h2]
          exact R.mul_mem ha h1
      inv_mem' := by
        intro a ha
        rcases ha with ha | ha
        · exact Or.inl (R.inv_mem ha)
        · refine Or.inr ?_
          have h1 : x * (a * x)⁻¹ * x⁻¹ ∈ R := by
            rw [hconjR (a * x)⁻¹ (R.inv_mem ha), inv_inv]
            exact ha
          have h2 : a⁻¹ * x = x * (a * x)⁻¹ * x⁻¹ := by
            rw [hxinv, mul_inv_rev, hxinv]
            calc
              a⁻¹ * x = (x * x) * a⁻¹ * x := by rw [hx, one_mul]
              _ = x * (x * a⁻¹) * x := by group
          rw [h2]
          exact h1 }
  have hcl_le : Subgroup.closure ({x, y} : Set G) ≤ W := by
    rw [Subgroup.closure_le]
    intro g hg
    rcases hg with hgx | hgy
    · rw [hgx]
      exact Or.inr (by rw [hx]; exact R.one_mem)
    · rw [Set.mem_singleton_iff.mp hgy]
      refine Or.inr ?_
      have hyx : y * x = r⁻¹ := by
        rw [← hxinv, ← hyinv, ← mul_inv_rev]
      rw [hyx]
      exact R.inv_mem (Subgroup.mem_zpowers r)
  have hcardR : Nat.card R = 2 ^ k := by
    rw [Nat.card_zpowers, hxy]
  let RW : Subgroup W := R.subgroupOf W
  have hcardRW : Nat.card RW = 2 ^ k := by
    have hRle : R ≤ W := fun a ha => Or.inl ha
    have eRW : RW ≃* R :=
      (Subgroup.equivMapOfInjective RW W.subtype W.subtype_injective).trans
        (MulEquiv.subgroupCongr (Subgroup.map_subgroupOf_eq_of_le hRle))
    rw [Nat.card_congr eRW.toEquiv, hcardR]
  have hidx_le : RW.index ≤ 2 := by
    rw [Subgroup.index_eq_card]
    have hxW : x ∈ W := Or.inr (by rw [hx]; exact R.one_mem)
    let xW : W := ⟨x, hxW⟩
    let f : Bool → W ⧸ RW := fun b => if b then QuotientGroup.mk xW else QuotientGroup.mk 1
    have hsurj : Function.Surjective f := by
      intro q
      obtain ⟨⟨w, hw⟩, rfl⟩ := QuotientGroup.mk_surjective q
      rcases hw with hwR | hwxR
      · refine ⟨false, ?_⟩
        simp only [f, Bool.false_eq_true, ↓reduceIte]
        rw [QuotientGroup.eq]
        change ((1 : W)⁻¹ * ⟨w, Or.inl hwR⟩ : W).1 ∈ R
        simpa using hwR
      · refine ⟨true, ?_⟩
        simp only [f, ↓reduceIte]
        rw [QuotientGroup.eq]
        change (xW⁻¹ * ⟨w, Or.inr hwxR⟩ : W).1 ∈ R
        change x⁻¹ * w ∈ R
        have heq : x⁻¹ * w = (w * x)⁻¹ := by
          have h1 : x * (w * x) * x⁻¹ = (w * x)⁻¹ := hconjR (w * x) hwxR
          rw [hxinv] at h1 ⊢
          calc
            x * w = x * w * (x * x) := by rw [hx, mul_one]
            _ = x * (w * x) * x := by group
            _ = (w * x)⁻¹ := h1
        rw [heq]
        exact R.inv_mem hwxR
    have hle := Nat.card_le_card_of_surjective f hsurj
    simpa using hle
  have hW_p : IsPGroup 2 W := by
    have hlag : Nat.card RW * RW.index = Nat.card W := Subgroup.card_mul_index RW
    have hidx_pos : 0 < RW.index := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_pos
    have hidx_cases : RW.index = 1 ∨ RW.index = 2 := by omega
    rcases hidx_cases with h1 | h2
    · refine IsPGroup.of_card (n := k) ?_
      rw [← hlag, hcardRW, h1, mul_one]
    · refine IsPGroup.of_card (n := k + 1) ?_
      rw [← hlag, hcardRW, h2, pow_succ]
  exact hW_p.of_injective (Subgroup.inclusion hcl_le) (Subgroup.inclusion_injective hcl_le)

/-- The join of two normal `2`-subgroups of a finite group is a normal `2`-subgroup. -/
private theorem isPGroup_sup_of_normal {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} [A.Normal] [B.Normal]
    (hA : IsPGroup 2 A) (hB : IsPGroup 2 B) : IsPGroup 2 (A ⊔ B : Subgroup G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hA
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hB
  let S : Subgroup G :=
    { carrier := {x : G | ∃ u ∈ A, ∃ v ∈ B, x = u * v}
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
        have hconj : v₁ * u₂ * v₁⁻¹ ∈ A := ‹A.Normal›.conj_mem u₂ hu₂ v₁
        refine ⟨u₁ * (v₁ * u₂ * v₁⁻¹), A.mul_mem hu₁ hconj, v₁ * v₂, B.mul_mem hv₁ hv₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨u, hu, v, hv, rfl⟩
        have hconj : v⁻¹ * u⁻¹ * v ∈ A := by
          have := ‹A.Normal›.conj_mem u⁻¹ (A.inv_mem hu) v⁻¹
          simpa using this
        refine ⟨v⁻¹ * u⁻¹ * v, hconj, v⁻¹, B.inv_mem hv, ?_⟩
        group }
  have hEq : A ⊔ B = S := by
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · intro u hu; exact ⟨u, hu, 1, B.one_mem, by simp⟩
      · intro v hv; exact ⟨1, A.one_mem, v, hv, by simp⟩
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hu) (Subgroup.mem_sup_right hv)
  let AS : Subgroup (A ⊔ B : Subgroup G) := A.subgroupOf (A ⊔ B : Subgroup G)
  have : AS.Normal := Subgroup.normal_subgroupOf
  let φ : B →* (A ⊔ B : Subgroup G) ⧸ AS :=
    (QuotientGroup.mk' AS).comp (Subgroup.inclusion le_sup_right)
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
    rw [hEq] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    refine ⟨⟨v, hv⟩, ?_⟩
    change QuotientGroup.mk (⟨v, Subgroup.mem_sup_right hv⟩ : (A ⊔ B : Subgroup G)) =
      QuotientGroup.mk ⟨u * v, Subgroup.mul_mem _ (Subgroup.mem_sup_left hu) (Subgroup.mem_sup_right hv)⟩
    rw [QuotientGroup.eq]
    change (v⁻¹ * (u * v)) ∈ A
    have := ‹A.Normal›.conj_mem u hu v⁻¹
    simpa [mul_assoc] using this
  have hquot_dvd : Nat.card ((A ⊔ B : Subgroup G) ⧸ AS) ∣ Nat.card B := by
    have h1 := Subgroup.card_mul_index φ.ker
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv] at h1
    exact ⟨Nat.card φ.ker, by rw [← h1, mul_comm]⟩
  have hAS_card : Nat.card AS = Nat.card A := by
    have eAS : AS ≃* A :=
      (Subgroup.equivMapOfInjective AS (A ⊔ B).subtype (A ⊔ B).subtype_injective).trans
        (MulEquiv.subgroupCongr (Subgroup.map_subgroupOf_eq_of_le le_sup_left))
    exact Nat.card_congr eAS.toEquiv
  have hlag : Nat.card AS * Nat.card ((A ⊔ B : Subgroup G) ⧸ AS) = Nat.card (A ⊔ B : Subgroup G) := by
    rw [← Subgroup.index_eq_card]
    exact Subgroup.card_mul_index AS
  have hdvd : Nat.card (A ⊔ B : Subgroup G) ∣ 2 ^ (a + b) := by
    rw [← hlag, hAS_card, ha, pow_add]
    exact Nat.mul_dvd_mul_left _ (hb ▸ hquot_dvd)
  exact IsPGroup.of_card_dvd_pow hdvd

/-- `O₂(G)`: the largest normal `2`-subgroup of a finite group `G`. -/
private noncomputable def O2 (G : Type*) [Group G] [Finite G] : Subgroup G :=
  open Classical in
  let : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  (Finset.univ.filter (fun N : Subgroup G => N.Normal ∧ IsPGroup 2 N)).sup
    (id : Subgroup G → Subgroup G)

private theorem O2_normal_and_isPGroup (G : Type*) [Group G] [Finite G] :
    (O2 G).Normal ∧ IsPGroup 2 (O2 G) := by
  classical
  let : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  have haux : ∀ s : Finset (Subgroup G), (∀ N ∈ s, N.Normal ∧ IsPGroup 2 N) →
      let U : Subgroup G := s.sup id
      U.Normal ∧ IsPGroup 2 U := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      dsimp only
      rw [Finset.sup_empty]
      exact ⟨inferInstance, IsPGroup.of_bot⟩
    | insert N s hNs ih =>
      intro hall
      dsimp only
      rw [Finset.sup_insert]
      change (N ⊔ s.sup (id : Subgroup G → Subgroup G)).Normal ∧
        IsPGroup 2 (N ⊔ s.sup (id : Subgroup G → Subgroup G) : Subgroup G)
      have hN := hall N (Finset.mem_insert_self N s)
      have hs := ih (fun K hK => hall K (Finset.mem_insert_of_mem hK))
      dsimp only at hs
      have : N.Normal := hN.1
      have : (s.sup (id : Subgroup G → Subgroup G)).Normal := hs.1
      exact ⟨Subgroup.sup_normal N (s.sup (id : Subgroup G → Subgroup G)),
        isPGroup_sup_of_normal hN.2 hs.2⟩
  exact haux _ (fun N hN => (Finset.mem_filter.mp hN).2)

private theorem le_O2_of_normal_isPGroup {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} (hNnorm : N.Normal) (hNp : IsPGroup 2 N) : N ≤ O2 G := by
  classical
  let : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  exact Finset.le_sup (f := (id : Subgroup G → Subgroup G))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNnorm, hNp⟩)

private theorem map_normal_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {N : Subgroup G} (hN : N.Normal) : (N.map e.toMonoidHom).Normal := by
  refine ⟨fun x hx y => ?_⟩
  rcases hx with ⟨n, hn, rfl⟩
  obtain ⟨g, rfl⟩ := e.surjective y
  refine ⟨g * n * g⁻¹, hN.conj_mem n hn g, ?_⟩
  simp [map_mul, map_inv]

private theorem O2_map_mulEquiv {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (e : G ≃* H) : (O2 G).map e.toMonoidHom = O2 H := by
  have hG := O2_normal_and_isPGroup G
  have hH := O2_normal_and_isPGroup H
  have hle1 : (O2 G).map e.toMonoidHom ≤ O2 H :=
    le_O2_of_normal_isPGroup (map_normal_of_mulEquiv e hG.1) (hG.2.of_equiv (e.subgroupMap (O2 G)))
  have hle2 : (O2 H).map e.symm.toMonoidHom ≤ O2 G :=
    le_O2_of_normal_isPGroup (map_normal_of_mulEquiv e.symm hH.1)
      (hH.2.of_equiv (e.symm.subgroupMap (O2 H)))
  refine le_antisymm hle1 ?_
  have h3 := Subgroup.map_mono (f := e.toMonoidHom) hle2
  rw [Subgroup.map_map] at h3
  have hid : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id H := by
    ext x; simp
  rwa [hid, Subgroup.map_id] at h3

/-- In a finite `2`-group `P`, every proper subgroup `H < ⊤` is strictly smaller than its normalizer. -/
private theorem lt_normalizer_of_isPGroup_two :
    ∀ n : ℕ, ∀ {P : Type*} [Group P] [Finite P], Nat.card P = n →
      IsPGroup 2 P → ∀ H : Subgroup P, H < ⊤ → H < Subgroup.normalizer (H : Set P) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P _ _ hcard hP H hHlt
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hHle : H ≤ Subgroup.normalizer (H : Set P) := Subgroup.le_normalizer
    by_cases hZH : Subgroup.center P ≤ H
    · have : Nontrivial P := by
        obtain ⟨x, _, hx⟩ := IsConcreteLE.exists_of_lt hHlt
        exact ⟨⟨x, 1, fun h => hx (h ▸ H.one_mem)⟩⟩
      have : Nontrivial (Subgroup.center P) := hP.center_nontrivial
      have hZcard : 1 < Nat.card (Subgroup.center P) := Finite.one_lt_card
      let Q := P ⧸ Subgroup.center P
      have hQcard : Nat.card Q < n := by
        rw [← hcard]
        have hlag := Subgroup.card_mul_index (Subgroup.center P)
        rw [Subgroup.index_eq_card] at hlag
        have hQpos : 0 < Nat.card Q := Nat.card_pos
        nlinarith
      have hQp : IsPGroup 2 Q := hP.to_quotient (Subgroup.center P)
      let HQ : Subgroup Q := H.map (QuotientGroup.mk' (Subgroup.center P))
      have hHQlt : HQ < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        apply hHlt.ne
        refine top_unique ?_
        intro x _
        have hxHQ : QuotientGroup.mk' (Subgroup.center P) x ∈ HQ := htop.symm ▸ Subgroup.mem_top _
        rcases hxHQ with ⟨y, hyH, hyx⟩
        have hdiff : y⁻¹ * x ∈ Subgroup.center P := QuotientGroup.eq.mp hyx
        have hxmem := H.mul_mem hyH (hZH hdiff)
        simpa [mul_assoc] using hxmem
      have hltQ := ih (Nat.card Q) hQcard rfl hQp HQ hHQlt
      obtain ⟨q, hqN, hqnot⟩ := IsConcreteLE.exists_of_lt hltQ
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      refine lt_of_le_of_ne hHle ?_
      intro hEq
      have hgN : g ∈ Subgroup.normalizer (H : Set P) := by
        rw [Subgroup.mem_normalizer_iff]
        intro h
        have hqiff := Subgroup.mem_normalizer_iff.mp hqN (QuotientGroup.mk h)
        constructor
        · intro hh
          have h1 : QuotientGroup.mk (g * h * g⁻¹) ∈ HQ :=
            hqiff.mp ⟨h, hh, rfl⟩
          rcases h1 with ⟨y, hyH, hyEq⟩
          have hdiff : y⁻¹ * (g * h * g⁻¹) ∈ Subgroup.center P := QuotientGroup.eq.mp hyEq
          have hmem := H.mul_mem hyH (hZH hdiff)
          simpa [mul_assoc] using hmem
        · intro hgh
          have h1 : QuotientGroup.mk h ∈ HQ := hqiff.mpr ⟨g * h * g⁻¹, hgh, rfl⟩
          rcases h1 with ⟨y, hyH, hyEq⟩
          have hdiff : y⁻¹ * h ∈ Subgroup.center P := QuotientGroup.eq.mp hyEq
          have hmem := H.mul_mem hyH (hZH hdiff)
          simpa [mul_assoc] using hmem
      have hgH : g ∈ H := hEq.symm ▸ hgN
      exact hqnot ⟨g, hgH, rfl⟩
    · refine lt_of_le_of_ne hHle ?_
      intro hEq
      apply hZH
      intro z hz
      rw [hEq, Subgroup.mem_normalizer_iff]
      intro h
      have hcomm : h * z = z * h := Subgroup.mem_center_iff.mp hz h
      have hconj : z * h * z⁻¹ = h := by
        rw [← hcomm]
        group
      rw [hconj]

/-- Every proper subgroup of a finite group is contained in a maximal subgroup (`IsCoatom`). -/
private theorem exists_le_coatom_of_lt_top {G : Type*} [Group G] [Finite G]
    {W : Subgroup G} (hW : W < ⊤) : ∃ M : Subgroup G, W ≤ M ∧ IsCoatom M := by
  classical
  let : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S := Finset.univ.filter (fun K : Subgroup G => W ≤ K ∧ K < ⊤)
  have hSne : S.Nonempty := ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hW⟩⟩
  obtain ⟨M, hMS, hMmax⟩ := S.exists_max_image (fun K : Subgroup G => Nat.card K) hSne
  rw [Finset.mem_filter] at hMS
  refine ⟨M, hMS.2.1, hMS.2.2.ne, fun K hMK => ?_⟩
  by_contra hKne
  have hKlt : K < ⊤ := lt_top_iff_ne_top.mpr hKne
  have hKS : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMS.2.1.trans hMK.le, hKlt⟩
  have hle := hMmax K hKS
  have hcard_lt : Nat.card M < Nat.card K := by
    let : Fintype M := Fintype.ofFinite M
    let : Fintype K := Fintype.ofFinite K
    have hinj : Function.Injective (Subgroup.inclusion hMK.le) :=
      Subgroup.inclusion_injective hMK.le
    have hnsurj : ¬ Function.Surjective (Subgroup.inclusion hMK.le) := by
      intro hsurj
      obtain ⟨x, hxK, hxM⟩ := IsConcreteLE.exists_of_lt hMK
      obtain ⟨y, hy⟩ := hsurj ⟨x, hxK⟩
      have hyval : (y : G) = x := congrArg Subtype.val hy
      exact hxM (hyval ▸ y.2)
    have hlt := Fintype.card_lt_of_injective_not_surjective _ hinj hnsurj
    simpa [Nat.card_eq_fintype_card] using hlt
  omega

/-- Auxiliary universe-fixed strong induction for Baer–Suzuki for involutions. -/
private theorem baer_suzuki_involution_aux :
    ∀ n : ℕ, ∀ (G : Type*) [Group G] [Fintype G], Fintype.card G = n →
      ∀ t : G, orderOf t = 2 →
      (∀ g : G, ∃ k : ℕ, orderOf (t * (g * t * g⁻¹)) = 2 ^ k) →
      IsPGroup 2 (Subgroup.normalClosure ({t} : Set G)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcardG t ht h2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have ht_ne1 : t ≠ 1 := by
      intro h1; rw [h1, orderOf_one] at ht; omega
    have ht_sq : t * t = 1 := by
      have h := pow_orderOf_eq_one t
      rw [ht, sq] at h
      exact h
    -- Strict subgroup has strictly smaller cardinality
    have hcard_lt : ∀ K : Subgroup G, K < ⊤ → Nat.card K < Fintype.card G := by
      intro K hK
      let : Fintype K := Fintype.ofFinite K
      have hnsurj : ¬ Function.Surjective K.subtype := by
        intro hsurj
        obtain ⟨x, _, hxK⟩ := IsConcreteLE.exists_of_lt hK
        obtain ⟨y, rfl⟩ := hsurj x
        exact hxK y.2
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_injective_not_surjective K.subtype K.subtype_injective hnsurj
    -- Case 0: G itself is a 2-group
    by_cases hGp : IsPGroup 2 G
    · exact hGp.to_subgroup _
    -- Case 1: normalClosure {t} < ⊤
    by_cases hKtop : Subgroup.normalClosure ({t} : Set G) < ⊤
    · let K := Subgroup.normalClosure ({t} : Set G)
      let : Fintype K := Fintype.ofFinite K
      have hKcard : Fintype.card K < n := by
        rw [← hcardG, ← Nat.card_eq_fintype_card]
        exact hcard_lt K hKtop
      let tK : K := ⟨t, Subgroup.subset_normalClosure rfl⟩
      have htK_ord : orderOf tK = 2 := by
        rw [← Subgroup.orderOf_coe]
        exact ht
      have h2K : ∀ k : K, ∃ m : ℕ, orderOf (tK * (k * tK * k⁻¹)) = 2 ^ m := by
        intro k
        obtain ⟨m, hm⟩ := h2 k.1
        refine ⟨m, ?_⟩
        have hcoe : ((tK * (k * tK * k⁻¹) : K) : G) = t * (k.1 * t * k.1⁻¹) := rfl
        rw [← Subgroup.orderOf_coe, hcoe, hm]
      have hncK : IsPGroup 2 (Subgroup.normalClosure ({tK} : Set K)) :=
        ih (Fintype.card K) hKcard K rfl tK htK_ord h2K
      have htK_O2 : tK ∈ O2 K :=
        le_O2_of_normal_isPGroup inferInstance hncK (Subgroup.subset_normalClosure rfl)
      let M : Subgroup G := (O2 K).map K.subtype
      have hO2K := O2_normal_and_isPGroup K
      have hMp : IsPGroup 2 M :=
        hO2K.2.of_equiv (Subgroup.equivMapOfInjective (O2 K) K.subtype K.subtype_injective)
      have hMnorm : M.Normal := by
        refine ⟨fun m hm g => ?_⟩
        rcases hm with ⟨k, hk, rfl⟩
        let cK : MulAut K :=
          { toFun := fun x => ⟨g * x.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 g⟩
            invFun := fun x =>
              ⟨g⁻¹ * x.1 * g, by simpa using Subgroup.Normal.conj_mem inferInstance x.1 x.2 g⁻¹⟩
            left_inv := fun x => Subtype.ext (by group)
            right_inv := fun x => Subtype.ext (by group)
            map_mul' := fun x y => Subtype.ext (by
              change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹)
              group) }
        have hfix : (O2 K).map cK.toMonoidHom = O2 K := O2_map_mulEquiv cK
        have hmem : cK k ∈ O2 K := by
          rw [← hfix]
          exact ⟨k, hk, rfl⟩
        exact ⟨cK k, hmem, rfl⟩
      have hKleM : K ≤ M := by
        refine Subgroup.normalClosure_le_normal (N := M) ?_
        rintro x rfl
        exact ⟨tK, htK_O2, rfl⟩
      exact hMp.of_injective (Subgroup.inclusion hKleM) (Subgroup.inclusion_injective hKleM)
    -- Now normalClosure {t} = ⊤
    have hKeqTop : Subgroup.normalClosure ({t} : Set G) = ⊤ :=
      of_not_not (mt lt_top_iff_ne_top.mpr hKtop)
    -- Case 2: O2 G ≠ ⊥
    by_cases hO2 : O2 G ≠ ⊥
    · have hO2_props := O2_normal_and_isPGroup G
      have : (O2 G).Normal := hO2_props.1
      let Q := G ⧸ O2 G
      let : Fintype Q := Fintype.ofFinite Q
      have hO2_gt1 : 1 < Nat.card (O2 G) := by
        have : Nontrivial (O2 G) := (Subgroup.nontrivial_iff_ne_bot _).mpr hO2
        exact Finite.one_lt_card
      have hQcard : Fintype.card Q < n := by
        rw [← hcardG]
        have hlag := Subgroup.card_mul_index (O2 G)
        rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card (α := Q),
          Nat.card_eq_fintype_card (α := G)] at hlag
        have hQpos : 0 < Fintype.card Q := Fintype.card_pos
        nlinarith
      let tQ : Q := QuotientGroup.mk t
      by_cases htQ1 : tQ = 1
      · have htO2 : t ∈ O2 G := (QuotientGroup.eq_one_iff t).mp htQ1
        have hle : Subgroup.normalClosure ({t} : Set G) ≤ O2 G := by
          refine Subgroup.normalClosure_le_normal (N := O2 G) ?_
          rintro x rfl; exact htO2
        exact hO2_props.2.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
      · have htQ_ord : orderOf tQ = 2 := by
          have hsq : tQ ^ 2 = 1 := by
            change QuotientGroup.mk (t ^ 2) = 1
            rw [sq, ht_sq]
            rfl
          have hdvd : orderOf tQ ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
          rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
          · exact absurd (orderOf_eq_one_iff.mp h1) htQ1
          · exact h2'
        have h2Q : ∀ q : Q, ∃ m : ℕ, orderOf (tQ * (q * tQ * q⁻¹)) = 2 ^ m := by
          intro q
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
          obtain ⟨k, hk⟩ := h2 g
          have hdvd : orderOf (tQ * (QuotientGroup.mk g * tQ * (QuotientGroup.mk g)⁻¹)) ∣ 2 ^ k := by
            rw [← hk]
            have heq : tQ * (QuotientGroup.mk g * tQ * (QuotientGroup.mk g)⁻¹) =
                QuotientGroup.mk' (O2 G) (t * (g * t * g⁻¹)) := by
              simp [tQ]
            rw [heq]
            exact orderOf_map_dvd (QuotientGroup.mk' (O2 G)) _
          obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
          exact ⟨m, hm⟩
        have hncQ : IsPGroup 2 (Subgroup.normalClosure ({tQ} : Set Q)) :=
          ih (Fintype.card Q) hQcard Q rfl tQ htQ_ord h2Q
        have hncQ_top : Subgroup.normalClosure ({tQ} : Set Q) = ⊤ := by
          refine top_unique ?_
          intro q _
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
          have hgK : g ∈ Subgroup.normalClosure ({t} : Set G) := hKeqTop.symm ▸ Subgroup.mem_top g
          have hmap_le : (Subgroup.normalClosure ({t} : Set G)).map (QuotientGroup.mk' (O2 G)) ≤
              Subgroup.normalClosure ({tQ} : Set Q) := by
            rw [Subgroup.map_le_iff_le_comap]
            refine Subgroup.normalClosure_le_normal ?_
            rintro x rfl
            exact Subgroup.subset_normalClosure rfl
          exact hmap_le ⟨g, hgK, rfl⟩
        have hQp : IsPGroup 2 Q := by
          rw [hncQ_top] at hncQ
          exact hncQ.of_equiv (Subgroup.topEquiv (G := Q))
        obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hO2_props.2
        obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hQp
        have hG_isP : IsPGroup 2 G := by
          refine IsPGroup.of_card (n := a + b) ?_
          have hlag := Subgroup.card_mul_index (O2 G)
          rw [Subgroup.index_eq_card, ha, hb, ← pow_add] at hlag
          exact hlag.symm
        exact absurd hG_isP hGp
    -- Case 3: ¬ IsPGroup 2 G, normalClosure {t} = ⊤, O2 G = ⊥
    push Not at hO2
    exfalso
    let O2_in : Subgroup G → Subgroup G := fun K => (O2 K).map K.subtype
    have hO2_in_le : ∀ K : Subgroup G, O2_in K ≤ K := by
      intro K x hx; rcases hx with ⟨k, _, rfl⟩; exact k.2
    have hO2_in_p : ∀ K : Subgroup G, IsPGroup 2 (O2_in K) := by
      intro K
      exact (O2_normal_and_isPGroup K).2.of_equiv
        (Subgroup.equivMapOfInjective (O2 K) K.subtype K.subtype_injective)
    have hO2_in_norm : ∀ K : Subgroup G, K ≤ Subgroup.normalizer (O2_in K : Set G) := by
      intro K k hk
      rw [Subgroup.mem_normalizer_iff]
      have hnorm : (O2 K).Normal := (O2_normal_and_isPGroup K).1
      intro x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨⟨k, hk⟩ * y * ⟨k, hk⟩⁻¹, hnorm.conj_mem y hy ⟨k, hk⟩, rfl⟩
      · rintro ⟨y, hy, hyEq⟩
        change (y : G) = k * x * k⁻¹ at hyEq
        have hx : x = k⁻¹ * y.1 * k := by
          calc
            x = k⁻¹ * (k * x * k⁻¹) * k := by group
            _ = k⁻¹ * y.1 * k := by rw [← hyEq]
        refine ⟨⟨k, hk⟩⁻¹ * y * ⟨k, hk⟩, ?_, hx.symm⟩
        simpa using hnorm.conj_mem y hy ⟨k, hk⟩⁻¹
    have hO2_in_conj : ∀ (K : Subgroup G) (g : G),
        O2_in (K.map (MulAut.conj g).toMonoidHom) =
          (O2_in K).map (MulAut.conj g).toMonoidHom := by
      intro K g
      let e : K ≃* K.map (MulAut.conj g).toMonoidHom := (MulAut.conj g).subgroupMap K
      have h1 := O2_map_mulEquiv e
      ext x
      simp only [O2_in, Subgroup.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [← h1] at hy
        rcases hy with ⟨z, hz, rfl⟩
        exact ⟨z.1, ⟨z, hz, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨e z, ?_, rfl⟩
        rw [← h1]
        exact ⟨z, hz, rfl⟩
    -- By IH, every conjugate of t inside any proper subgroup K < ⊤ lies in O2_in K
    have hconj_mem_O2 : ∀ (K : Subgroup G), K < ⊤ → ∀ g : G,
        g * t * g⁻¹ ∈ K → g * t * g⁻¹ ∈ O2_in K := by
      intro K hKlt g hgK
      let : Fintype K := Fintype.ofFinite K
      have hKcard : Fintype.card K < n := by
        rw [← hcardG, ← Nat.card_eq_fintype_card]
        exact hcard_lt K hKlt
      let xK : K := ⟨g * t * g⁻¹, hgK⟩
      have hxK_ord : orderOf xK = 2 := by
        rw [← Subgroup.orderOf_coe]
        exact (orderOf_conj_eq g t).trans ht
      have h2K : ∀ k : K, ∃ m : ℕ, orderOf (xK * (k * xK * k⁻¹)) = 2 ^ m := by
        intro k
        obtain ⟨m, hm⟩ := h2 (g⁻¹ * k.1 * g)
        refine ⟨m, ?_⟩
        rw [← Subgroup.orderOf_coe]
        have hEq : ((xK * (k * xK * k⁻¹) : K) : G) =
            g * (t * ((g⁻¹ * k.1 * g) * t * (g⁻¹ * k.1 * g)⁻¹)) * g⁻¹ := by
          change (g * t * g⁻¹) * (k.1 * (g * t * g⁻¹) * k.1⁻¹) = _
          group
        rw [hEq, orderOf_conj_eq, hm]
      have hncK : IsPGroup 2 (Subgroup.normalClosure ({xK} : Set K)) :=
        ih (Fintype.card K) hKcard K rfl xK hxK_ord h2K
      have hxO2 : xK ∈ O2 K :=
        le_O2_of_normal_isPGroup inferInstance hncK (Subgroup.subset_normalClosure rfl)
      exact ⟨xK, hxO2, rfl⟩
    -- 2-Zipper property
    let Zip : Subgroup G → Prop := fun S =>
      S ≠ ⊥ ∧ IsPGroup 2 S ∧ ∀ K : Subgroup G, K < ⊤ → S ≤ K → S ≤ O2_in K
    have hZip_conj : ∀ {S : Subgroup G} (g : G), Zip S →
        Zip (S.map (MulAut.conj g).toMonoidHom) := by
      intro S g ⟨hSne, hSp, hSO2⟩
      refine ⟨?_, hSp.of_equiv ((MulAut.conj g).subgroupMap S), ?_⟩
      · intro hbot
        apply hSne
        have h1 := congrArg (Subgroup.map (MulAut.conj g⁻¹).toMonoidHom) hbot
        rw [Subgroup.map_map, Subgroup.map_bot] at h1
        have hid : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom =
            MonoidHom.id G := by ext x; simp [MulAut.conj_apply, mul_assoc]
        rwa [hid, Subgroup.map_id] at h1
      · intro K hKlt hSK
        let K' := K.map (MulAut.conj g⁻¹).toMonoidHom
        have hK'lt : K' < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro htop
          apply hKlt.ne
          have h1 := congrArg (Subgroup.map (MulAut.conj g).toMonoidHom) htop
          rw [Subgroup.map_map] at h1
          have hid : (MulAut.conj g).toMonoidHom.comp (MulAut.conj g⁻¹).toMonoidHom =
              MonoidHom.id G := by ext x; simp [MulAut.conj_apply, mul_assoc]
          rw [hid, Subgroup.map_id] at h1
          have htop' : (⊤ : Subgroup G).map (MulAut.conj g).toMonoidHom = ⊤ :=
            Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective
          exact h1.trans htop'
        have hSK' : S ≤ K' := by
          intro s hs
          exact ⟨g * s * g⁻¹, hSK ⟨s, hs, rfl⟩, by simp [mul_assoc]⟩
        have hSO := hSO2 K' hK'lt hSK'
        have hmap := Subgroup.map_mono (f := (MulAut.conj g).toMonoidHom) hSO
        rw [← hO2_in_conj K' g] at hmap
        have hK'g : K'.map (MulAut.conj g).toMonoidHom = K := by
          dsimp only [K']
          rw [Subgroup.map_map]
          have hid : (MulAut.conj g).toMonoidHom.comp (MulAut.conj g⁻¹).toMonoidHom =
              MonoidHom.id G := by ext x; simp [MulAut.conj_apply, mul_assoc]
          rw [hid, Subgroup.map_id]
        rwa [hK'g] at hmap
    have hZip_sup : ∀ {S₁ S₂ : Subgroup G}, Zip S₁ → Zip S₂ → S₁ ⊔ S₂ < ⊤ → Zip (S₁ ⊔ S₂) := by
      intro S₁ S₂ ⟨h1ne, _, h1O2⟩ ⟨_, _, h2O2⟩ hlt
      have hsupO2 : ∀ K : Subgroup G, K < ⊤ → S₁ ⊔ S₂ ≤ K → S₁ ⊔ S₂ ≤ O2_in K := by
        intro K hKlt hle
        exact sup_le (h1O2 K hKlt (le_sup_left.trans hle)) (h2O2 K hKlt (le_sup_right.trans hle))
      refine ⟨?_, ?_, hsupO2⟩
      · intro hbot
        exact h1ne (le_antisymm (le_sup_left.trans hbot.le) bot_le)
      · have hle := hsupO2 (S₁ ⊔ S₂) hlt le_rfl
        exact (hO2_in_p (S₁ ⊔ S₂)).of_injective (Subgroup.inclusion hle)
          (Subgroup.inclusion_injective hle)
    -- 2-Zipper Lemma by strong induction on `Nat.card G - Nat.card S`
    have hZipper : ∀ d : ℕ, ∀ S : Subgroup G, Nat.card G - Nat.card S = d → Zip S →
        ∀ M₁ M₂ : Subgroup G, IsCoatom M₁ → IsCoatom M₂ → S ≤ M₁ → S ≤ M₂ → M₁ = M₂ := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ihd =>
        intro S hd hZipS M₁ M₂ hM₁ hM₂ hSM₁ hSM₂
        by_contra hM₁₂
        have hSnorm_lt : Subgroup.normalizer (S : Set G) < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro htop
          have hSn : S.Normal := Subgroup.normalizer_eq_top_iff.mp htop
          have hSle : S ≤ O2 G := le_O2_of_normal_isPGroup hSn hZipS.2.1
          rw [hO2] at hSle
          exact hZipS.1 (le_antisymm hSle bot_le)
        obtain ⟨M, hNM, hM⟩ := exists_le_coatom_of_lt_top hSnorm_lt
        have hstep : ∀ M₀ : Subgroup G, IsCoatom M₀ → S ≤ M₀ → M₀ ≠ M → False := by
          intro M₀ hM₀ hSM₀ hM₀M
          let O := O2_in M₀
          have hM₀lt : M₀ < ⊤ := lt_top_iff_ne_top.mpr hM₀.1
          have hSO : S ≤ O := hZipS.2.2 M₀ hM₀lt hSM₀
          let N := O ⊓ Subgroup.normalizer (S : Set G)
          have hSN : S ≤ N := le_inf hSO Subgroup.le_normalizer
          have hNM₀ : N ≤ M₀ := inf_le_left.trans (hO2_in_le M₀)
          have hNM' : N ≤ M := inf_le_right.trans hNM
          have hex : ∃ x : G, S.map (MulAut.conj x).toMonoidHom ≠ S ∧
              S.map (MulAut.conj x).toMonoidHom ≤ N := by
            by_cases hNO : N = O
            · have hM₀_not_le : ¬ M₀ ≤ Subgroup.normalizer (S : Set G) := by
                intro hle
                have hleM : M₀ ≤ M := hle.trans hNM
                rcases eq_or_lt_of_le hleM with rfl | hlt
                · exact hM₀M rfl
                · exact hM.1 (hM₀.2 M hlt)
              have hex_x : ∃ x ∈ M₀, x ∉ Subgroup.normalizer (S : Set G) := by
                by_contra hall
                push Not at hall
                exact hM₀_not_le hall
              obtain ⟨x, hxM₀, hxnot⟩ := hex_x
              refine ⟨x, fun heq => hxnot (Subgroup.mem_normalizer_iff_map_conj_eq.mpr heq), ?_⟩
              rw [hNO]
              have hOx : O.map (MulAut.conj x).toMonoidHom = O :=
                Subgroup.mem_normalizer_iff_map_conj_eq.mp (hO2_in_norm M₀ hxM₀)
              exact (Subgroup.map_mono hSO).trans hOx.le
            · have hNltO : N < O := lt_of_le_of_ne inf_le_left hNO
              let N_O : Subgroup O := N.subgroupOf O
              have hNO_lt : N_O < ⊤ := by
                rw [lt_top_iff_ne_top]
                intro htop
                apply hNO
                refine le_antisymm inf_le_left ?_
                intro o ho
                have : (⟨o, ho⟩ : O) ∈ N_O := htop.symm ▸ Subgroup.mem_top _
                exact this
              have hlt := lt_normalizer_of_isPGroup_two (Nat.card O) rfl (hO2_in_p M₀) N_O hNO_lt
              obtain ⟨⟨x, hxO⟩, hxnorm, hxnot⟩ := IsConcreteLE.exists_of_lt hlt
              have hxnotN : x ∉ N := hxnot
              have hxnotNS : x ∉ Subgroup.normalizer (S : Set G) := fun h => hxnotN ⟨hxO, h⟩
              refine ⟨x, fun heq => hxnotNS (Subgroup.mem_normalizer_iff_map_conj_eq.mpr heq), ?_⟩
              rintro y ⟨s, hs, rfl⟩
              have hsO : s ∈ O := hSO hs
              have hsNO : (⟨s, hsO⟩ : O) ∈ N_O := hSN hs
              have hmem := (Subgroup.mem_normalizer_iff.mp hxnorm ⟨s, hsO⟩).mp hsNO
              exact hmem
          obtain ⟨x, hSx_ne, hSx_le⟩ := hex
          let S' := S.map (MulAut.conj x).toMonoidHom
          let T := S ⊔ S'
          have hTleN : T ≤ N := sup_le hSN hSx_le
          have hTM₀ : T ≤ M₀ := hTleN.trans hNM₀
          have hTM : T ≤ M := hTleN.trans hNM'
          have hTlt : T < ⊤ := lt_of_le_of_lt hTM₀ hM₀lt
          have hSltT : S < T := by
            refine lt_of_le_of_ne le_sup_left ?_
            intro hEq
            have hS'leS : S' ≤ S := le_sup_right.trans hEq.symm.le
            have hcardS' : Nat.card S' = Nat.card S :=
              (Nat.card_congr ((MulAut.conj x).subgroupMap S).toEquiv).symm
            exact hSx_ne (Subgroup.eq_of_le_of_card_ge hS'leS hcardS'.ge)
          have hcardS_lt_T : Nat.card S < Nat.card T := by
            let : Fintype S := Fintype.ofFinite S
            let : Fintype T := Fintype.ofFinite T
            have hnsurj : ¬ Function.Surjective (Subgroup.inclusion hSltT.le) := by
              intro hsurj
              obtain ⟨y, hyT, hyS⟩ := IsConcreteLE.exists_of_lt hSltT
              obtain ⟨z, hz⟩ := hsurj ⟨y, hyT⟩
              have hzval : (z : G) = y := congrArg Subtype.val hz
              exact hyS (hzval ▸ z.2)
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            exact Fintype.card_lt_of_injective_not_surjective _
              (Subgroup.inclusion_injective hSltT.le) hnsurj
          have hcardT_le_G : Nat.card T ≤ Nat.card G :=
            (Subgroup.card_le_of_le (le_top : T ≤ ⊤)).trans_eq Subgroup.card_top
          have hd_lt : Nat.card G - Nat.card T < d := by omega
          have hZipT : Zip T := hZip_sup hZipS (hZip_conj x hZipS) hTlt
          exact hM₀M (ihd (Nat.card G - Nat.card T) hd_lt T rfl hZipT M₀ M hM₀ hM hTM₀ hTM)
        by_cases h1M : M₁ = M
        · subst h1M
          exact hstep M₂ hM₂ hSM₂ (Ne.symm hM₁₂)
        · exact hstep M₁ hM₁ hSM₁ h1M
    -- Final contradiction using Zip (zpowers t)
    have hZip_t : Zip (Subgroup.zpowers t) := by
      refine ⟨?_, ?_, ?_⟩
      · intro hbot
        have ht1 : t ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_zpowers t
        exact ht_ne1 (Subgroup.mem_bot.mp ht1)
      · refine IsPGroup.of_card (n := 1) ?_
        rw [Nat.card_zpowers, ht, pow_one]
      · intro K hKlt hle
        rw [Subgroup.zpowers_le] at hle ⊢
        have h1 := hconj_mem_O2 K hKlt 1 (by simpa using hle)
        simpa using h1
    have ht_lt : Subgroup.zpowers t < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hGp
      have hp : IsPGroup 2 (Subgroup.zpowers t) := hZip_t.2.1
      rw [htop] at hp
      exact hp.of_equiv (Subgroup.topEquiv (G := G))
    obtain ⟨M, htM, hM⟩ := exists_le_coatom_of_lt_top ht_lt
    have hall_in_M : ∀ g : G, g * t * g⁻¹ ∈ M := by
      intro g
      obtain ⟨k, hk⟩ := h2 g
      let W := Subgroup.closure ({t, g * t * g⁻¹} : Set G)
      have hconj_sq : (g * t * g⁻¹) * (g * t * g⁻¹) = 1 := by
        calc
          g * t * g⁻¹ * (g * t * g⁻¹) = g * (t * t) * g⁻¹ := by group
          _ = 1 := by rw [ht_sq]; group
      have hWp : IsPGroup 2 W := isPGroup_closure_pair_of_involution ht_sq hconj_sq hk
      have hWlt : W < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        apply hGp
        rw [htop] at hWp
        exact hWp.of_equiv (Subgroup.topEquiv (G := G))
      obtain ⟨M', hWM', hM'⟩ := exists_le_coatom_of_lt_top hWlt
      have htW : Subgroup.zpowers t ≤ W :=
        Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert t _))
      have hMM' : M = M' :=
        hZipper (Nat.card G - Nat.card (Subgroup.zpowers t)) (Subgroup.zpowers t) rfl
          hZip_t M M' hM hM' htM (htW.trans hWM')
      rw [hMM']
      exact hWM' (Subgroup.subset_closure (Set.mem_insert_of_mem t rfl))
    have htop_le_M : ⊤ ≤ M := by
      rw [← hKeqTop, Subgroup.normalClosure, Subgroup.closure_le]
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨y, hy, hconj⟩
      rw [Set.mem_singleton_iff.mp hy] at hconj
      obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
      exact hall_in_M g
    exact hM.1 (top_unique htop_le_M)

/-- Elementary Baer–Suzuki Theorem for involutions: if `t ∈ G` is an involution
(`orderOf t = 2`) in a finite group `G` such that the product of every two conjugates of `t`
has `2`-power order, then `Subgroup.normalClosure {t}` is a `2`-group. -/
theorem baer_suzuki_involution {G : Type*} [Group G] [Fintype G]
    (t : G) (ht : orderOf t = 2)
    (h2 : ∀ g₁ g₂ : G, ∃ k : ℕ, orderOf ((g₁ * t * g₁⁻¹) * (g₂ * t * g₂⁻¹)) = 2 ^ k) :
    IsPGroup 2 (Subgroup.normalClosure ({t} : Set G)) :=
  baer_suzuki_involution_aux (Fintype.card G) G rfl t ht fun g => by
    simpa using h2 1 g

/-! ### Even-order non-abelian simple groups and subgroups -/

/-- Every positive integer that is not a power of `2` has an odd prime divisor. -/
private theorem exists_odd_prime_dvd_of_not_pow_two :
    ∀ m : ℕ, 0 < m → (∀ k : ℕ, m ≠ 2 ^ k) → ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hnot
    by_cases heven : 2 ∣ m
    · obtain ⟨q, rfl⟩ := heven
      have hqpos : 0 < q := by omega
      have hqlt : q < 2 * q := by omega
      have hqnot : ∀ k : ℕ, q ≠ 2 ^ k := by
        intro k hk
        exact hnot (k + 1) (by rw [hk, pow_succ'])
      obtain ⟨p, hp, hodd, hdvd⟩ := ih q hqlt hqpos hqnot
      exact ⟨p, hp, hodd, hdvd.trans (dvd_mul_left q 2)⟩
    · have hm1 : m ≠ 1 := fun h => hnot 0 (by simpa using h)
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hdvd : p ∣ m := Nat.minFac_dvd m
      have hp2 : p ≠ 2 := fun h => heven (h ▸ hdvd)
      have hodd : Odd p := hp.odd_of_ne_two hp2
      exact ⟨p, hp, hodd, hdvd⟩

/-- Every finite non-abelian simple group of even order contains a dihedral subgroup `D_{2p}`
for some odd prime `p`. -/
theorem exists_dihedral_odd_prime_of_even_nonabelian_simple {T : Type*} [Group T] [Fintype T]
    [IsSimpleGroup T] (hnonab : ¬ IsMulCommutative T) (heven : Even (Fintype.card T)) :
    ∃ (p : ℕ) (D : Subgroup T), p.Prime ∧ Odd p ∧ Nonempty (DihedralGroup p ≃* D) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hZbot : Subgroup.center T = ⊥ := by
    rcases (inferInstance : (Subgroup.center T).Normal).eq_bot_or_eq_top with h | h
    · exact h
    · exfalso
      apply hnonab
      refine ⟨⟨fun a b => ?_⟩⟩
      exact Subgroup.mem_center_iff.mp (h.symm ▸ Subgroup.mem_top b) a
  have h2dvd : 2 ∣ Fintype.card T := even_iff_two_dvd.mp heven
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card 2 h2dvd
  have ht_ne1 : t ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at ht; omega
  have hex_not2 : ∃ g₁ g₂ : T, ∀ k : ℕ, orderOf ((g₁ * t * g₁⁻¹) * (g₂ * t * g₂⁻¹)) ≠ 2 ^ k := by
    by_contra hall
    push Not at hall
    have hncP : IsPGroup 2 (Subgroup.normalClosure ({t} : Set T)) :=
      baer_suzuki_involution t ht hall
    have hnc_ne : Subgroup.normalClosure ({t} : Set T) ≠ ⊥ := by
      intro hbot
      have ht1 : t ∈ (⊥ : Subgroup T) := hbot ▸ Subgroup.subset_normalClosure rfl
      exact ht_ne1 (Subgroup.mem_bot.mp ht1)
    have hnc_top : Subgroup.normalClosure ({t} : Set T) = ⊤ :=
      (inferInstance : (Subgroup.normalClosure ({t} : Set T)).Normal).eq_bot_or_eq_top.resolve_left
        hnc_ne
    have hTp : IsPGroup 2 T := by
      rw [hnc_top] at hncP
      exact hncP.of_equiv (Subgroup.topEquiv (G := T))
    have hZnt : Nontrivial (Subgroup.center T) := hTp.center_nontrivial
    have hZne : Subgroup.center T ≠ ⊥ := (Subgroup.nontrivial_iff_ne_bot _).mp hZnt
    exact hZne hZbot
  obtain ⟨g₁, g₂, hnot2⟩ := hex_not2
  set t₁ : T := g₁ * t * g₁⁻¹
  set t₂ : T := g₂ * t * g₂⁻¹
  set r : T := t₁ * t₂
  have ht₁_ord : orderOf t₁ = 2 := (orderOf_conj_eq g₁ t).trans ht
  have ht₁_sq : t₁ * t₁ = 1 := by
    have h := pow_orderOf_eq_one t₁
    rw [ht₁_ord, sq] at h; exact h
  have ht₂_ord : orderOf t₂ = 2 := (orderOf_conj_eq g₂ t).trans ht
  have ht₂_sq : t₂ * t₂ = 1 := by
    have h := pow_orderOf_eq_one t₂
    rw [ht₂_ord, sq] at h; exact h
  have ht₁_inv : t₁⁻¹ = t₁ := eq_inv_of_mul_eq_one_left ht₁_sq |>.symm
  have ht₂_inv : t₂⁻¹ = t₂ := eq_inv_of_mul_eq_one_left ht₂_sq |>.symm
  have hr_pos : 0 < orderOf r := orderOf_pos r
  obtain ⟨p, hp, hodd, hpdvd⟩ := exists_odd_prime_dvd_of_not_pow_two (orderOf r) hr_pos hnot2
  have : NeZero p := ⟨hp.ne_zero⟩
  let q := orderOf r / p
  have hqp : q * p = orderOf r := Nat.div_mul_cancel hpdvd
  have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd hr_pos hpdvd) hp.pos
  set x : T := r ^ q
  have hx_ord : orderOf x = p := by
    rw [orderOf_pow' r hqpos.ne']
    have hgcd : Nat.gcd (orderOf r) q = q := Nat.gcd_eq_right ⟨p, by rw [← hqp, mul_comm]⟩
    rw [hgcd]
    exact Nat.div_eq_of_eq_mul_right hqpos hqp.symm
  have hx_pow : x ^ p = 1 := by
    have h := pow_orderOf_eq_one x
    rwa [hx_ord] at h
  have ht₁r : t₁ * r * t₁⁻¹ = r⁻¹ := by
    rw [ht₁_inv]
    calc
      t₁ * (t₁ * t₂) * t₁ = (t₁ * t₁) * t₂ * t₁ := by group
      _ = t₂ * t₁ := by rw [ht₁_sq, one_mul]
      _ = t₂⁻¹ * t₁⁻¹ := by rw [ht₁_inv, ht₂_inv]
      _ = (t₁ * t₂)⁻¹ := (mul_inv_rev t₁ t₂).symm
  have ht₁x : t₁ * x * t₁⁻¹ = x⁻¹ := by
    have h := map_pow (MulAut.conj t₁) r q
    simpa [x, MulAut.conj_apply, ht₁r, inv_pow] using h
  have hpow_zmod : ∀ (a b : ZMod p), x ^ (a + b).val = x ^ a.val * x ^ b.val := by
    intro a b
    rw [ZMod.val_add]
    have hdiv : a.val + b.val = (a.val + b.val) % p + p * ((a.val + b.val) / p) :=
      (Nat.mod_add_div _ _).symm
    calc
      x ^ ((a.val + b.val) % p)
          = x ^ ((a.val + b.val) % p) * (x ^ p) ^ ((a.val + b.val) / p) := by
            rw [hx_pow, one_pow, mul_one]
      _ = x ^ ((a.val + b.val) % p + p * ((a.val + b.val) / p)) := by rw [pow_add, pow_mul]
      _ = x ^ (a.val + b.val) := by rw [← hdiv]
      _ = x ^ a.val * x ^ b.val := pow_add x _ _
  have hpow_neg : ∀ a : ZMod p, x ^ (-a).val = (x ^ a.val)⁻¹ := by
    intro a
    apply eq_inv_of_mul_eq_one_left
    rw [← hpow_zmod, neg_add_cancel, ZMod.val_zero, pow_zero]
  have hpow_sub : ∀ a b : ZMod p, x ^ (b - a).val = (x ^ a.val)⁻¹ * x ^ b.val := by
    intro a b
    rw [sub_eq_neg_add, hpow_zmod, hpow_neg]
  have ht₁x_pow : ∀ a : ZMod p, x ^ a.val * t₁ = t₁ * (x ^ a.val)⁻¹ := by
    intro a
    have h := map_pow (MulAut.conj t₁) x a.val
    simp only [MulAut.conj_apply, ht₁x, inv_pow] at h
    calc
      x ^ a.val * t₁ = t₁ * (t₁ * x ^ a.val * t₁⁻¹) := by
        rw [ht₁_inv]
        calc
          x ^ a.val * t₁ = (t₁ * t₁) * x ^ a.val * t₁ := by rw [ht₁_sq, one_mul]
          _ = t₁ * (t₁ * x ^ a.val * t₁) := by group
      _ = t₁ * (x ^ a.val)⁻¹ := by rw [h]
  let φ : DihedralGroup p →* T :=
    { toFun := fun d => match d with
        | DihedralGroup.r i => x ^ i.val
        | DihedralGroup.sr i => t₁ * x ^ i.val
      map_one' := by
        change x ^ (0 : ZMod p).val = 1
        simp
      map_mul' := fun d₁ d₂ => by
        cases d₁ with
        | r i =>
          cases d₂ with
          | r j =>
            change x ^ (i + j).val = x ^ i.val * x ^ j.val
            exact hpow_zmod i j
          | sr j =>
            change t₁ * x ^ (j - i).val = x ^ i.val * (t₁ * x ^ j.val)
            rw [hpow_sub, ← mul_assoc, ← ht₁x_pow i, mul_assoc]
        | sr i =>
          cases d₂ with
          | r j =>
            change t₁ * x ^ (i + j).val = (t₁ * x ^ i.val) * x ^ j.val
            rw [hpow_zmod, ← mul_assoc]
          | sr j =>
            change x ^ (j - i).val = (t₁ * x ^ i.val) * (t₁ * x ^ j.val)
            rw [hpow_sub]
            calc
              (x ^ i.val)⁻¹ * x ^ j.val = (t₁ * t₁) * (x ^ i.val)⁻¹ * x ^ j.val := by
                rw [ht₁_sq, one_mul]
              _ = t₁ * (t₁ * (x ^ i.val)⁻¹) * x ^ j.val := by group
              _ = t₁ * (x ^ i.val * t₁) * x ^ j.val := by rw [← ht₁x_pow i]
              _ = (t₁ * x ^ i.val) * (t₁ * x ^ j.val) := by group }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one']
    intro d
    constructor
    · intro hd
      cases d with
      | r i =>
        change x ^ i.val = 1 at hd
        have hdvd : orderOf x ∣ i.val := orderOf_dvd_of_pow_eq_one hd
        rw [hx_ord] at hdvd
        have hi0 : i.val = 0 := by
          rcases Nat.eq_zero_or_pos i.val with h0 | hpos
          · exact h0
          · have hle := Nat.le_of_dvd hpos hdvd
            have hlt := i.val_lt
            omega
        have hi : i = 0 := (ZMod.val_eq_zero i).mp hi0
        rw [hi, DihedralGroup.r_zero]
      | sr i =>
        exfalso
        change t₁ * x ^ i.val = 1 at hd
        have ht₁_eq : t₁ = (x ^ i.val)⁻¹ := eq_inv_of_mul_eq_one_left hd
        have ht₁_pow_p : t₁ ^ p = 1 := by
          rw [ht₁_eq, inv_pow, ← pow_mul, mul_comm, pow_mul, hx_pow, one_pow, inv_one]
        have h2dvd_p : 2 ∣ p := by
          rw [← ht₁_ord]
          exact orderOf_dvd_of_pow_eq_one ht₁_pow_p
        exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2dvd_p)
    · intro h; rw [h, map_one]
  exact ⟨p, φ.range, hp, hodd, ⟨MonoidHom.ofInjective hφ_inj⟩⟩

/-- `DihedralGroup p` for a prime `p` is not a simple group. -/
private theorem not_isSimpleGroup_dihedral_prime {p : ℕ} (hp : p.Prime) :
    ¬ IsSimpleGroup (DihedralGroup p) := by
  intro hsimp
  have : NeZero p := ⟨hp.ne_zero⟩
  let R : Subgroup (DihedralGroup p) :=
    { carrier := {d : DihedralGroup p | ∃ i : ZMod p, d = DihedralGroup.r i}
      one_mem' := ⟨0, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
        exact ⟨i + j, rfl⟩
      inv_mem' := by
        rintro _ ⟨i, rfl⟩
        exact ⟨-i, rfl⟩ }
  have hRnorm : R.Normal := by
    refine ⟨fun d hd g => ?_⟩
    rcases hd with ⟨i, rfl⟩
    cases g with
    | r j =>
      refine ⟨i, ?_⟩
      rw [DihedralGroup.r_mul_r, DihedralGroup.inv_r, DihedralGroup.r_mul_r]
      congr 1
      ring
    | sr j =>
      refine ⟨-i, ?_⟩
      rw [DihedralGroup.sr_mul_r, DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr]
      congr 1
      ring
  rcases hRnorm.eq_bot_or_eq_top with hbot | htop
  · have hmem : DihedralGroup.r (1 : ZMod p) ∈ (⊥ : Subgroup (DihedralGroup p)) :=
      hbot ▸ ⟨1, rfl⟩
    rw [Subgroup.mem_bot, DihedralGroup.one_def] at hmem
    have h10 : (1 : ZMod p) = 0 := DihedralGroup.r.inj hmem
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
    exact one_ne_zero h10
  · have hmem : DihedralGroup.sr (0 : ZMod p) ∈ R := htop.symm ▸ Subgroup.mem_top _
    rcases hmem with ⟨i, hi⟩
    cases hi

/-- Subgroup form: every finite group `G` containing an even-order non-abelian simple
subgroup `T` satisfies `3 ≤ gaussFun G`. -/
theorem even_simple_subgroup_gaussFun_ge_three {G : Type*} [Group G] [Fintype G]
    (T : Subgroup G) [Fintype T] [IsSimpleGroup T]
    (hnonab : ¬ IsMulCommutative T) (heven : Even (Fintype.card T)) :
    (3 : ℚ) ≤ gaussFun G := by
  have hT_ne : T ≠ ⊥ := (Subgroup.nontrivial_iff_ne_bot T).mp inferInstance
  have hT_center : Subgroup.center T = ⊥ := by
    rcases (inferInstance : (Subgroup.center T).Normal).eq_bot_or_eq_top with h | h
    · exact h
    · exfalso
      apply hnonab
      refine ⟨⟨fun a b => ?_⟩⟩
      exact Subgroup.mem_center_iff.mp (h.symm ▸ Subgroup.mem_top b) a
  obtain ⟨p, D_T, hp, hodd, ⟨eD⟩⟩ :=
    exists_dihedral_odd_prime_of_even_nonabelian_simple hnonab heven
  let D : Subgroup G := D_T.map T.subtype
  have eDG : DihedralGroup p ≃* D :=
    eD.trans (Subgroup.equivMapOfInjective D_T T.subtype T.subtype_injective)
  have hD_ne : D ≠ ⊥ := by
    intro hbot
    have hcard : Nat.card (DihedralGroup p) = 1 := by
      rw [Nat.card_congr eDG.toEquiv, hbot]
      exact Subgroup.card_bot
    rw [DihedralGroup.nat_card] at hcard
    have := hp.two_le
    omega
  have hD_center : Subgroup.center D = ⊥ :=
    center_eq_bot_of_mulEquiv eDG (DihedralGroup.center_eq_bot_of_odd_ne_one hodd hp.ne_one)
  have hni : ¬ Nonempty (T ≃* D) := by
    rintro ⟨eTD⟩
    have eSimp : IsSimpleGroup (DihedralGroup p) :=
      (eDG.trans eTD.symm).isSimpleGroup
    exact not_isSimpleGroup_dihedral_prime hp eSimp
  exact three_le_gaussFun_of_two_centerless T D hT_ne hD_ne hT_center hD_center hni

/-- Every finite non-abelian simple group of even order satisfies `3 ≤ gaussFun G`. -/
theorem even_nonabelian_simple_gaussFun_ge_three {G : Type*} [Group G] [Fintype G]
    [IsSimpleGroup G] (hnonab : ¬ IsMulCommutative G) (heven : Even (Fintype.card G)) :
    (3 : ℚ) ≤ gaussFun G := by
  classical
  let eTop : G ≃* (⊤ : Subgroup G) := Subgroup.topEquiv.symm
  have : IsSimpleGroup (⊤ : Subgroup G) := eTop.symm.isSimpleGroup
  have hnonab' : ¬ IsMulCommutative (⊤ : Subgroup G) := fun hc => by
    apply hnonab
    refine ⟨⟨fun a b => ?_⟩⟩
    have := hc.is_comm.comm (eTop a) (eTop b)
    exact eTop.injective (by simpa using this)
  have heven' : Even (Fintype.card (⊤ : Subgroup G)) := by
    rwa [Fintype.card_congr eTop.toEquiv] at heven
  exact even_simple_subgroup_gaussFun_ge_three (⊤ : Subgroup G) hnonab' heven'

end GaussGroupFunction
