import Mathlib
import Target

namespace EngelEight

private def comm (u v : G) [Group G] : G := u⁻¹ * v⁻¹ * u * v

variable {G : Type*} [Group G]

private theorem involution_engel_formula (t y : G) (tInv : t⁻¹ = t) :
    engelWord y t 3 = (comm y t) ^ 4 := by
  let r := comm y t
  have conjugation : t⁻¹ * r * t = r⁻¹ := by
    dsimp [r, comm]
    have square : t * t = 1 := by
      calc
        t * t = t⁻¹ * t := by rw [tInv]
        _ = 1 := inv_mul_cancel t
    calc
      _ = t⁻¹ * y⁻¹ * t⁻¹ * y * (t * t) := by group
      _ = t⁻¹ * y⁻¹ * t * y := by rw [square, mul_one, tInv]
      _ = _ := by group
  have twice : t⁻¹ * (r⁻¹ * r⁻¹) * t = r * r := by
    have step : t⁻¹ * r⁻¹ * t = r := by
      calc
        _ = (t⁻¹ * r * t)⁻¹ := by group
        _ = _ := by rw [conjugation, inv_inv]
    calc
      _ = (t⁻¹ * r⁻¹ * t) * (t⁻¹ * r⁻¹ * t) := by group
      _ = _ := by rw [step]
  have first : engelWord y t 1 = r := by rfl
  have second : engelWord y t 2 = r⁻¹ * r⁻¹ := by
    rw [engelWord, first]
    calc
      _ = r⁻¹ * (t⁻¹ * r * t) := by group
      _ = _ := by rw [conjugation]
  rw [engelWord, second]
  change _ = r ^ 4
  calc
    _ = (r⁻¹ * r⁻¹)⁻¹ * (t⁻¹ * (r⁻¹ * r⁻¹) * t) := by group
    _ = _ := by rw [twice]; group

theorem two_coset_power_and_engel (S : Subgroup G) (t : G) (square : t ^ 2 = 1)
    (cover : ∀ y : G, y ∈ S ∨ ∃ s ∈ S, y = s * t)
    (onS : ∀ s ∈ S, s ^ 8 = 1)
    (minus : ∀ s ∈ S, (s⁻¹ * t * s * t) ^ 4 = 1)
    (plus : ∀ s ∈ S, (s * t * s * t) ^ 4 = 1) :
    (∀ y : G, y ^ 8 = 1) ∧ (∀ y : G, engelWord y t 3 = 1) := by
  have tInv : t⁻¹ = t := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using square)
  constructor
  · intro y
    rcases cover y with hy | ⟨s, hs, rfl⟩
    · exact onS y hy
    · rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, pow_two]
      simpa only [mul_assoc] using plus s hs
  · intro y
    rw [involution_engel_formula _ _ tInv]
    rcases cover y with hy | ⟨s, hs, rfl⟩
    · simpa [comm, tInv] using minus y hy
    · have h : comm (s * t) t = t⁻¹ * comm s t * t := by
        unfold comm
        rw [← tInv]
        group
      rw [h]
      have conjugation := map_pow (MulAut.conj t⁻¹) (comm s t) 4
      change t⁻¹ * (comm s t) ^ 4 * (t⁻¹)⁻¹ = (t⁻¹ * comm s t * (t⁻¹)⁻¹) ^ 4
        at conjugation
      rw [inv_inv] at conjugation
      rw [← conjugation]
      have fixed : (comm s t) ^ 4 = 1 := by simpa [comm, tInv] using minus s hs
      rw [fixed, mul_one, inv_mul_cancel]

theorem simple_subgroup_le_normalClosure (S : Subgroup G) [S.Normal] [IsSimpleGroup S]
    (t : G) (moved : ∃ s ∈ S, t * s * t⁻¹ ≠ s) :
    S ≤ Subgroup.normalClosure ({t} : Set G) := by
  let N := Subgroup.normalClosure ({t} : Set G)
  let normalIntersection : (N.subgroupOf S).Normal := (inferInstance : N.Normal).subgroupOf S
  rcases moved with ⟨s, hs, hmoved⟩
  let c : G := t * s * t⁻¹ * s⁻¹
  have hcS : c ∈ S :=
    S.mul_mem ((inferInstance : S.Normal).conj_mem s hs t) (S.inv_mem hs)
  have htN : t ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton t)
  have hcN : c ∈ N := by
    dsimp [c]
    rw [mul_assoc t s t⁻¹, mul_assoc t]
    exact N.mul_mem htN ((inferInstance : N.Normal).conj_mem t⁻¹ (N.inv_mem htN) s)
  rcases Subgroup.Normal.eq_bot_or_eq_top (N.subgroupOf S) with hbot | htop
  · have hcBot : (⟨c, hcS⟩ : S) ∈ (⊥ : Subgroup S) := hbot ▸ hcN
    have hcOne : c = 1 := congrArg Subtype.val (Subgroup.mem_bot.mp hcBot)
    exact (hmoved (mul_inv_eq_one.mp hcOne)).elim
  · exact Subgroup.subgroupOf_eq_top.mp htop

theorem not_locallyFiniteGroup_of_infinite_fg_subgroup {N : Subgroup G} (S : Subgroup G)
    (hSN : S ≤ N) [Infinite S] [Group.FG S] : ¬locallyFiniteGroup N := by
  intro hLocal
  obtain ⟨A, hA, hAFinite⟩ := Group.fg_iff.mp (inferInstance : Group.FG S)
  let f : S →* N := Subgroup.inclusion hSN
  have hFin : Finite (Subgroup.closure (f '' A)) := hLocal (f '' A) (hAFinite.image f)
  have hMap : (⊤ : Subgroup S).map f = Subgroup.closure (f '' A) := by
    rw [← hA, MonoidHom.map_closure]
  let intoClosure (s : S) : Subgroup.closure (f '' A) :=
    ⟨f s, hMap ▸ Subgroup.mem_map.mpr ⟨s, Subgroup.mem_top s, rfl⟩⟩
  have hInjective : Function.Injective intoClosure := fun a b hab =>
    Subgroup.inclusion_injective hSN (congrArg Subtype.val hab)
  let finiteS : Finite S := Finite.of_injective intoClosure hInjective
  exact not_finite S

theorem simple_two_coset_counterexample (S : Subgroup G) [S.Normal] [IsSimpleGroup S]
    [Infinite S] [Group.FG S] (t : G) (square : t ^ 2 = 1)
    (cover : ∀ y : G, y ∈ S ∨ ∃ s ∈ S, y = s * t)
    (onS : ∀ s ∈ S, s ^ 8 = 1)
    (minus : ∀ s ∈ S, (s⁻¹ * t * s * t) ^ 4 = 1)
    (plus : ∀ s ∈ S, (s * t * s * t) ^ 4 = 1)
    (moved : ∃ s ∈ S, t * s * t⁻¹ ≠ s)
    (witness : ∃ y : G, y ^ 4 ≠ 1) :
    Monoid.exponent G = 8 ∧ (∀ y : G, engelWord y t 3 = 1) ∧ orderOf t = 2 ∧
      ¬locallyFiniteGroup (Subgroup.normalClosure ({t} : Set G)) := by
  obtain ⟨powers, engel⟩ := two_coset_power_and_engel S t square cover onS minus plus
  have hExp : Monoid.exponent G = 8 := by
    have hDiv := Monoid.exponent_dvd_of_forall_pow_eq_one powers
    have hNotDiv : ¬Monoid.exponent G ∣ 4 := by
      obtain ⟨y, hy⟩ := witness
      exact fun h => hy (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp h y)
    generalize Monoid.exponent G = e at *
    have hBound : e ≤ 8 := Nat.le_of_dvd (by decide) hDiv
    interval_cases e <;> first | rfl | contradiction
  have ht : t ≠ 1 := by
    obtain ⟨s, _, hs⟩ := moved
    rintro rfl
    exact hs (by simp)
  exact ⟨hExp, engel, orderOf_eq_prime square ht,
    not_locallyFiniteGroup_of_infinite_fg_subgroup S (simple_subgroup_le_normalClosure S t moved)⟩

private def flip : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

private theorem eq_one_or_flip (g : Multiplicative (ZMod 2)) : g = 1 ∨ g = flip := by
  change g.toAdd = 0 ∨ g.toAdd = 1
  generalize g.toAdd = z
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem flip_ne_one : flip ≠ 1 := by decide

private theorem flip_square : flip * flip = 1 := by decide

private def involutionAction {A : Type*} [Group A] (α : MulAut A) (hα : α * α = 1) :
    Multiplicative (ZMod 2) →* MulAut A where
  toFun g := if g = 1 then 1 else α
  map_one' := by simp
  map_mul' g h := by
    rcases eq_one_or_flip g with rfl | rfl <;> rcases eq_one_or_flip h with rfl | rfl <;>
      simp [flip_ne_one, flip_square, hα]

universe u

/-- A simple group with the two fourth-power laws produces a counterexample
to the frozen local-finiteness conclusion. -/
theorem simple_automorphism_suffices (A : Type u) [Group A] [IsSimpleGroup A] [Infinite A]
    [Group.FG A] (exponentEight : Monoid.exponent A = 8)
    (α : MulAut A) (hα : α * α = 1) (moved : ∃ s, α s ≠ s)
    (minus : ∀ s, (s⁻¹ * α s) ^ 4 = 1) (plus : ∀ s, (s * α s) ^ 4 = 1) :
    ¬wishpool_target_prop.{u} := by
  let φ := involutionAction α hα
  let E := SemidirectProduct A (Multiplicative (ZMod 2)) φ
  let i : A →* E := SemidirectProduct.inl
  let j : Multiplicative (ZMod 2) →* E := SemidirectProduct.inr
  let S := i.range
  let t := j flip
  have iInjective : Function.Injective i := SemidirectProduct.inl_injective
  let S_equiv : A ≃* S := MonoidHom.ofInjective iInjective
  let simpleS : IsSimpleGroup S := S_equiv.symm.isSimpleGroup
  let infiniteS : Infinite S := Infinite.of_injective S_equiv S_equiv.injective
  let fgS : Group.FG S := Group.fg_of_surjective (f := S_equiv.toMonoidHom) S_equiv.surjective
  let normalS : S.Normal := by
    change (SemidirectProduct.inl (φ := φ)).range.Normal
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have square : t ^ 2 = 1 := by
    rw [pow_two, ← map_mul, flip_square, map_one]
  have t_inv : t⁻¹ = t := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using square)
  have conjugate (s : A) : t * i s * t⁻¹ = i (α s) := by
    have hφ : φ flip = α := by
      change (if flip = 1 then (1 : MulAut A) else α) = α
      simp [flip_ne_one]
    simpa only [hφ, map_inv] using (SemidirectProduct.inl_aut (φ := φ) flip s).symm
  have conjugate_involution (a : A) : t * i a * t = i (α a) := by
    simpa only [t_inv] using conjugate a
  have cover (y : E) : y ∈ S ∨ ∃ s ∈ S, y = s * t := by
    have repr : i y.left * j y.right = y := SemidirectProduct.inl_left_mul_inr_right y
    rcases eq_one_or_flip y.right with h | h
    · left
      exact ⟨y.left, by simpa [h] using repr⟩
    · right
      exact ⟨i y.left, ⟨y.left, rfl⟩, by simpa only [h] using repr.symm⟩
  have powers (s : E) (hs : s ∈ S) : s ^ 8 = 1 := by
    rcases hs with ⟨a, rfl⟩
    have h := Monoid.pow_exponent_eq_one a
    rw [exponentEight] at h
    rw [← map_pow, h, map_one]
  have minusLaw (s : E) (hs : s ∈ S) : (s⁻¹ * t * s * t) ^ 4 = 1 := by
    rcases hs with ⟨a, rfl⟩
    rw [show (i a)⁻¹ * t * i a * t = (i a)⁻¹ * (t * i a * t) by group,
      conjugate_involution,
      ← map_inv, ← map_mul, ← map_pow, minus, map_one]
  have plusLaw (s : E) (hs : s ∈ S) : (s * t * s * t) ^ 4 = 1 := by
    rcases hs with ⟨a, rfl⟩
    rw [show i a * t * i a * t = i a * (t * i a * t) by group, conjugate_involution,
      ← map_mul, ← map_pow, plus, map_one]
  have movedE : ∃ s ∈ S, t * s * t⁻¹ ≠ s := by
    obtain ⟨s, hs⟩ := moved
    exact ⟨i s, ⟨s, rfl⟩, fun h => hs (iInjective ((conjugate s).symm.trans h))⟩
  have witness : ∃ y : E, y ^ 4 ≠ 1 := by
    have h : ¬Monoid.exponent A ∣ 4 := exponentEight ▸ (by decide : ¬8 ∣ 4)
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one, not_forall] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨i a, fun h => ha (iInjective (by simpa only [map_pow, map_one] using h))⟩
  obtain ⟨hexp, hengel, horder, hlocal⟩ :=
    simple_two_coset_counterexample S t square cover powers minusLaw plusLaw movedE witness
  intro conclusion
  exact hlocal (conclusion E hexp t hengel horder)

end EngelEight

#print axioms EngelEight.two_coset_power_and_engel

#print axioms EngelEight.simple_two_coset_counterexample

#print axioms EngelEight.simple_automorphism_suffices
