import Mathlib.GroupTheory.Exponent
import Mathlib.Algebra.Group.Subgroup.Basic

def engelWord {G : Type*} [Group G] (y x : G) : ℕ → G
  | 0 => y
  | n + 1 => (engelWord y x n)⁻¹ * x⁻¹ * engelWord y x n * x

def locallyFiniteGroup (N : Type*) [Group N] : Prop :=
  ∀ S : Set N, S.Finite → Finite (Subgroup.closure S)

def wishpool_target_prop : Prop :=
  ∀ (G : Type*) [Group G], Monoid.exponent G = 8 →
    ∀ x : G, (∀ y : G, engelWord y x 3 = 1) → orderOf x = 2 →
      locallyFiniteGroup (Subgroup.normalClosure ({x} : Set G))