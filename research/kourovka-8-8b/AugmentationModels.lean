import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Abel

namespace Kourovka.AugmentationModels

variable {X : Type*} [DecidableEq X]

/-- The basis vector of the integral permutation module. -/
def basis (x : X) (y : X) : ℤ := if y = x then 1 else 0

/-- The permutation action on integral coordinate functions. -/
def shift (g : Equiv.Perm X) : (X → ℤ) →+ (X → ℤ) where
  toFun f := fun x => f (g.symm x)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem shift_basis (g : Equiv.Perm X) (x : X) :
    shift g (basis x) = basis (g x) := by
  funext y
  simp [shift, basis, Equiv.symm_apply_eq]

def difference (g : Equiv.Perm X) : (X → ℤ) →+ (X → ℤ) :=
  AddMonoidHom.id _ - shift g

/-- An integral telescoping sum joins two points in one permutation orbit. -/
theorem orbit_difference (g : Equiv.Perm X) (x : X) (n : ℕ) :
    basis x - basis ((g ^ n) x) ∈ (difference g).range := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : basis ((g ^ n) x) - basis (g ((g ^ n) x)) ∈ (difference g).range :=
      ⟨basis ((g ^ n) x), by simp [difference, shift_basis]⟩
    simpa [pow_succ', Equiv.Perm.mul_apply] using (difference g).range.add_mem ih step

/-- The signed sum of matched pairs has an integral potential of coordinate sum zero.
The fixed point permits the adjustment within the same integral permutation module. -/
theorem matched_differences [Fintype X] {I : Type*} [Fintype I]
    (g : Equiv.Perm X) (fixed : X) (hfixed : g fixed = fixed)
    (left right : I → X) (coeff : I → ℤ)
    (reach : ∀ i, ∃ n : ℕ, (g ^ n) (left i) = right i) :
    ∃ b : X → ℤ, (∑ x, b x) = 0 ∧
      difference g b = ∑ i, coeff i • (basis (left i) - basis (right i)) := by
  classical
  have hmem : ∀ i, basis (left i) - basis (right i) ∈ (difference g).range := by
    intro i
    obtain ⟨n, hn⟩ := reach i
    simpa [hn] using orbit_difference g (left i) n
  have total : (∑ i, coeff i • (basis (left i) - basis (right i))) ∈ (difference g).range :=
    (difference g).range.sum_mem (fun i _ => (difference g).range.zsmul_mem (hmem i) (coeff i))
  obtain ⟨b, hb⟩ := total
  let s := ∑ x, b x
  have hs : (∑ x, (s • basis fixed) x) = s := by simp [basis, Pi.smul_apply]
  have hz : difference g (basis fixed) = 0 := by simp [difference, shift_basis, hfixed]
  refine ⟨b - s • basis fixed, ?_, ?_⟩
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hs]
    exact sub_self s
  · rw [map_sub, map_zsmul, hz, zsmul_zero, sub_zero, hb]

/-- Translation by the potential conjugates the pure permutation action to the lifted word. -/
theorem matched_affine_conjugator [Fintype X] {I : Type*} [Fintype I]
    (g : Equiv.Perm X) (fixed : X) (hfixed : g fixed = fixed)
    (left right : I → X) (coeff : I → ℤ)
    (reach : ∀ i, ∃ n : ℕ, (g ^ n) (left i) = right i) :
    ∃ b : X → ℤ, (∑ x, b x) = 0 ∧ ∀ t : X → ℤ,
      (∑ i, coeff i • (basis (left i) - basis (right i))) + shift g t =
        b + shift g (t - b) := by
  obtain ⟨b, hsum, hb⟩ := matched_differences g fixed hfixed left right coeff reach
  refine ⟨b, hsum, fun t => ?_⟩
  rw [← hb, map_sub]
  change (b - shift g b) + shift g t = b + (shift g t - shift g b)
  abel

/-- Differences from a chosen coordinate generate the integral augmentation lattice. -/
theorem augmentation_expansion [Fintype X] (o : X) (f : X → ℤ) (hf : ∑ x, f x = 0) :
    ∑ x, f x • (basis x - basis o) = f := by
  classical
  funext y
  rw [Finset.sum_apply]
  change (∑ x, f x • (basis x y - basis o y)) = f y
  simp only [zsmul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  simp [basis, hf]

/-- Injectivity would require at least as many joint signatures as points. -/
theorem signature_collision {Y : Type*} [Fintype X] [Fintype Y] (signature : X → Y)
    (smaller : Fintype.card Y < Fintype.card X) :
    ∃ x y : X, x ≠ y ∧ signature x = signature y := by
  by_contra! h
  exact (Nat.not_le_of_gt smaller) (Fintype.card_le_of_injective signature
    (fun {x y} he => by by_contra hn; exact h x y hn he))

/-- One pair of lattice coordinates works for the entire finite family of word projections. -/
theorem simultaneous_conjugators [Fintype X] {W : Type*} [Fintype W]
    {I : W → Type*} [∀ w, Fintype (I w)] (g : W → Equiv.Perm X)
    (fixed : W → X) (hfixed : ∀ w, g w (fixed w) = fixed w)
    (prefixPerm : ∀ w, I w → Equiv.Perm X) (sign : ∀ w, I w → ℤ)
    (small : Nat.card ((w : W) → I w → Quotient (Equiv.Perm.SameCycle.setoid (g w))) <
      Nat.card X) :
    ∃ x y : X, x ≠ y ∧ ∀ w, ∃ b : X → ℤ, (∑ z, b z) = 0 ∧ ∀ t : X → ℤ,
      (∑ i, sign w i • (basis (prefixPerm w i x) - basis (prefixPerm w i y))) + shift (g w) t =
        b + shift (g w) (t - b) := by
  classical
  let Y := (w : W) → I w → Quotient (Equiv.Perm.SameCycle.setoid (g w))
  let : Fintype Y := Fintype.ofFinite Y
  let signature : X → Y := fun x w i => Quotient.mk _ (prefixPerm w i x)
  have hcard : Fintype.card Y < Fintype.card X := by
    change Nat.card Y < Nat.card X at small
    simpa only [Nat.card_eq_fintype_card] using small
  obtain ⟨x, y, hxy, hs⟩ := signature_collision signature hcard
  refine ⟨x, y, hxy, fun w => matched_affine_conjugator (g w) (fixed w) (hfixed w)
    (fun i => prefixPerm w i x) (fun i => prefixPerm w i y) (sign w) (fun i => ?_)⟩
  have hcycle : (g w).SameCycle (prefixPerm w i x) (prefixPerm w i y) :=
    Quotient.exact (congrFun (congrFun hs w) i)
  exact hcycle.exists_nat_pow_eq

end Kourovka.AugmentationModels
