import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
Algebraic companion to *A two-conjugacy-class quotient of H₅ with infinitely
generated Schur multiplier*. The geometric construction and its group
homology are given in the accompanying note. The final theorem takes kernel
coordinates as an explicit input. Checked with Lean 4.33.1 and the Mathlib
revision pinned by formal-conjectures 9097e2f90e66.
-/

namespace Kourovka.LocallyCyclicCover

/-- The conjugacy classes of any two elements lie among the powers of a common element. -/
def PowerDirected (G : Type*) [Group G] : Prop :=
  ∀ x y : G, ∃ a : G, (∃ m : ℤ, IsConj x (a ^ m)) ∧ (∃ n : ℤ, IsConj y (a ^ n))

end Kourovka.LocallyCyclicCover

namespace Kourovka.Higman

/-- If conjugation by `x` doubles powers of `y`, their finite orders satisfy
the usual Higman divisibility relation. -/
theorem orderOf_dvd_two_pow_sub_one {G : Type*} [Group G] {x y : G}
    (h : x * y * x⁻¹ = y ^ 2) :
    orderOf y ∣ 2 ^ orderOf x - 1 := by
  have iter (m : ℕ) : x ^ m * y * (x ^ m)⁻¹ = y ^ 2 ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        x ^ (m + 1) * y * (x ^ (m + 1))⁻¹
            = x * (x ^ m * y * (x ^ m)⁻¹) * x⁻¹ := by
                rw [pow_succ']
                group
        _ = (x * y * x⁻¹) ^ 2 ^ m := by rw [ih, conj_pow]
        _ = y ^ 2 ^ (m + 1) := by rw [h, ← pow_mul, pow_succ']
  have hy : y ^ 2 ^ orderOf x = y := by
    simpa only [pow_orderOf_eq_one, inv_one, one_mul, mul_one] using (iter (orderOf x)).symm
  have hpos : 0 < 2 ^ orderOf x := pow_pos (by decide) _
  apply orderOf_dvd_of_pow_eq_one
  apply mul_right_cancel (b := y)
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ 2 ^ orderOf x from hpos), hy]

/-- Finite order propagates from a Higman generator to its successor. -/
theorem isOfFinOrder_succ {G : Type*} [Group G] {x y : G}
    (h : x * y * x⁻¹ = y ^ 2) (hx : IsOfFinOrder x) : IsOfFinOrder y := by
  by_contra hy
  have hd := orderOf_dvd_two_pow_sub_one h
  rw [orderOf_eq_zero_iff.mpr hy, zero_dvd_iff] at hd
  have hm : 0 < orderOf x := hx.orderOf_pos
  have htwo : 2 ≤ (2 : ℕ) ^ orderOf x := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ orderOf x from hm)
  omega

/-- The successor of a finite-order Higman generator has odd order. -/
theorem odd_orderOf_succ {G : Type*} [Group G] {x y : G}
    (h : x * y * x⁻¹ = y ^ 2) (hx : IsOfFinOrder x) : Odd (orderOf y) := by
  have hodd : Odd (2 ^ orderOf x - 1 : ℕ) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hx.orderOf_pos.ne'
    rw [hm, pow_succ']
    refine ⟨2 ^ m - 1, ?_⟩
    have hpos : 0 < (2 : ℕ) ^ m := pow_pos (by decide) _
    omega
  exact hodd.of_dvd_nat (orderOf_dvd_two_pow_sub_one h)

/-- A prime divisor of the successor's order forces a strictly smaller
prime divisor of the predecessor's finite order. -/
theorem exists_smaller_prime_of_dvd_orderOf_succ {G : Type*} [Group G] {x y : G}
    (h : x * y * x⁻¹ = y ^ 2) (hx : IsOfFinOrder x) {q : ℕ}
    (hq : q.Prime) (hy : q ∣ orderOf y) :
    ∃ p : ℕ, p.Prime ∧ p ∣ orderOf x ∧ p < q := by
  let : Fact q.Prime := ⟨hq⟩
  have hd := hy.trans (orderOf_dvd_two_pow_sub_one h)
  have hz : ((2 ^ orderOf x - 1 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have ha : (2 : ZMod q) ^ orderOf x = 1 := by
    have he := congrArg (fun n : ℕ => (n : ZMod q))
      (Nat.sub_add_cancel (show 1 ≤ 2 ^ orderOf x from pow_pos (by decide : (0 : ℕ) < 2) _))
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, hz, zero_add] using he.symm
  have hnz : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hx.orderOf_pos.ne'] at ha
    exact zero_ne_one ha
  have hnot : orderOf (2 : ZMod q) ≠ 1 := by
    intro ht
    have he := orderOf_eq_one_iff.mp ht
    have hsum : (1 : ZMod q) + 1 = 0 + 1 := by
      calc
        (1 : ZMod q) + 1 = ((1 + 1 : ℕ) : ZMod q) := by simp only [Nat.cast_add, Nat.cast_one]
        _ = 1 := he
        _ = 0 + 1 := (zero_add _).symm
    exact one_ne_zero (add_right_cancel hsum)
  obtain ⟨p, hp, hpord⟩ := Nat.exists_prime_and_dvd hnot
  have hpq := hpord.trans (ZMod.orderOf_dvd_card_sub_one hnz)
  refine ⟨p, hp, hpord.trans (orderOf_dvd_of_pow_eq_one ha), ?_⟩
  have hq2 := hq.two_le
  have hle : p ≤ q - 1 := Nat.le_of_dvd (by omega) hpq
  omega

/-- A positive-period cyclic family satisfying the Higman relations is either
entirely of infinite order or entirely trivial. -/
theorem periodic_marking_dichotomy {G : Type*} [Group G] {n : ℕ} (hn : 0 < n)
    (a : ℕ → G) (hperiod : ∀ i, a (i + n) = a i)
    (hrel : ∀ i, a i * a (i + 1) * (a i)⁻¹ = a (i + 1) ^ 2) :
    (∀ i, ¬ IsOfFinOrder (a i)) ∨ (∀ i, a i = 1) := by
  classical
  by_cases hall : ∀ i, ¬ IsOfFinOrder (a i)
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨i, hi⟩ := hall
  have hforward (k : ℕ) : IsOfFinOrder (a (i + k)) := by
    induction k with
    | zero => simpa using hi
    | succ k ih => exact isOfFinOrder_succ (hrel (i + k)) ih
  have hperiod_mul (j k : ℕ) : a (j + n * k) = a j := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hperiod, ih]
  have hfin (j : ℕ) : IsOfFinOrder (a j) := by
    have hle : i ≤ j + n * i := by
      have hi' := Nat.mul_le_mul_right i (show 1 ≤ n from hn)
      omega
    rw [← hperiod_mul j i, ← Nat.add_sub_of_le hle]
    simpa [Nat.add_comm] using hforward (j + n * i - i)
  intro j
  by_contra hj
  let P (q : ℕ) : Prop := q.Prime ∧ ∃ k, q ∣ orderOf (a k)
  have hex : ∃ q, P q := by
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd
      (fun he => hj (orderOf_eq_one_iff.mp he))
    exact ⟨q, hq, j, hd⟩
  obtain ⟨hq, k, hd⟩ := Nat.find_spec hex
  let b := k + n - 1
  have hb : b + 1 = k + n := by dsimp [b]; omega
  have hd' : Nat.find hex ∣ orderOf (a (b + 1)) := by
    rw [hb, hperiod]
    exact hd
  obtain ⟨p, hp, hd, hlt⟩ := exists_smaller_prime_of_dvd_orderOf_succ (hrel b) (hfin b) hq hd'
  exact (not_lt_of_ge (Nat.find_min' hex (show P p from ⟨hp, b, hd⟩))) hlt

private theorem subsingleton_of_trivial_marking {G : Type*} [Group G] {a : ℕ → G}
    (hgen : Subgroup.closure (Set.range a) = ⊤) (htriv : ∀ i, a i = 1) : Subsingleton G := by
  have htop : (⊤ : Subgroup G) ≤ ⊥ := by
    rw [← hgen, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    simpa using htriv i
  exact ⟨fun x y => by
    have hx := htop (Subgroup.mem_top x)
    have hy := htop (Subgroup.mem_top y)
    exact (Subgroup.mem_bot.mp hx).trans (Subgroup.mem_bot.mp hy).symm⟩

/-- In any nontrivial group generated by a cyclic Higman marking, all marked
generators have infinite order. -/
theorem infinite_order_of_nontrivial_generated_group {G : Type*} [Group G] [Nontrivial G] {n : ℕ}
    (hn : 0 < n) (a : ℕ → G) (hperiod : ∀ i, a (i + n) = a i)
    (hrel : ∀ i, a i * a (i + 1) * (a i)⁻¹ = a (i + 1) ^ 2)
    (hgen : Subgroup.closure (Set.range a) = ⊤) :
    ∀ i, ¬ IsOfFinOrder (a i) :=
  (periodic_marking_dichotomy hn a hperiod hrel).resolve_right
    (fun htriv => not_nontrivial_iff_subsingleton.mpr
      (subsingleton_of_trivial_marking hgen htriv) (inferInstance : Nontrivial G))

/-- A group generated by cyclic Higman relations is trivial if all its
elements have finite order. This includes periodic quotients. -/
theorem subsingleton_of_periodic_group {G : Type*} [Group G] {n : ℕ}
    (hn : 0 < n) (a : ℕ → G) (hperiod : ∀ i, a (i + n) = a i)
    (hrel : ∀ i, a i * a (i + 1) * (a i)⁻¹ = a (i + 1) ^ 2)
    (hgen : Subgroup.closure (Set.range a) = ⊤) (hfin : ∀ x : G, IsOfFinOrder x) :
    Subsingleton G :=
  subsingleton_of_trivial_marking hgen ((periodic_marking_dichotomy hn a hperiod hrel).resolve_left
    (fun h => h 0 (hfin (a 0))))

end Kourovka.Higman

/-! Finite relative conjugacy models over a fixed presented group. -/
namespace Kourovka.RelativeConjugacyModels

/-- One kernel relator per selected element gives a finitely presented quotient
which still surjects onto the original target and realizes its selected
identity/conjugacy relations. -/
theorem finite_relative_model {P C ι : Type*} [Group P] [Group C] [Finite ι]
    [Group.IsFinitelyPresented P] (π : P →* C) (hπ : Function.Surjective π)
    (a : P) (x : ι → P)
    (hcover : ∀ i, π (x i) = 1 ∨ IsConj (π (x i)) (π a)) :
    ∃ (r : ι → P),
      let T := Set.range r
      T.Finite ∧ T ⊆ π.ker ∧
      let N := Subgroup.normalClosure T
      N ≤ π.ker ∧ Group.IsFinitelyPresented (P ⧸ N) ∧
      ∃ f : (P ⧸ N) →* C, Function.Surjective f ∧
        f.comp (QuotientGroup.mk' N) = π ∧
        ∀ i, (π (x i) = 1 → (QuotientGroup.mk' N) (x i) = 1) ∧
          (π (x i) ≠ 1 → IsConj ((QuotientGroup.mk' N) (x i))
            ((QuotientGroup.mk' N) a)) := by
  classical
  let target (i : ι) : P := if π (x i) = 1 then 1 else a
  have witness (i : ι) : ∃ c : P, π (c * x i * c⁻¹) = π (target i) := by
    by_cases hi : π (x i) = 1
    · refine ⟨1, ?_⟩
      simp [target, hi]
    · obtain ⟨c, hc⟩ := isConj_iff.mp ((hcover i).resolve_left hi)
      obtain ⟨d, rfl⟩ := hπ c
      refine ⟨d, ?_⟩
      simpa [target, hi] using hc
  choose c hc using witness
  let rel (i : ι) := (c i * x i * (c i)⁻¹)⁻¹ * target i
  let T := Set.range rel
  let N := Subgroup.normalClosure T
  have hT : T ⊆ π.ker := by
    rintro _ ⟨i, rfl⟩
    change π (rel i) = 1
    dsimp [rel]
    rw [map_mul, map_inv, hc, inv_mul_cancel]
  have hN : N ≤ π.ker := Subgroup.normalClosure_le_normal hT
  refine ⟨rel, Set.finite_range rel, hT, hN, ?_, ?_⟩
  · exact Group.IsFinitelyPresented.quotient N ⟨T, Set.finite_range rel, rfl⟩
  · let f := QuotientGroup.lift N π hN
    refine ⟨f, QuotientGroup.lift_surjective_of_surjective N π hπ hN, ?_, ?_⟩
    · ext p
      rfl
    · intro i
      have hr : rel i ∈ N := Subgroup.subset_normalClosure (Set.mem_range_self i)
      have he := QuotientGroup.eq.mpr hr
      change (QuotientGroup.mk' N) (c i * x i * (c i)⁻¹) =
        (QuotientGroup.mk' N) (target i) at he
      have hconj : IsConj ((QuotientGroup.mk' N) (x i))
          ((QuotientGroup.mk' N) (target i)) := by
        apply isConj_iff.mpr
        exact ⟨(QuotientGroup.mk' N) (c i), by simpa using he⟩
      constructor
      · intro hi
        apply isConj_one_left.mp
        simpa [target, hi] using hconj
      · intro hi
        simpa [target, hi] using hconj

end Kourovka.RelativeConjugacyModels

namespace Kourovka.LocallyCyclicCover

variable {G Q : Type*} [Group G] [Group Q]

/-- If a homomorphism from a power-directed group hits an infinite-order
element, the only preimage of a finite-order element is the identity. -/
theorem eq_one_of_isOfFinOrder_image (h : PowerDirected G) (f : G →* Q)
    {y : G} (hy : ¬ IsOfFinOrder (f y)) (x : G) (hx : IsOfFinOrder (f x)) :
    x = 1 := by
  obtain ⟨a, ⟨m, hm⟩, ⟨n, hn⟩⟩ := h x y
  have hm' : IsConj (f x) (f a ^ m) := by simpa using f.map_isConj hm
  have hn' : IsConj (f y) (f a ^ n) := by simpa using f.map_isConj hn
  have ha : ¬ IsOfFinOrder (f a) := fun ha => hy (hn'.symm.isOfFinOrder ha.zpow)
  obtain ⟨k, hk, heq⟩ := isOfFinOrder_iff_zpow_eq_one.mp (hm'.isOfFinOrder hx)
  have hzero : m * k = 0 := by
    apply injective_zpow_iff_not_isOfFinOrder.mpr ha
    simpa [zpow_mul] using heq
  have hmzero : m = 0 := (mul_eq_zero.mp hzero).resolve_right hk
  exact isConj_one_left.mp (by simpa [hmzero] using hm)

theorem injective_of_infinite_order_image (h : PowerDirected G) (f : G →* Q)
    {y : G} (hy : ¬ IsOfFinOrder (f y)) : Function.Injective f := by
  intro u v huv
  have heq : f (u * v⁻¹) = 1 := by simp [huv]
  have hker := eq_one_of_isOfFinOrder_image h f hy (u * v⁻¹)
    (heq.symm ▸ IsOfFinOrder.one)
  exact mul_inv_eq_one.mp hker

/-- A surjection from a power-directed group onto a group with an infinite-order
element has trivial kernel. -/
theorem injective_of_surjective_of_infinite_order (h : PowerDirected G) (f : G →* Q)
    (hf : Function.Surjective f) (hinf : ∃ q : Q, ¬ IsOfFinOrder q) :
    Function.Injective f := by
  obtain ⟨q, hq⟩ := hinf
  obtain ⟨y, rfl⟩ := hf q
  exact injective_of_infinite_order_image h f hq

/-- Quotienting by a nontrivial normal subgroup leaves a periodic group. -/
theorem isOfFinOrder_quotient_of_ne_bot (h : PowerDirected G) (N : Subgroup G) [N.Normal]
    (hN : N ≠ ⊥) (q : G ⧸ N) : IsOfFinOrder q := by
  by_contra hq
  have hinj := injective_of_surjective_of_infinite_order h (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) ⟨q, hq⟩
  exact hN ((QuotientGroup.ker_mk' N).symm.trans ((QuotientGroup.mk' N).ker_eq_bot hinj))

/-- A nontrivial power-directed group whose nontrivial quotients all contain
an infinite-order element is simple and has no nonidentity torsion. -/
theorem simple_and_torsionFree_of_quotients_contain_infinite_order
    (h : PowerDirected G) (hnt : Nontrivial G)
    (hquot : ∀ (N : Subgroup G) [N.Normal], N ≠ ⊤ →
      ∃ q : G ⧸ N, ¬ IsOfFinOrder q) :
    IsSimpleGroup G ∧ ∀ x : G, IsOfFinOrder x → x = 1 := by
  let : Nontrivial G := hnt
  refine ⟨{ eq_bot_or_eq_top_of_normal := ?_ }, ?_⟩
  · intro N hnormal
    by_cases hN : N = ⊤
    · exact Or.inr hN
    · refine Or.inl (by_contra fun hbot => ?_)
      obtain ⟨q, hq⟩ := hquot N hN
      exact hq (isOfFinOrder_quotient_of_ne_bot h N hbot q)
  · obtain ⟨q, hq⟩ := hquot ⊥ bot_ne_top
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (⊥ : Subgroup G) q
    intro x hx
    exact eq_one_of_isOfFinOrder_image h (QuotientGroup.mk' ⊥) hq x
      ((QuotientGroup.mk' ⊥).isOfFinOrder hx)

end Kourovka.LocallyCyclicCover

/-!
Finite-ball two-class models over the five-generator Higman group.
The existence of the two-class target is an external input (Hull, Theorem 7.9).
-/

namespace Kourovka.HigmanFive

private def rel (i : Fin 5) : FreeGroup (Fin 5) :=
  let x := FreeGroup.of i
  let y := FreeGroup.of (i + 1)
  (x * y * x⁻¹) * (y ^ 2)⁻¹

/-- The cycle of five conjugate-doubling relations. -/
abbrev H5 := PresentedGroup (Set.range rel)

instance : Group.IsFinitelyPresented H5 := by
  have : Finite (Set.range rel) := Set.finite_range _
  infer_instance

def gen (i : Fin 5) : H5 := PresentedGroup.of i

private theorem doubling (i : Fin 5) :
    gen i * gen (i + 1) * (gen i)⁻¹ = gen (i + 1) ^ 2 := by
  have h := PresentedGroup.one_of_mem (Set.mem_range_self i : rel i ∈ Set.range rel)
  simpa [rel, gen, PresentedGroup.of] using (mul_inv_eq_one.mp (by
    simpa only [rel, map_mul, map_inv, map_pow] using h))

/-- A marked generator has infinite order in every nontrivial image. -/
theorem infinite_order_in_image {Q : Type*} [Group Q] [Nontrivial Q]
    (f : H5 →* Q) (hf : Function.Surjective f) (i : Fin 5) :
    ¬ IsOfFinOrder (f (gen i)) := by
  let a (j : ℕ) := f (gen (Fin.ofNat 5 j))
  have period (j : ℕ) : a (j + 5) = a j := by
    apply congrArg (fun k => f (gen k))
    apply Fin.ext
    change (j + 5) % 5 = j % 5
    omega
  have hrel (j : ℕ) : a j * a (j+1) * (a j)⁻¹ = a (j+1) ^ 2 := by
    have succ_eq : Fin.ofNat 5 (j + 1) = Fin.ofNat 5 j + 1 := by
      apply Fin.ext
      change (j + 1) % 5 = (j % 5 + 1) % 5
      omega
    dsimp only [a]
    rw [succ_eq]
    simpa only [map_mul, map_inv, map_pow] using congrArg f (doubling (Fin.ofNat 5 j))
  have hrange : Set.range a = f '' Set.range gen := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨_, ⟨(Fin.ofNat 5 j), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j.val, by simp [a]⟩
  have generates : Subgroup.closure (Set.range a) = ⊤ := by
    rw [hrange, ← MonoidHom.map_closure]
    change Subgroup.map f (Subgroup.closure (Set.range (PresentedGroup.of (rels := Set.range rel)))) = ⊤
    rw [PresentedGroup.closure_range_of, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr hf]
  have h := Higman.infinite_order_of_nontrivial_generated_group (by decide : 0 < 5)
    a period hrel generates i.val
  simpa [a] using h

/-- A power-directed nontrivial quotient of the Higman group is simple and
torsion-free, even when a single global conjugacy generator is not assumed. -/
theorem simple_torsion_free_image {Q : Type*} [Group Q] [Nontrivial Q]
    (f : H5 →* Q) (hf : Function.Surjective f)
    (h : LocallyCyclicCover.PowerDirected Q) :
    IsSimpleGroup Q ∧ ∀ x : Q, IsOfFinOrder x → x = 1 := by
  apply LocallyCyclicCover.simple_and_torsionFree_of_quotients_contain_infinite_order h inferInstance
  intro N normal hproper
  let q := QuotientGroup.mk' N
  have : Nontrivial (Q ⧸ N) := QuotientGroup.nontrivial_iff.mpr hproper
  exact ⟨q (f (gen 0)), infinite_order_in_image (q.comp f)
    ((QuotientGroup.mk'_surjective N).comp hf) 0⟩

/-- Every finite test has a finitely presented intermediate model with the
same distinguished generator. The model still maps onto the chosen target. -/
theorem relative_two_class_models {C ι : Type*} [Group C] [Nontrivial C] [Finite ι]
    (π : H5 →* C) (hπ : Function.Surjective π)
    (hC : ∀ x y : C, x ≠ 1 → y ≠ 1 → IsConj x y) (xs : ι → H5) :
    ∃ r : ι → H5,
      let N := Subgroup.normalClosure (Set.range r)
      Group.IsFinitelyPresented (H5 ⧸ N) ∧
      ∃ f : (H5 ⧸ N) →* C, Function.Surjective f ∧
        f.comp (QuotientGroup.mk' N) = π ∧
        ∀ i, (π (xs i) = 1 → (QuotientGroup.mk' N) (xs i) = 1) ∧
          (π (xs i) ≠ 1 → IsConj ((QuotientGroup.mk' N) (xs i))
            ((QuotientGroup.mk' N) (gen 0))) := by
  have ha : π (gen 0) ≠ 1 := fun h => infinite_order_in_image π hπ 0 (h ▸ IsOfFinOrder.one)
  obtain ⟨r, _, _, _, fp, f, onto, comm, localCover⟩ :=
    RelativeConjugacyModels.finite_relative_model π hπ (gen 0) xs
      (fun i => or_iff_not_imp_left.mpr (fun hx => hC _ _ hx ha))
  exact ⟨r, fp, f, onto, comm, localCover⟩

/-- A surviving kernel element and an element of infinite order in the image
cannot both be conjugate to powers of one element. -/
theorem kernel_pair_obstruction {P C : Type*} [Group P] [Group C] (f : P →* C)
    {k g : P} (hk : k ≠ 1) (hkf : f k = 1) (hg : ¬ IsOfFinOrder (f g)) :
    ∀ a : P, ¬ ((∃ u : ℤ, IsConj k (a ^ u)) ∧ (∃ v : ℤ, IsConj g (a ^ v))) := by
  rintro a ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  have horder : ¬ IsOfFinOrder (f a) := by
    intro ha
    apply hg
    have hc : IsConj (f g) (f a ^ v) := by simpa using f.map_isConj hv
    exact hc.symm.isOfFinOrder ha.zpow
  have hu' : IsConj (1 : C) (f a ^ u) := by simpa [hkf] using f.map_isConj hu
  have he : f a ^ u = f a ^ (0 : ℤ) := by simpa using isConj_one_right.mp hu'
  have hzero := injective_zpow_iff_not_isOfFinOrder.mpr horder he
  exact hk (isConj_one_left.mp (by simpa [hzero] using hu))

/-- Every finitely presented intermediate over an infinitely presented target
has a two-element obstruction. The first generator is one of the two entries,
independently of the distinguished element tested. -/
theorem bad_pair_above_target {P C : Type*} [Group P] [Group C] [Nontrivial C]
    [Group.IsFinitelyPresented P] (q : H5 →* P) (hq : Function.Surjective q)
    (f : P →* C) (hf : Function.Surjective f) (hnfp : ¬ Group.IsFinitelyPresented C) :
    ∃ k : P, k ≠ 1 ∧ f k = 1 ∧ ∀ a : P,
      ¬ ((∃ u : ℤ, IsConj k (a ^ u)) ∧ (∃ v : ℤ, IsConj (q (gen 0)) (a ^ v))) := by
  have hker : f.ker ≠ ⊥ := by
    intro hbot
    have injective := (MonoidHom.ker_eq_bot_iff f).mp hbot
    exact hnfp (Group.IsFinitelyPresented.equiv (MulEquiv.ofBijective f ⟨injective, hf⟩))
  obtain ⟨k, hk⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hker
  have hne : k.val ≠ 1 := fun he => hk (Subtype.ext he)
  exact ⟨k.val, hne, k.property, kernel_pair_obstruction f hne k.property
    (infinite_order_in_image (f.comp q) (hf.comp hq) 0)⟩

/-- With a fixed infinitely presented target, none of its finitely presented
intermediate groups can even satisfy the pairwise common-power condition. -/
theorem no_global_intermediate {P C : Type*} [Group P] [Group C] [Nontrivial C]
    [Group.IsFinitelyPresented P] (q : H5 →* P) (hq : Function.Surjective q)
    (f : P →* C) (hf : Function.Surjective f) (hnfp : ¬ Group.IsFinitelyPresented C) :
    ¬ LocallyCyclicCover.PowerDirected P := by
  intro h
  have injective := LocallyCyclicCover.injective_of_infinite_order_image h f
    (y := q (gen 0)) (infinite_order_in_image (f.comp q) (hf.comp hq) 0)
  exact hnfp (Group.IsFinitelyPresented.equiv (MulEquiv.ofBijective f ⟨injective, hf⟩))

end Kourovka.HigmanFive

namespace Kourovka.RelativeRelatorRank

variable {S P C : Type*} [Group S] [Group P] [Group C]
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Coordinates of kernel elements that do not change under conjugation in
the source. Every quotient of the kernel by its commutator with the source
gives such coordinates after applying an additive homomorphism. -/
def Invariant {N : Subgroup S} [N.Normal] (φ : N →* Multiplicative V) : Prop :=
  ∀ (g : S) (x : N), φ ⟨g * x * g⁻¹, Subgroup.Normal.conj_mem ‹N.Normal› _ x.property _⟩ = φ x

private def preimageSpan (N : Subgroup S) (φ : N →* Multiplicative V)
    (L : Submodule ℚ V) : Subgroup S where
  carrier := {s | ∃ hs : s ∈ N, (φ ⟨s, hs⟩).toAdd ∈ L}
  one_mem' := ⟨N.one_mem, by change (φ 1).toAdd ∈ L; simp⟩
  mul_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, h'⟩
    refine ⟨N.mul_mem hx hy, ?_⟩
    change (φ (⟨x, hx⟩ * ⟨y, hy⟩)).toAdd ∈ L
    simpa only [map_mul, toAdd_mul] using L.add_mem h h'
  inv_mem' := by
    rintro x ⟨hx, h⟩
    refine ⟨N.inv_mem hx, ?_⟩
    change (φ (⟨x, hx⟩ : N)⁻¹).toAdd ∈ L
    simpa only [map_inv, toAdd_inv] using L.neg_mem h

private theorem preimageSpan_normal {N : Subgroup S} [N.Normal] {φ : N →* Multiplicative V}
    (hinv : Invariant φ) (L : Submodule ℚ V) : (preimageSpan N φ L).Normal where
  conj_mem := by
    rintro s ⟨hs, h⟩ g
    exact ⟨_, (hinv g ⟨s, hs⟩) ▸ h⟩

/-- A finite common-power test can force a lower bound on the number of
relative relators of an intermediate quotient. The dimension certificate
is a conjugation-invariant map on the *target* kernel. Relator lengths
and the choice of the common power generator are unrestricted. -/
theorem bound_of_test {q : S →* P} (f : P →* C) (g : S)
    (hinf : ¬ IsOfFinOrder (f (q g))) {k m : ℕ}
    (φ : (f.comp q).ker →* Multiplicative V) (hinv : Invariant φ)
    (xs : Fin k → (f.comp q).ker)
    (hspan : Submodule.span ℚ (Set.range fun i => (φ (xs i)).toAdd) = ⊤)
    (rel : Fin m → (f.comp q).ker)
    (hrel : q.ker = Subgroup.normalClosure (Set.range fun j => (rel j : S)))
    (test : ∃ a : P, (∃ v : ℤ, IsConj (q g) (a ^ v)) ∧
      ∀ i, ∃ u : ℤ, IsConj (q (xs i)) (a ^ u)) :
    Module.finrank ℚ V ≤ m := by
  classical
  obtain ⟨a, hg, hxs⟩ := test
  let L := Submodule.span ℚ (Set.range fun j => (φ (rel j)).toAdd)
  let U := preimageSpan (f.comp q).ker φ L
  have : U.Normal := preimageSpan_normal hinv L
  have hker : q.ker ≤ U := by
    rw [hrel]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j, rfl⟩
    exact ⟨(rel j).property, Submodule.subset_span (Set.mem_range_self j)⟩
  have within : Submodule.span ℚ (Set.range fun i => (φ (xs i)).toAdd) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hx : q (xs i) = 1 := by
      by_contra h
      exact HigmanFive.kernel_pair_obstruction f h (xs i).property hinf a ⟨hxs i, hg⟩
    exact (hker (show (xs i : S) ∈ q.ker from hx)).choose_spec
  rw [hspan, top_le_iff] at within
  simpa using (finrank_le_of_span_eq_top within)

/-- Select a single radius before choosing the intermediate group, its
presentation or its common power generator. A kernel coordinate space of
dimension d forces at least d relative relators in every passing group. -/
theorem exists_radius_for_relator_bound {W : Type*} (eval : W → S) (len : W → ℕ)
    (onto : Function.Surjective eval) (π : S →* C) (g : S) (hg : ¬ IsOfFinOrder (π g))
    (φ : π.ker →* Multiplicative V) (hinv : Invariant φ) {k : ℕ}
    (xs : Fin k → π.ker) (hspan : Submodule.span ℚ (Set.range fun i => (φ (xs i)).toAdd) = ⊤) :
    ∃ R : ℕ, ∀ (P : Type*) [Group P] (q : S →* P) (f : P →* C), f.comp q = π →
      ∀ {m : ℕ} (rel : Fin m → π.ker), q.ker = Subgroup.normalClosure (Set.range fun j => (rel j : S)) →
      (∃ a : P, ∀ w : W, len w ≤ R → ∃ z : ℤ, IsConj (q (eval w)) (a ^ z)) →
      Module.finrank ℚ V ≤ m := by
  classical
  obtain ⟨v, hv⟩ := onto g
  choose w hw using fun i => onto (xs i : S)
  let B := Finset.univ.sup (fun i => len (w i))
  refine ⟨max (len v) B, ?_⟩
  intro P _ q f hπ m rel hrel test
  subst π
  obtain ⟨a, ha⟩ := test
  apply bound_of_test f g hg φ hinv xs hspan rel hrel
  refine ⟨a, hv ▸ ha v (le_max_left _ _), fun i => ?_⟩
  have hlen : len (w i) ≤ B := Finset.le_sup (f := fun j => len (w j)) (Finset.mem_univ i)
  exact hw i ▸ ha (w i) (hlen.trans (le_max_right _ _))

end Kourovka.RelativeRelatorRank
