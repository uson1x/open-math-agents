import OMAReductions.R_Kourovka_8_8_kourovka_8_8b_R1
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Tactic

/-!
For every prescribed radius, construct a finite nonabelian marked model in
which each word through that radius is conjugate to a power of a common
element. A Nielsen substitution and the polynomial trace estimate give
nonzero discriminants for the nonidentity words. A common splitting prime
makes those discriminants nonzero squares. The resulting matrices lie in
conjugates of the cyclic split torus of the finite special linear group.
-/

namespace Kourovka.LocalNielsenWords

abbrev F := FreeGroup Bool
abbrev x : F := FreeGroup.of false
abbrev y : F := FreeGroup.of true

def nielsen : F →* F := FreeGroup.lift fun b => if b then x * y else x * y * x
def inverseNielsen : F →* F :=
  FreeGroup.lift fun b => if b then (y⁻¹ * x)⁻¹ * y else y⁻¹ * x

@[simp] theorem inverseNielsen_nielsen (g : F) : inverseNielsen (nielsen g) = g := by
  suffices inverseNielsen.comp nielsen = MonoidHom.id F by
    exact DFunLike.congr_fun this g
  apply FreeGroup.ext_hom
  intro b
  cases b <;> simp [inverseNielsen, nielsen] <;> group

@[simp] theorem nielsen_inverseNielsen (g : F) : nielsen (inverseNielsen g) = g := by
  suffices nielsen.comp inverseNielsen = MonoidHom.id F by
    exact DFunLike.congr_fun this g
  apply FreeGroup.ext_hom
  intro b
  cases b <;> simp [inverseNielsen, nielsen] <;> group

def iterate : ℕ → F →* F
  | 0 => MonoidHom.id _
  | n + 1 => nielsen.comp (iterate n)

def inverseIterate : ℕ → F →* F
  | 0 => MonoidHom.id _
  | n + 1 => (inverseIterate n).comp inverseNielsen

@[simp] theorem inverseIterate_iterate (n : ℕ) (g : F) :
    inverseIterate n (iterate n g) = g := by
  induction n <;> simp [iterate, inverseIterate, *]

@[simp] theorem iterate_inverseIterate (n : ℕ) (g : F) :
    iterate n (inverseIterate n g) = g := by
  induction n generalizing g <;> simp [iterate, inverseIterate, *]

theorem iterate_surjective (n : ℕ) : Function.Surjective (iterate n) :=
  fun g => ⟨inverseIterate n g, iterate_inverseIterate n g⟩

def eval (w : List (Bool × Bool)) : F :=
  (w.map fun s => if s.2 then FreeGroup.of s.1 else (FreeGroup.of s.1)⁻¹).prod

abbrev ZM := Multiplicative ℤ

/-- The second coordinate is the negative of the exponent sum of y. -/
def coord (b : Bool) : F →* ZM :=
  FreeGroup.lift fun a => Multiplicative.ofAdd (if a = b then if b then -1 else 1 else 0)

def P (g : F) : ℤ := (coord false g).toAdd
def Q (g : F) : ℤ := (coord true g).toAdd

private def linear (a b : ℤ) : F →* ZM where
  toFun g := Multiplicative.ofAdd (a * P g + b * Q g)
  map_one' := by simp [P, Q]
  map_mul' g h := by
    change a * P (g * h) + b * Q (g * h) =
      (Multiplicative.ofAdd (a * P g + b * Q g) *
       Multiplicative.ofAdd (a * P h + b * Q h)).toAdd
    simp only [P, Q, map_mul, toAdd_mul, toAdd_ofAdd]
    ring

private theorem linear_inverse (a b : ℤ) :
    (linear a b).comp inverseNielsen = linear (a + b) (a + 2*b) := by
  apply FreeGroup.ext_hom
  intro i
  cases i <;>
    apply Multiplicative.toAdd.injective <;>
    simp [linear, P, Q, coord, inverseNielsen]; ring

private def weights : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => let (a, b) := weights n; (a + b, a + 2*b)

private theorem P_inverseIterate (n : ℕ) (g : F) :
    P (inverseIterate n g) = (weights n).1 * P g + (weights n).2 * Q g := by
  induction n generalizing g with
  | zero => simp [weights, inverseIterate]
  | succ n ih =>
    change P (inverseIterate n (inverseNielsen g)) = _
    rw [ih]
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun
      (linear_inverse (weights n).1 (weights n).2) g)

private theorem weights_bound (n : ℕ) :
    (n : ℤ) + 1 ≤ (weights (n + 1)).1 ∧
    (n : ℤ) + 1 ≤ (weights (n + 1)).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [Nat.cast_succ, weights]
    rcases ih with ⟨ha, hb⟩
    have hn : 0 ≤ (n : ℤ) := by positivity
    change _ ≤ (weights (n + 1)).1 + (weights (n + 1)).2 ∧
      _ ≤ (weights (n + 1)).1 + 2 * (weights (n + 1)).2
    constructor <;> linarith

private theorem P_eval_bound (w : List (Bool × Bool)) :
    |P (eval w)| ≤ (w.length : ℤ) := by
  induction w with
  | nil => simp [P, eval]
  | cons s w ih =>
    rcases s with ⟨b, sign⟩
    cases b <;> cases sign <;>
      simp [eval, P, coord, toAdd_mul, toAdd_inv, abs_le] at * <;>
      omega

private theorem P_conj {g h : F} (hc : IsConj g h) : P g = P h := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hc
  have he := congrArg (fun z : F => P z) hc
  simp [P] at he ⊢
  omega

/-- Every bounded word whose image is conjugate to a generator power has exponent zero. -/
theorem no_nonzero_generator_power {R : ℕ} (w : List (Bool × Bool)) (hw : w.length ≤ R)
    (i : Bool) (k : ℤ)
    (hc : IsConj (iterate (R + 1) (eval w)) (FreeGroup.of i ^ k)) : k = 0 := by
  have h := P_conj ((inverseIterate (R + 1)).map_isConj hc)
  rw [inverseIterate_iterate, P_inverseIterate] at h
  have hp := P_eval_bound w
  have hw' : (w.length : ℤ) ≤ R := by exact_mod_cast hw
  obtain ⟨ha, hb⟩ := weights_bound R
  by_contra hk
  have hk' : 1 ≤ |k| := by rw [le_abs]; omega
  simp only [P, coord, Bool.false_eq_true, if_false] at hp
  cases i
  · simp [P, Q, coord, toAdd_zpow] at h
    rw [h, abs_mul, abs_of_nonneg (by omega : 0 ≤ (weights (R + 1)).1)] at hp
    nlinarith
  · simp [P, Q, coord, toAdd_zpow] at h
    rw [h, abs_neg, abs_mul, abs_of_nonneg (by omega : 0 ≤ (weights (R + 1)).2)] at hp
    nlinarith

/-- The same iterate takes every nontrivial bounded word outside the conjugates
of both cyclic subgroups generated by the original generators. -/
theorem not_isConj_generator_power {R : ℕ} {w : List (Bool × Bool)}
    (hw : w.length ≤ R) (hne : eval w ≠ 1) (i : Bool) (k : ℤ) :
    ¬ IsConj (iterate (R + 1) (eval w)) (FreeGroup.of i ^ k) := by
  intro hc
  have hk := no_nonzero_generator_power w hw i k hc
  have he := isConj_one_left.mp (by simpa [hk] using hc :
    IsConj (iterate (R + 1) (eval w)) 1)
  apply hne
  simpa using congrArg (inverseIterate (R + 1)) he

end Kourovka.LocalNielsenWords

namespace Kourovka.LocalAlternatingBlocks

private abbrev F := FreeGroup Bool
private abbrev Block := Bool × ℤ

private def eval (l : List Block) : F :=
  (l.map fun p => FreeGroup.of p.1 ^ p.2).prod

private theorem eval_append (l r : List Block) :
    eval (l ++ r) = eval l * eval r := by
  simp [eval, List.prod_append]

private theorem exists_eval (g : F) : ∃ l, eval l = g := by
  induction g using FreeGroup.induction_on with
  | C1 => exact ⟨[], rfl⟩
  | of b => exact ⟨[(b, 1)], by simp [eval]⟩
  | inv_of b _ => exact ⟨[(b, -1)], by simp [eval]⟩
  | mul g h hg hh =>
    obtain ⟨l, rfl⟩ := hg
    obtain ⟨r, rfl⟩ := hh
    exact ⟨l ++ r, eval_append l r⟩

private theorem rotate (u v : List Block) : IsConj (eval (u ++ v)) (eval (v ++ u)) := by
  refine isConj_iff.mpr ⟨(eval u)⁻¹, ?_⟩
  rw [eval_append, eval_append]
  group

private abbrev Minimal (g : F) (l : List Block) :=
  IsConj g (eval l) ∧ ∀ r, IsConj g (eval r) → l.length ≤ r.length

private theorem exists_minimal (g : F) : ∃ l, Minimal g l := by
  classical
  let P (n : ℕ) := ∃ l : List Block, l.length = n ∧ IsConj g (eval l)
  have hp : ∃ n, P n := by
    obtain ⟨l, hl⟩ := exists_eval g
    exact ⟨l.length, l, rfl, hl ▸ IsConj.refl g⟩
  obtain ⟨l, hl, hc⟩ := Nat.find_spec hp
  refine ⟨l, hc, fun r hr => ?_⟩
  rw [hl]
  exact Nat.find_min' hp ⟨r, rfl, hr⟩

private theorem nonzero {g : F} {l : List Block} (hm : Minimal g l) :
    ∀ p ∈ l, p.2 ≠ 0 := by
  intro p hp hz
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hp
  have he : eval (u ++ p :: v) = eval (u ++ v) := by
    simp [eval, List.map_append, List.prod_append, hz]
  have hn := hm.2 (u ++ v) (he ▸ hm.1)
  simp at hn

private def Separated (l : List Block) : Prop :=
  ∀ (u v : List Block) (a c : Block), l = u ++ a :: c :: v → a.1 ≠ c.1

private theorem separated {g : F} {l : List Block} (hm : Minimal g l) :
    Separated l := by
  rintro u v ⟨a, i⟩ ⟨c, j⟩ rfl he
  change a = c at he
  subst c
  have he : eval (u ++ (a, i) :: (a, j) :: v) = eval (u ++ (a, i + j) :: v) := by
    simp [eval, List.map_append, List.prod_append, zpow_add, mul_assoc]
  have hn := hm.2 (u ++ (a, i + j) :: v) (he ▸ hm.1)
  simp at hn

private def encode (b : Bool) (l : List (ℤ × ℤ)) : List Block :=
  l.flatMap fun p => [(b, p.1), (!b, p.2)]

private theorem separated_tail {a : Block} {l : List Block}
    (hs : Separated (a :: l)) : Separated l := by
  intro u v p q he
  exact hs (a :: u) v p q (congrArg (List.cons a) he)

private theorem pack (b : Bool) (l : List Block) (hs : Separated l)
    (hh : ∀ a, l.head? = some a → a.1 = b) :
    (∃ p, l = encode b p) ∨ (∃ p k, l = encode b p ++ [(b, k)]) := by
  match l with
  | [] => exact Or.inl ⟨[], rfl⟩
  | [(a, i)] =>
    have ha := hh (a, i) rfl
    change a = b at ha
    subst a
    exact Or.inr ⟨[], i, rfl⟩
  | (a, i) :: (c, j) :: t =>
    have ha := hh (a, i) rfl
    change a = b at ha
    subst a
    have hc := hs [] t (b, i) (c, j) rfl
    change b ≠ c at hc
    have hcb : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    have ht : ∀ a, t.head? = some a → a.1 = b := by
      intro a he
      cases t with
      | nil => simp at he
      | cons p t =>
        simp only [List.head?_cons, Option.some.injEq] at he
        subst p
        have hn := hs [(b, i)] t (!b, j) a rfl
        change (!b) ≠ a.1 at hn
        cases a with
        | mk c k => cases b <;> cases c <;> simp_all
    rcases pack b t (separated_tail (separated_tail hs)) ht with ⟨p, hp⟩ | ⟨p, k, hp⟩
    · exact Or.inl ⟨(i, j) :: p, by rw [hp]; rfl⟩
    · exact Or.inr ⟨(i, j) :: p, k, by rw [hp]; rfl⟩
termination_by l.length

private theorem no_matching_ends {g : F} {b : Bool} {i j : ℤ} {u : List Block}
    (hm : Minimal g ((b, i) :: (u ++ [(b, j)]))) : False := by
  have hc := hm.1.trans (rotate [(b, i)] (u ++ [(b, j)]))
  have he : eval ((u ++ [(b, j)]) ++ [(b, i)]) = eval (u ++ [(b, j + i)]) := by
    simp [eval, zpow_add]
  have hn := hm.2 (u ++ [(b, j + i)]) (he ▸ hc)
  simp at hn

private theorem exists_oriented_minimal (g : F)
    (h : ∀ (b : Bool) (k : ℤ), ¬ IsConj g (FreeGroup.of b ^ k)) :
    ∃ (i : ℤ) (l : List Block), Minimal g ((false, i) :: l) := by
  obtain ⟨l, hm⟩ := exists_minimal g
  rcases l with _ | ⟨⟨b, i⟩, l⟩
  · exact False.elim (h false 0 (by simpa [eval] using hm.1))
  rcases l with _ | ⟨⟨c, j⟩, l⟩
  · exact False.elim (h b i (by simpa [eval] using hm.1))
  cases b
  · exact ⟨i, (c, j) :: l, hm⟩
  · have hc := separated hm [] l (true, i) (c, j) rfl
    change true ≠ c at hc
    cases c
    · refine ⟨j, l ++ [(true, i)], hm.1.trans (rotate [(true, i)] ((false, j) :: l)), ?_⟩
      intro r hr
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hm.2 r hr
    · exact (hc rfl).elim

private theorem eval_encode (b : Bool) (l : List (ℤ × ℤ)) :
    eval (encode b l) =
      (l.map fun p => (FreeGroup.of b : F) ^ p.1 * FreeGroup.of (!b) ^ p.2).prod := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change eval (([(b, p.1), (!b, p.2)]) ++ encode b l) = _
    rw [eval_append, ih]
    simp [eval]

/-- A conjugacy class in the free group on two generators, unless represented by
a power of a generator, has a nonempty alternating representative. -/
theorem exists_alternating (g : FreeGroup Bool)
    (h : ∀ (b : Bool) (k : ℤ), ¬ IsConj g (FreeGroup.of b ^ k)) :
    ∃ l : List (ℤ × ℤ), l ≠ [] ∧ (∀ p ∈ l, p.1 ≠ 0 ∧ p.2 ≠ 0) ∧
      IsConj g ((l.map (fun p =>
        (FreeGroup.of false : FreeGroup Bool) ^ p.1 * FreeGroup.of true ^ p.2)).prod) := by
  obtain ⟨i, l, hm⟩ := exists_oriented_minimal g h
  rcases pack false ((false, i) :: l) (separated hm) (by simp_all) with
    ⟨p, hp⟩ | ⟨p, k, hp⟩
  · refine ⟨p, ?_, ?_, ?_⟩
    · rintro rfl
      simp [encode] at hp
    · intro q hq
      have hn := nonzero hm
      rw [hp, encode] at hn
      exact ⟨hn (false, q.1) (List.mem_flatMap.mpr ⟨q, hq, by simp⟩),
        hn (true, q.2) (List.mem_flatMap.mpr ⟨q, hq, by simp⟩)⟩
    · simpa [hp, eval_encode] using hm.1
  · cases p with
    | nil =>
      simp [encode] at hp
      exact (h false k (by simpa [hp, eval] using hm.1)).elim
    | cons q p =>
      have hm' : Minimal g ((false, q.1) :: (((true, q.2) :: encode false p) ++ [(false, k)])) := by
        rw [hp] at hm
        exact hm
      exact (no_matching_ends hm').elim

end Kourovka.LocalAlternatingBlocks

namespace Kourovka.LocalSLGeneration
open Matrix
open scoped MatrixGroups

variable {K : Type*} [CommRing K]

def upper (t : K) : SL(2,K) := ⟨!![1,t;0,1], by simp [Matrix.det_fin_two]⟩
def lower (t : K) : SL(2,K) := ⟨!![1,0;t,1], by simp [Matrix.det_fin_two]⟩

theorem upper_add (a b : K) : upper (a + b) = upper a * upper b := by
  apply Subtype.ext
  change !![1,a+b;0,1] = (!![1,a;0,1] : Matrix (Fin 2) (Fin 2) K) * !![1,b;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem lower_add (a b : K) : lower (a + b) = lower a * lower b := by
  apply Subtype.ext
  change !![1,0;a+b,1] = (!![1,0;a,1] : Matrix (Fin 2) (Fin 2) K) * !![1,0;b,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem upper_nsmul (a : K) (n : ℕ) : upper (n • a) = upper a ^ n := by
  induction n with
  | zero =>
    simp only [zero_smul, pow_zero]
    apply Subtype.ext
    change !![1,0;0,1] = (1 : Matrix (Fin 2) (Fin 2) K)
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih => rw [succ_nsmul, upper_add, ih, pow_succ]

theorem lower_nsmul (a : K) (n : ℕ) : lower (n • a) = lower a ^ n := by
  induction n with
  | zero =>
    simp only [zero_smul, pow_zero]
    apply Subtype.ext
    change !![1,0;0,1] = (1 : Matrix (Fin 2) (Fin 2) K)
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih => rw [succ_nsmul, lower_add, ih, pow_succ]

theorem upper_lower_ne [IsDomain K] (t : K) (ht : t ≠ 0) : upper t * lower t ≠ lower t * upper t := by
  intro h
  have h' := congrArg (fun x : SL(2,K) => (x : Matrix (Fin 2) (Fin 2) K) 0 0) h
  change (!![1,t;0,1] * !![1,0;t,1] : Matrix (Fin 2) (Fin 2) K) 0 0 =
    (!![1,0;t,1] * !![1,t;0,1] : Matrix (Fin 2) (Fin 2) K) 0 0 at h'
  simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm] at h'
  exact ht h'


section Generation
variable {F : Type*} [Field F]

theorem subgroup_eq_top_of_unipotents (H : Subgroup SL(2,F))
    (hu : ∀ x, upper x ∈ H) (hl : ∀ x, lower x ∈ H) : H = ⊤ := by
  apply top_unique
  intro g hg
  have key : ∀ g : SL(2,F), (g : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 → g ∈ H := by
    intro g ha
    let a := (g : Matrix (Fin 2) (Fin 2) F) 0 0
    let b := (g : Matrix (Fin 2) (Fin 2) F) 0 1
    let c := (g : Matrix (Fin 2) (Fin 2) F) 1 0
    let d := (g : Matrix (Fin 2) (Fin 2) F) 1 1
    have hd : a*d-b*c=1 := by
      have hg := g.property
      change Matrix.det (g : Matrix (Fin 2) (Fin 2) F) = 1 at hg
      rw [Matrix.det_fin_two] at hg
      exact hg
    have ha' : a ≠ 0 := ha
    have heq : g = lower (c/a) * upper (a-1) * lower 1 *
        upper (a⁻¹-1) * lower (-a) * upper (b/a) := by
      apply Subtype.ext
      change (g : Matrix (Fin 2) (Fin 2) F) =
        !![1,0;c/a,1] * !![1,a-1;0,1] * !![1,0;1,1] *
        !![1,a⁻¹-1;0,1] * !![1,0;-a,1] * !![1,b/a;0,1]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | change a = _ | change b = _ | change c = _ | change d = _
      all_goals
        field_simp [ha']
        ring_nf <;> linear_combination a * hd
    rw [heq]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem
      (hl _) (hu _)) (hl _)) (hu _)) (hl _)) (hu _)
  by_cases ha : (g : Matrix (Fin 2) (Fin 2) F) 0 0 = 0
  · have hc : (g : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0 := by
      intro hc
      have hg := g.property
      change Matrix.det (g : Matrix (Fin 2) (Fin 2) F) = 1 at hg
      rw [Matrix.det_fin_two, ha, hc] at hg
      simp at hg
    have hg : upper 1 * g ∈ H := by
      apply key
      change ((!![1,1;0,1] : Matrix (Fin 2) (Fin 2) F) * (g : Matrix (Fin 2) (Fin 2) F)) 0 0 ≠ 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, ha] using hc
    have := H.mul_mem (H.inv_mem (hu 1)) hg
    simpa using this
  · exact key g ha
end Generation

section ZMod
variable {p : ℕ} [Fact p.Prime]

theorem upper_mem_of_generator (H : Subgroup SL(2, ZMod p)) (t : ZMod p)
    (ht : t ≠ 0) (h : upper t ∈ H) (x : ZMod p) : upper x ∈ H := by
  have hx : ((x / t).val : ZMod p) * t = x := by
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ ht]
  have hm := H.pow_mem h (x / t).val
  rw [← upper_nsmul] at hm
  simpa [nsmul_eq_mul, div_mul_cancel₀ _ ht] using hm

theorem lower_mem_of_generator (H : Subgroup SL(2, ZMod p)) (t : ZMod p)
    (ht : t ≠ 0) (h : lower t ∈ H) (x : ZMod p) : lower x ∈ H := by
  have hx : ((x / t).val : ZMod p) * t = x := by
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ ht]
  have hm := H.pow_mem h (x / t).val
  rw [← lower_nsmul] at hm
  simpa [nsmul_eq_mul, div_mul_cancel₀ _ ht] using hm
theorem generated_by_upper_lower (t : ZMod p) (ht : t ≠ 0) :
    Subgroup.closure {upper t, lower t} = ⊤ := by
  apply subgroup_eq_top_of_unipotents
  · intro x
    apply upper_mem_of_generator _ t ht
    exact Subgroup.subset_closure (by simp)
  · intro x
    apply lower_mem_of_generator _ t ht
    exact Subgroup.subset_closure (by simp)
end ZMod

end Kourovka.LocalSLGeneration

namespace Kourovka.Schottky

open Polynomial
open scoped MatrixGroups
open Kourovka.LocalSLGeneration (upper lower upper_add lower_add)

private def coeffMatrix (A : Matrix (Fin 2) (Fin 2) ℤ[X]) (d : ℕ) :
    Matrix (Fin 2) (Fin 2) ℤ := fun i j => (A i j).coeff d

private theorem matrix_coeff_mul {A B : Matrix (Fin 2) (Fin 2) ℤ[X]} {d e : ℕ}
    (hA : ∀ i j, (A i j).natDegree ≤ d) (hB : ∀ i j, (B i j).natDegree ≤ e) :
    coeffMatrix (A * B) (d + e) = coeffMatrix A d * coeffMatrix B e := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [coeffMatrix, Matrix.mul_apply, Fin.sum_univ_two, coeff_add]
  rw [coeff_mul_add_eq_of_natDegree_le (hA i 0) (hB 0 j),
    coeff_mul_add_eq_of_natDegree_le (hA i 1) (hB 1 j)]

private theorem matrix_degree_mul {A B : Matrix (Fin 2) (Fin 2) ℤ[X]} {d e : ℕ}
    (hA : ∀ i j, (A i j).natDegree ≤ d) (hB : ∀ i j, (B i j).natDegree ≤ e) :
    ∀ i j, ((A * B) i j).natDegree ≤ d + e := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact natDegree_add_le_of_degree_le
    (natDegree_mul_le.trans (Nat.add_le_add (hA i 0) (hB 0 j)))
    (natDegree_mul_le.trans (Nat.add_le_add (hA i 1) (hB 1 j)))

private noncomputable def block (ij : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  !![1 + C (ij.1 * ij.2) * X ^ 2, C ij.1 * X;
      C ij.2 * X, 1]

private theorem block_degree (ij : ℤ × ℤ) : ∀ i j, (block ij i j).natDegree ≤ 2 := by
  intro i j
  fin_cases i <;> fin_cases j
  · change (1 + C (ij.1 * ij.2) * X ^ 2).natDegree ≤ 2
    exact natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 2))
  · change (C ij.1 * X).natDegree ≤ 2
    exact (natDegree_C_mul_le _ _).trans (by simp)
  · change (C ij.2 * X).natDegree ≤ 2
    exact (natDegree_C_mul_le _ _).trans (by simp)
  · change (1 : ℤ[X]).natDegree ≤ 2
    simp

private def corner (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![a, 0; 0, 0]

private theorem block_coeff (ij : ℤ × ℤ) :
    coeffMatrix (block ij) 2 = corner (ij.1 * ij.2) := by
  ext i j
  fin_cases i <;> fin_cases j
  · change (1 + C (ij.1 * ij.2) * X ^ 2).coeff 2 = ij.1 * ij.2
    rw [coeff_add, coeff_one, if_neg (by decide), coeff_C_mul, coeff_X_pow_self, mul_one, zero_add]
  · change (C ij.1 * X).coeff 2 = 0
    rw [coeff_C_mul, coeff_X, if_neg (by decide), mul_zero]
  · change (C ij.2 * X).coeff 2 = 0
    rw [coeff_C_mul, coeff_X, if_neg (by decide), mul_zero]
  · change (1 : ℤ[X]).coeff 2 = 0
    rw [coeff_one, if_neg (by decide)]

private theorem corner_mul (a b : ℤ) : corner a * corner b = corner (a * b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corner, Matrix.mul_apply, Fin.sum_univ_two]

private theorem blocks_degree (l : List (ℤ × ℤ)) :
    ∀ i j, ((l.map block).prod i j).natDegree ≤ 2 * l.length := by
  induction l with
  | nil =>
    intro i j
    simp only [List.map_nil, List.prod_nil, List.length_nil, Nat.mul_zero, Matrix.one_apply]
    split <;> simp
  | cons ij l ih =>
    simpa only [List.map_cons, List.prod_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
      using matrix_degree_mul (block_degree ij) ih

private theorem blocks_coeff (l : List (ℤ × ℤ)) (hne : l ≠ []) :
    coeffMatrix (l.map block).prod (2 * l.length) =
      corner ((l.map fun ij => ij.1 * ij.2).prod) := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons ij l ih =>
    cases l with
    | nil => simpa using block_coeff ij
    | cons jk l =>
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm (2 * (jk :: l).length) 2]
      simp only [List.map_cons, List.prod_cons]
      have h := matrix_coeff_mul (block_degree ij) (blocks_degree (jk :: l))
      simp only [List.map_cons, List.prod_cons] at h
      rw [h, block_coeff]
      have htail := ih (by simp)
      simp only [List.map_cons, List.prod_cons] at htail
      rw [htail, corner_mul]

/-- The top coefficient of the trace of the product of alternating upper and
lower unipotent blocks is the product of the exponents. -/
theorem alternating_trace_coeff (l : List (ℤ × ℤ)) (hne : l ≠ []) :
    (Matrix.trace (l.map block).prod).coeff (2 * l.length) =
      (l.map fun ij => ij.1 * ij.2).prod := by
  have h := blocks_coeff l hne
  have h₀ := congrFun (congrFun h 0) 0
  have h₁ := congrFun (congrFun h 1) 1
  change ((l.map block).prod 0 0).coeff (2 * l.length) = _ at h₀
  change ((l.map block).prod 1 1).coeff (2 * l.length) = _ at h₁
  simp [Matrix.trace_fin_two, coeff_add, h₀, h₁, corner]

private theorem trace_ne_const (l : List (ℤ × ℤ)) (hne : l ≠ [])
    (hnz : ∀ ij ∈ l, ij.1 ≠ 0 ∧ ij.2 ≠ 0) (z : ℤ) :
    Matrix.trace (l.map block).prod ≠ C z := by
  intro h
  have hw := alternating_trace_coeff l hne
  have hlength : 2 * l.length ≠ 0 := by
    simpa [List.length_eq_zero_iff] using hne
  rw [h, coeff_C_of_ne_zero hlength] at hw
  apply List.prod_ne_zero _ hw.symm
  intro hm
  obtain ⟨ij, hij, hz⟩ := List.mem_map.mp hm
  exact (mul_ne_zero (hnz ij hij).1 (hnz ij hij).2) hz

private noncomputable def discriminantPolynomial (l : List (ℤ × ℤ)) : ℤ[X] :=
  Matrix.trace (l.map block).prod ^ 2 - C 4

private theorem discriminantPolynomial_ne_zero (l : List (ℤ × ℤ)) (hne : l ≠ [])
    (hnz : ∀ ij ∈ l, ij.1 ≠ 0 ∧ ij.2 ≠ 0) :
    discriminantPolynomial l ≠ 0 := by
  let P := Matrix.trace (l.map block).prod
  have factor : discriminantPolynomial l = (P - C 2) * (P - C (-2)) := by
    change P ^ 2 - C 4 = (P - C 2) * (P - C (-2))
    simp
    ring
  rw [factor]
  exact mul_ne_zero (sub_ne_zero.mpr (trace_ne_const l hne hnz 2))
    (sub_ne_zero.mpr (trace_ne_const l hne hnz (-2)))

theorem upper_zpow {K : Type*} [CommRing K] (t : K) (z : ℤ) :
    upper t ^ z = upper (z * t) := by
  let f : Multiplicative K →* SL(2,K) :=
    { toFun := fun t => upper t.toAdd
      map_one' := by
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [upper]
      map_mul' := fun t u => upper_add t.toAdd u.toAdd }
  change f (Multiplicative.ofAdd t) ^ z = f (Multiplicative.ofAdd (z * t))
  rw [← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul]

theorem lower_zpow {K : Type*} [CommRing K] (t : K) (z : ℤ) :
    lower t ^ z = lower (z * t) := by
  let f : Multiplicative K →* SL(2,K) :=
    { toFun := fun t => lower t.toAdd
      map_one' := by
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [lower]
      map_mul' := fun t u => lower_add t.toAdd u.toAdd }
  change f (Multiplicative.ofAdd t) ^ z = f (Multiplicative.ofAdd (z * t))
  rw [← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul]

private theorem eval_block (t : ℤ) (ij : ℤ × ℤ) :
    (evalRingHom t).mapMatrix (block ij) =
      ((upper t ^ ij.1 * lower t ^ ij.2 : SL(2,ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [upper_zpow, lower_zpow]
  change (evalRingHom t).mapMatrix (block ij) =
    (!![1, ij.1 * t; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; ij.2 * t, 1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RingHom.mapMatrix_apply, block, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem eval_discriminantPolynomial (t : ℤ) (l : List (ℤ × ℤ)) :
    (discriminantPolynomial l).eval t =
      Matrix.trace (((l.map fun ij => upper t ^ ij.1 * lower t ^ ij.2).prod :
        SL(2,ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 - 4 := by
  let traceMap : SL(2,ℤ) →* Matrix (Fin 2) (Fin 2) ℤ :=
    { toFun := fun A => A.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hmap : (evalRingHom t).mapMatrix (l.map block).prod =
      traceMap (l.map fun ij => upper t ^ ij.1 * lower t ^ ij.2).prod := by
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    congr 1
    have h : ((evalRingHom t).mapMatrix (m := Fin 2) ∘ block) =
        (traceMap ∘ fun ij => upper t ^ ij.1 * lower t ^ ij.2) :=
      funext fun ij => eval_block t ij
    rw [h]
  simp only [discriminantPolynomial, eval_sub, eval_pow, eval_C]
  congr 2
  exact ((AddMonoidHom.map_trace (evalRingHom t) _).trans (congrArg Matrix.trace hmap))

/-- A single nonzero integer specialization avoids trace discriminant zero for an
arbitrary finite family of nonempty alternating products with nonzero exponents. -/
theorem finite_alternating_trace_specialization {ι : Type*} [Finite ι]
    (l : ι → List (ℤ × ℤ)) (hne : ∀ i, l i ≠ [])
    (hnz : ∀ i, ∀ ij ∈ l i, ij.1 ≠ 0 ∧ ij.2 ≠ 0) :
    ∃ t : ℤ, t ≠ 0 ∧ ∀ i,
      Matrix.trace (((((l i).map fun ij => upper t ^ ij.1 * lower t ^ ij.2).prod) :
        SL(2,ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 - 4 ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  let P : ℤ[X] := X * ∏ i, discriminantPolynomial (l i)
  have hP : P ≠ 0 := by
    apply mul_ne_zero X_ne_zero
    exact Finset.prod_ne_zero_iff.mpr fun i _ => discriminantPolynomial_ne_zero _ (hne i) (hnz i)
  obtain ⟨t, ht⟩ : ∃ t : ℤ, P.eval t ≠ 0 := by
    by_contra! h
    apply hP
    apply eq_zero_of_infinite_isRoot
    have hset : {x : ℤ | P.IsRoot x} = Set.univ := Set.eq_univ_of_forall h
    rw [hset]
    exact Set.infinite_univ
  have hp : t * ∏ i, (discriminantPolynomial (l i)).eval t ≠ 0 := by
    simpa [P, eval_prod] using ht
  refine ⟨t, fun h => hp (by simp [h]), fun i => ?_⟩
  rw [← eval_discriminantPolynomial]
  intro hi
  exact hp (by rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero])

/-- The representation of the free group sending its two generators to the
upper and lower unipotents with parameter t. -/
def rho {K : Type*} [CommRing K] (t : K) : FreeGroup Bool →* SL(2,K) :=
  FreeGroup.lift fun b => if b then lower t else upper t

/-- The discriminant of the characteristic polynomial of a determinant-one
two-by-two matrix. -/
def discr {K : Type*} [CommRing K] (A : SL(2,K)) : K :=
  Matrix.trace (A : Matrix (Fin 2) (Fin 2) K) ^ 2 - 4

theorem discr_eq_of_isConj {K : Type*} [CommRing K] {A B : SL(2,K)}
    (hc : IsConj A B) : discr A = discr B := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hc
  have h : (c⁻¹ : SL(2,K)).val * c.val = 1 := congrArg Subtype.val (inv_mul_cancel c)
  unfold discr
  change Matrix.trace A.val ^ 2 - 4 = Matrix.trace ((c.val * A.val) * (c⁻¹).val) ^ 2 - 4
  rw [Matrix.trace_mul_comm (c.val * A.val) (c⁻¹).val, ← mul_assoc, h, one_mul]

private theorem eval_mk (w : List (Bool × Bool)) :
    LocalNielsenWords.eval w = FreeGroup.mk w := by
  have hw := FreeGroup.lift_of_apply (FreeGroup.mk w)
  simpa only [FreeGroup.lift_mk, LocalNielsenWords.eval, Bool.cond_eq_ite] using hw

/-- One integer parameter gives nonzero discriminants for every nontrivial
word of length at most R after the Nielsen substitution. -/
theorem bounded_word_trace_specialization (R : ℕ) :
    ∃ t : ℤ, t ≠ 0 ∧ ∀ w : List (Bool × Bool), w.length ≤ R → FreeGroup.mk w ≠ 1 →
      discr (rho t (LocalNielsenWords.iterate (R + 1) (FreeGroup.mk w))) ≠ 0 := by
  classical
  let W := {w : List (Bool × Bool) // w.length ≤ R ∧ FreeGroup.mk w ≠ 1}
  have : Finite W := by
    let index : W → Σ n : Fin (R + 1), (Fin n.val → Bool × Bool) :=
      fun w => ⟨⟨w.val.length, Nat.lt_succ_of_le w.property.1⟩, w.val.get⟩
    apply Finite.of_injective index
    intro u v huv
    apply Subtype.ext
    have h := congrArg (fun t : Σ n : Fin (R + 1), (Fin n.val → Bool × Bool) => List.ofFn t.2) huv
    simpa [index] using h
  have hex (w : W) : ∃ l : List (ℤ × ℤ), l ≠ [] ∧
      (∀ ij ∈ l, ij.1 ≠ 0 ∧ ij.2 ≠ 0) ∧
      IsConj (LocalNielsenWords.iterate (R + 1) (FreeGroup.mk w.val))
        ((l.map fun ij => (FreeGroup.of false : FreeGroup Bool) ^ ij.1 *
          FreeGroup.of true ^ ij.2).prod) := by
    apply LocalAlternatingBlocks.exists_alternating
    simpa only [eval_mk] using
      (LocalNielsenWords.not_isConj_generator_power w.property.1
        (by simpa only [eval_mk] using w.property.2))
  choose l hl hnz hc using hex
  obtain ⟨t, ht, hdiscr⟩ := finite_alternating_trace_specialization l hl hnz
  refine ⟨t, ht, fun w hw hne => ?_⟩
  let u : W := ⟨w, hw, hne⟩
  have hconj := (rho t).map_isConj (hc u)
  have hd := discr_eq_of_isConj hconj
  rw [hd]
  simp only [rho, discr, map_list_prod, List.map_map, Function.comp_def,
    map_mul, map_zpow, FreeGroup.lift_apply_of, Bool.false_eq_true, if_false, if_true]
  exact hdiscr u

end Kourovka.Schottky

namespace Kourovka.LocalSplitPrime

/-- Every finite set of nonzero integers consists of nonzero squares modulo
some prime above any prescribed bound. Take the prime congruent to one modulo
eight times the factorial of a common bound for the absolute values. -/
theorem exists_prime_intCast_isSquare (D : Finset ℤ) (hD : ∀ d ∈ D, d ≠ 0) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∀ d ∈ D, (d : ZMod p) ≠ 0 ∧ IsSquare (d : ZMod p) := by
  let L := D.sup Int.natAbs
  obtain ⟨p, hp, hbound, hmod⟩ := Nat.exists_prime_gt_modEq_one
    (k := 8 * L.factorial) (max B (max 2 L))
    (Nat.mul_ne_zero (by decide) (Nat.factorial_ne_zero L))
  let : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := ne_of_gt ((le_max_left 2 L).trans_lt ((le_max_right B _).trans_lt hbound))
  have hL : L < p := (le_max_right 2 L).trans_lt ((le_max_right B _).trans_lt hbound)
  have h8 : p % 8 = 1 :=
    hmod.of_dvd (show 8 ∣ 8 * L.factorial from ⟨L.factorial, rfl⟩)
  have h4 : p % 4 = 1 :=
    hmod.of_dvd ((show 4 ∣ 8 by decide).trans ⟨L.factorial, rfl⟩)
  have prime_square (q : ℕ) (hq : q.Prime) (hqL : q ≤ L) : IsSquare (q : ZMod p) := by
    by_cases hq2 : q = 2
    · subst q
      simpa only [Nat.cast_ofNat] using (ZMod.exists_sq_eq_two_iff h2).2 (Or.inl h8)
    · let : Fact q.Prime := ⟨hq⟩
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 hq2).2
      have hmodq : p ≡ 1 [MOD q] :=
        hmod.of_dvd ((Nat.dvd_factorial hq.pos hqL).trans ⟨8, Nat.mul_comm _ _⟩)
      have hpq : (p : ZMod q) = 1 := by
        simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff p 1 q).2 hmodq
      rw [hpq]
      exact ⟨1, by simp⟩
  have nat_square : ∀ n : ℕ, n ≤ L → IsSquare (n : ZMod p) := by
    apply induction_on_primes
    · intro _
      exact ⟨0, by simp⟩
    · intro _
      exact ⟨1, by simp⟩
    · intro q a hq ih hqa
      by_cases ha : a = 0
      · simp [ha]
      have hqa' : q ≤ q * a := by
        simpa using Nat.mul_le_mul_left q (Nat.one_le_iff_ne_zero.mpr ha)
      have haq : a ≤ q * a := by
        simpa using Nat.mul_le_mul_right a hq.one_lt.le
      rw [Nat.cast_mul]
      exact (prime_square q hq (hqa'.trans hqa)).mul (ih (haq.trans hqa))
  refine ⟨p, (le_max_left B _).trans_lt hbound, hp, fun d hd => ?_⟩
  have habs : d.natAbs ≤ L := Finset.le_sup (f := Int.natAbs) hd
  refine ⟨?_, ?_⟩
  · intro hz
    have hpdiv : (p : ℤ) ∣ d := (CharP.intCast_eq_zero_iff (ZMod p) p d).1 hz
    have hpabs : p ∣ d.natAbs := Int.natCast_dvd.mp hpdiv
    exact (not_le_of_gt (habs.trans_lt hL))
      (Nat.le_of_dvd (Int.natAbs_pos.mpr (hD d hd)) hpabs)
  · have hs := nat_square d.natAbs habs
    obtain h | h := Int.natAbs_eq d
    · rw [h, Int.cast_natCast]
      exact hs
    · have hsneg : IsSquare (-1 : ZMod p) :=
        ZMod.exists_sq_eq_neg_one_iff.2 (by rw [h4]; decide)
      rw [h, Int.cast_neg, Int.cast_natCast, ← neg_one_mul]
      exact hsneg.mul hs

end Kourovka.LocalSplitPrime

/- The split diagonal torus of SL₂ over a finite field is cyclic. -/

namespace Kourovka.LocalMatrixTorus

open Matrix
open scoped MatrixGroups

variable (K : Type*) [Field K]

/-- The determinant-one split diagonal torus, parametrised by units. -/
noncomputable def diagonalTorus : Kˣ →* SL(2, K) where
  toFun u := ⟨Matrix.diagonal ![(u : K), ((u⁻¹ : Kˣ) : K)], by
    rw [Matrix.det_diagonal]
    simp⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  map_mul' u v := by
    apply Subtype.ext
    change Matrix.diagonal ![((u * v : Kˣ) : K), (((u * v : Kˣ)⁻¹ : Kˣ) : K)] =
      Matrix.diagonal ![(u : K), ((u⁻¹ : Kˣ) : K)] *
        Matrix.diagonal ![(v : K), ((v⁻¹ : Kˣ) : K)]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [mul_comm]

/-- A single group element generates all diagonal determinant-one matrices. -/
theorem exists_torus_generator [Finite K] :
    ∃ a : SL(2, K), ∀ x : SL(2, K),
      (∃ u : Kˣ, IsConj x (diagonalTorus K u)) →
        ∃ n : ℤ, IsConj x (a ^ n) := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨diagonalTorus K u, ?_⟩
  intro x ⟨v, hx⟩
  obtain ⟨n, hn⟩ := hu v
  refine ⟨n, ?_⟩
  simpa [← hn] using hx

/-- A nonzero square discriminant of t²−4 yields distinct reciprocal roots. -/
theorem discriminant_roots (t δ : K) (h2 : (2 : K) ≠ 0)
    (hδ : δ ≠ 0) (hsq : δ ^ 2 = t ^ 2 - 4) :
    ∃ x y : K, x + y = t ∧ x * y = 1 ∧ x ≠ y := by
  refine ⟨(t + δ) / 2, (t - δ) / 2, ?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    linear_combination -hsq
  · intro h
    apply hδ
    have h' : (t + δ) = t - δ := (div_left_inj' h2).mp h
    have hz : (2 : K) * δ = 0 := by linear_combination h'
    exact (mul_eq_zero.mp hz).resolve_left h2

/-- An intertwining matrix already in SL₂ gives conjugacy inside SL₂. -/
theorem conjugate_of_intertwiner (A D P : SL(2, K)) (h : A * P = P * D) :
    IsConj A D := by
  apply isConj_iff.mpr
  refine ⟨P⁻¹, ?_⟩
  calc
    P⁻¹ * A * (P⁻¹)⁻¹ = P⁻¹ * (A * P) := by group
    _ = P⁻¹ * (P * D) := by rw [h]
    _ = D := by group

theorem b_case (A : SL(2,K)) (x y : K)
    (hxy : x * y = 1) (hsum : x + y = A 0 0 + A 1 1)
    (hne : x ≠ y) (hb : A 0 1 ≠ 0) :
    ∃ P : SL(2,K), A * P = P * ⟨!![x, 0; 0, y], by simp [Matrix.det_fin_two, hxy]⟩ := by
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  have had : a * d - b * c = 1 := by
    have h := A.property
    rw [Matrix.det_fin_two] at h
    exact h
  have hsum' : x + y = a + d := hsum
  have hx : x*x - (a+d)*x + 1 = 0 := by
    linear_combination x * hsum' - hxy
  have hy : y*y - (a+d)*y + 1 = 0 := by
    linear_combination y * hsum' - hxy
  let t := b * (y - x)
  have ht : t ≠ 0 := mul_ne_zero hb (sub_ne_zero.mpr (Ne.symm hne))
  let Pm : Matrix (Fin 2) (Fin 2) K := !![b, b/t; x-a, (y-a)/t]
  have hdet : Pm.det = 1 := by
    dsimp [Pm]
    rw [Matrix.det_fin_two]
    change b * ((y - a) / t) - (b / t) * (x - a) = 1
    calc
      _ = t / t := by dsimp [t]; ring
      _ = 1 := div_self ht
  let P : SL(2,K) := ⟨Pm, hdet⟩
  refine ⟨P, ?_⟩
  apply Subtype.ext
  change (A : Matrix (Fin 2) (Fin 2) K) * Pm = Pm * !![x, 0; 0, y]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Pm, Matrix.mul_apply, Fin.sum_univ_two]
  · change a * b + b * (x - a) = b * x
    ring
  · change a * (b / t) + b * ((y - a) / t) = b / t * y
    field_simp [ht]
    ring
  · change c * b + d * (x - a) = (x - a) * x
    linear_combination -had - hx
  · change c * (b / t) + d * ((y - a) / t) = (y - a) / t * y
    field_simp [ht]
    linear_combination -had - hy

theorem c_case (A : SL(2,K)) (x y : K)
    (hxy : x * y = 1) (hsum : x + y = A 0 0 + A 1 1)
    (hne : x ≠ y) (hc : A 1 0 ≠ 0) :
    ∃ P : SL(2,K), A * P = P * ⟨!![x, 0; 0, y], by simp [Matrix.det_fin_two, hxy]⟩ := by
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  have had : a * d - b * c = 1 := by
    have h := A.property
    rw [Matrix.det_fin_two] at h
    exact h
  have hsum' : x + y = a + d := hsum
  have hx : x*x - (a+d)*x + 1 = 0 := by
    linear_combination x * hsum' - hxy
  have hy : y*y - (a+d)*y + 1 = 0 := by
    linear_combination y * hsum' - hxy
  let t := c * (x - y)
  have ht : t ≠ 0 := mul_ne_zero hc (sub_ne_zero.mpr hne)
  let Pm : Matrix (Fin 2) (Fin 2) K := !![x-d, (y-d)/t; c, c/t]
  have hdet : Pm.det = 1 := by
    dsimp [Pm]
    rw [Matrix.det_fin_two]
    change (x - d) * (c / t) - ((y - d) / t) * c = 1
    calc
      _ = t / t := by dsimp [t]; ring
      _ = 1 := div_self ht
  let P : SL(2,K) := ⟨Pm, hdet⟩
  refine ⟨P, ?_⟩
  apply Subtype.ext
  change (A : Matrix (Fin 2) (Fin 2) K) * Pm = Pm * !![x, 0; 0, y]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Pm, Matrix.mul_apply, Fin.sum_univ_two]
  · change a * (x - d) + b * c = (x - d) * x
    linear_combination -had - hx
  · change a * ((y - d) / t) + b * (c / t) = ((y - d) / t) * y
    field_simp [ht]
    linear_combination -had - hy
  · change c * (x - d) + d * c = c * x
    ring
  · change c * ((y - d) / t) + d * (c / t) = c / t * y
    field_simp [ht]
    ring

/-- Distinct roots of the characteristic polynomial give an SL₂ conjugator. -/
theorem diagonalize_of_roots (A : SL(2, K)) (x y : K)
    (hxy : x * y = 1) (hsum : x + y = A 0 0 + A 1 1)
    (hne : x ≠ y) : ∃ u : Kˣ, IsConj A (diagonalTorus K u) := by
  classical
  have hx : x ≠ 0 := by
    intro hx
    simp [hx] at hxy
  let u : Kˣ := Units.mk0 x hx
  have hunit : ((u⁻¹ : Kˣ) : K) = y := by
    simpa [u] using (eq_inv_of_mul_eq_one_right hxy).symm
  let D : SL(2,K) := ⟨!![x, 0; 0, y], by simp [Matrix.det_fin_two, hxy]⟩
  have hD : diagonalTorus K u = D := by
    apply Subtype.ext
    change Matrix.diagonal ![(u : K), ((u⁻¹ : Kˣ) : K)] = !![x, 0; 0, y]
    rw [hunit]
    change Matrix.diagonal ![x, y] = !![x, 0; 0, y]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  by_cases hb : A 0 1 ≠ 0
  · obtain ⟨P, hP⟩ := b_case K A x y hxy hsum hne hb
    exact ⟨u, hD ▸ conjugate_of_intertwiner K A D P hP⟩
  by_cases hc : A 1 0 ≠ 0
  · obtain ⟨P, hP⟩ := c_case K A x y hxy hsum hne hc
    exact ⟨u, hD ▸ conjugate_of_intertwiner K A D P hP⟩
  · have hb0 : A 0 1 = 0 := not_ne_iff.mp hb
    have hc0 : A 1 0 = 0 := not_ne_iff.mp hc
    have hdet : A 0 0 * A 1 1 = 1 := by
      have h := A.property
      rw [Matrix.det_fin_two] at h
      simpa [hb0, hc0] using h
    have ha0 : A 0 0 ≠ 0 := by
      intro h
      simp [h] at hdet
    let v : Kˣ := Units.mk0 (A 0 0) ha0
    have hv : ((v⁻¹ : Kˣ) : K) = A 1 1 := by
      simpa [v] using (eq_inv_of_mul_eq_one_right hdet).symm
    refine ⟨v, ?_⟩
    have hA : A = diagonalTorus K v := by
      apply Subtype.ext
      change (A : Matrix (Fin 2) (Fin 2) K) =
        Matrix.diagonal ![(v : K), ((v⁻¹ : Kˣ) : K)]
      rw [hv]
      change (A : Matrix (Fin 2) (Fin 2) K) = Matrix.diagonal ![A 0 0, A 1 1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, hb0, hc0]
    rw [hA]

/-- Over a finite field of characteristic other than two, one fixed torus
 element covers every matrix with nonzero square discriminant. -/
theorem split_discriminant_torus [Finite K] (h2 : (2 : K) ≠ 0) :
    ∃ a : SL(2, K), ∀ A : SL(2, K),
      (∃ δ : K, δ ≠ 0 ∧ δ ^ 2 = (A 0 0 + A 1 1) ^ 2 - 4) →
      ∃ n : ℤ, IsConj A (a ^ n) := by
  obtain ⟨a, ha⟩ := exists_torus_generator K
  refine ⟨a, ?_⟩
  intro A ⟨δ, hδ, hsq⟩
  obtain ⟨x, y, hsum, hxy, hne⟩ := discriminant_roots K (A 0 0 + A 1 1) δ h2 hδ hsq
  exact ha A (diagonalize_of_roots K A x y hxy hsum hne)

/-- The split-discriminant criterion for an odd prime field. -/
theorem odd_prime_split_torus (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ a : SL(2, ZMod p), ∀ A : SL(2, ZMod p),
      (∃ δ : ZMod p, δ ≠ 0 ∧ δ ^ 2 = (A 0 0 + A 1 1) ^ 2 - 4) →
      ∃ n : ℤ, IsConj A (a ^ n) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact (Fact.out : p.Prime).ne_one h1
    · exact hp h2
  exact split_discriminant_torus (ZMod p) h2

end Kourovka.LocalMatrixTorus

/- A finite nonabelian model for each bounded word-conjugacy test. -/

namespace Kourovka.LocalFiniteModels

open scoped MatrixGroups
open Kourovka.Schottky (rho discr)
open Kourovka.LocalSLGeneration (upper lower)
open Kourovka.LocalNielsenWords (iterate)

private def reduce (p : ℕ) : SL(2, ℤ) →* SL(2, ZMod p) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom _)

private theorem discr_reduce (p : ℕ) (A : SL(2, ℤ)) :
    discr (reduce p A) = ((discr A : ℤ) : ZMod p) := by
  simp [discr, reduce, Matrix.trace_fin_two, Matrix.SpecialLinearGroup.map_apply_coe,
    RingHom.mapMatrix_apply]

private theorem reduce_rho (p : ℕ) (t : ℤ) :
    (reduce p).comp (rho t) = rho (t : ZMod p) := by
  apply FreeGroup.ext_hom
  intro b
  cases b <;> apply Subtype.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [reduce, rho, upper, lower, Matrix.SpecialLinearGroup.map,
      RingHom.mapMatrix_apply] <;>
    first | rfl | exact Int.cast_zero | exact Int.cast_one

private theorem bounded_word_primes (R B : ℕ) (f : FreeGroup Bool →* SL(2, ℤ))
    (t : ℤ) (ht : t ≠ 0)
    (separate : ∀ w : List (Bool × Bool), w.length ≤ R → FreeGroup.mk w ≠ 1 →
      discr (f (FreeGroup.mk w)) ≠ 0) :
    ∃ p : ℕ, max 2 B < p ∧ p.Prime ∧ (t : ZMod p) ≠ 0 ∧
      ∀ w : List (Bool × Bool), w.length ≤ R → FreeGroup.mk w ≠ 1 →
        discr (reduce p (f (FreeGroup.mk w))) ≠ 0 ∧
          IsSquare (discr (reduce p (f (FreeGroup.mk w)))) := by
  classical
  let W := {w : List (Bool × Bool) // w.length ≤ R ∧ FreeGroup.mk w ≠ 1}
  have : Finite W := by
    let idx : W → Σ n : Fin (R + 1), (Fin n.val → Bool × Bool) :=
      fun w => ⟨⟨w.val.length, Nat.lt_succ_of_le w.property.1⟩, w.val.get⟩
    apply Finite.of_injective idx
    intro a b h
    apply Subtype.ext
    simpa [idx] using congrArg
      (fun k : Σ n : Fin (R + 1), (Fin n.val → Bool × Bool) => List.ofFn k.2) h
  let δ (w : W) := discr (f (FreeGroup.mk w.val))
  let D := insert t (Set.finite_range δ).toFinset
  have nz : ∀ d ∈ D, d ≠ 0 := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact ht
    · obtain ⟨w, rfl⟩ := (Set.finite_range δ).mem_toFinset.mp hd
      exact separate w.val w.property.1 w.property.2
  obtain ⟨p, hp, prime, good⟩ :=
    LocalSplitPrime.exists_prime_intCast_isSquare D nz (max 2 B)
  refine ⟨p, hp, prime, (good t (Finset.mem_insert_self _ _)).1, ?_⟩
  intro w hw hn
  let u : W := ⟨w, hw, hn⟩
  rw [discr_reduce]
  exact good (δ u) (Finset.mem_insert_of_mem
    ((Set.finite_range δ).mem_toFinset.mpr (Set.mem_range_self u)))

/-- At every radius, arbitrarily large prime fields give a nonabelian local
model. The marked epimorphism also preserves every nonidentity word through
that radius. The distinguished torus element can vary with the field. -/
theorem models_at_arbitrarily_large_primes (R B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧
      ∃ (q : FreeGroup Bool →* SL(2, ZMod p)) (a : SL(2, ZMod p)),
        Function.Surjective q ∧
        (∃ x y : SL(2, ZMod p), x * y ≠ y * x) ∧
        ∀ w : List (Bool × Bool), w.length ≤ R →
          (∃ n : ℤ, IsConj (q (FreeGroup.mk w)) (a ^ n)) ∧
          (FreeGroup.mk w ≠ 1 → q (FreeGroup.mk w) ≠ 1) := by
  classical
  obtain ⟨t, ht, separate⟩ := Schottky.bounded_word_trace_specialization R
  let f := (rho t).comp (iterate (R + 1))
  obtain ⟨p, hbound, prime, ht', split⟩ :=
    bounded_word_primes R B f t ht separate
  let : Fact p.Prime := ⟨prime⟩
  let q := (rho (t : ZMod p)).comp (iterate (R + 1))
  have compatibility (v : FreeGroup Bool) : reduce p (f v) = q v :=
    DFunLike.congr_fun (reduce_rho p t) (iterate (R + 1) v)
  have hrho : Function.Surjective (rho (t : ZMod p)) := by
    apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr
    have hrange : Set.range (fun b : Bool => if b then lower (t : ZMod p) else upper (t : ZMod p)) =
        {upper (t : ZMod p), lower (t : ZMod p)} := by
      ext g
      constructor
      · rintro ⟨b, rfl⟩
        cases b <;> simp
      · rintro (rfl | rfl)
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
    rw [hrange]
    exact LocalSLGeneration.generated_by_upper_lower _ ht'
  have hp2 : p ≠ 2 := by omega
  obtain ⟨a, cover⟩ := LocalMatrixTorus.odd_prime_split_torus p hp2
  refine ⟨p, prime, (le_max_right 2 B).trans_lt hbound, q, a,
    hrho.comp (LocalNielsenWords.iterate_surjective _),
    ⟨upper (t : ZMod p), lower t, LocalSLGeneration.upper_lower_ne _ ht'⟩, ?_⟩
  intro w hw
  by_cases hz : FreeGroup.mk w = 1
  · exact ⟨⟨0, by simp [hz]⟩, fun h => (h hz).elim⟩
  obtain ⟨nonzero, square⟩ := split w hw hz
  rw [compatibility] at nonzero square
  obtain ⟨δ, hδ⟩ := square
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    exact nonzero (by simpa using hδ)
  constructor
  · apply cover
    exact ⟨δ, hδ0, by simpa [discr, Matrix.trace_fin_two, pow_two] using hδ.symm⟩
  · intro _ bad
    apply nonzero
    rw [bad]
    norm_num [discr, Matrix.trace_fin_two]

/-- The radius-local existence hypothesis of the Kourovka 8.8(b) reduction. -/
theorem local_models :
    ∀ r : ℕ, ∃ (d : ℕ) (G : Type) (_ : Group G) (e : Fin d → G)
        (a : FreeGroup (Fin d)), Function.Surjective (FreeGroup.lift e) ∧
      (∃ x y : G, x * y ≠ y * x) ∧
      ∀ w : List (Fin d × Bool), w.length ≤ r →
        ∃ n : ℤ, IsConj (FreeGroup.lift e (FreeGroup.mk w)) ((FreeGroup.lift e a) ^ n) := by
  intro r
  obtain ⟨p, hp, _, q, c, hq, noncomm, cover⟩ := models_at_arbitrarily_large_primes r 2
  let h := q.comp (FreeGroup.map finTwoEquiv)
  have onto : Function.Surjective h :=
    hq.comp (FreeGroup.map_surjective finTwoEquiv.surjective)
  let e (i : Fin 2) := h (FreeGroup.of i)
  have he : FreeGroup.lift e = h := FreeGroup.ext_hom _ _ fun i => by simp [e]
  obtain ⟨a, ha⟩ := onto c
  refine ⟨2, SL(2, ZMod p), inferInstance, e, a, he ▸ onto, noncomm, ?_⟩
  intro w hw
  rw [he, ha]
  let v := w.map fun s => (finTwoEquiv s.1, s.2)
  exact (cover v (by simpa [v] using hw)).1

end Kourovka.LocalFiniteModels

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8b_R1.H1 := by
  exact Kourovka.LocalFiniteModels.local_models
