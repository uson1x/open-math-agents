import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace Kourovka.MarkedTorus

/-- Changing to d prescribed generators costs at most d extra relators. -/
theorem change_marking {X Y G : Type*} [Fintype Y] [Group G]
    (f : FreeGroup X →* G) (hf : Function.Surjective f)
    (q : FreeGroup Y →* G) (hq : Function.Surjective q)
    (R : Finset (FreeGroup X)) (hr : Subgroup.normalClosure (R : Set _) = f.ker) :
    ∃ T : Finset (FreeGroup Y), T.card ≤ R.card + Fintype.card Y ∧
      Subgroup.normalClosure (T : Set _) = q.ker := by
  classical
  let t : FreeGroup X →* FreeGroup Y := FreeGroup.lift fun i => (hq (f (.of i))).choose
  let s : FreeGroup Y →* FreeGroup X := FreeGroup.lift fun j => (hf (q (.of j))).choose
  have ht : q.comp t = f := FreeGroup.ext_hom _ _ fun i => by simpa [t] using (hq (f (.of i))).choose_spec
  have hs : f.comp s = q := FreeGroup.ext_hom _ _ fun j => by simpa [s] using (hf (q (.of j))).choose_spec
  let diff (i : Y) := (FreeGroup.of i)⁻¹ * t (s (.of i))
  let T := R.image t ∪ Finset.univ.image diff
  let N := Subgroup.normalClosure (T : Set (FreeGroup Y))
  let p := QuotientGroup.mk' N
  have hT : (T : Set _) = t '' (R : Set _) ∪ Set.range diff := by simp [T]
  refine ⟨T, ?_, le_antisymm ?_ ?_⟩
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le
      (Finset.card_image_le.trans_eq (Finset.card_univ : Finset.univ.card = Fintype.card Y)))
  · apply Subgroup.normalClosure_le_normal
    rw [hT]
    rintro _ (⟨x, hx, rfl⟩ | ⟨j, rfl⟩)
    · have h : x ∈ f.ker := hr ▸ Subgroup.subset_normalClosure hx
      exact (DFunLike.congr_fun ht x).trans h
    · change q ((FreeGroup.of j)⁻¹ * t (s (.of j))) = 1
      have h : q (t (s (.of j))) = q (.of j) := (DFunLike.congr_fun ht _).trans (DFunLike.congr_fun hs _)
      rw [map_mul, map_inv, h]
      exact inv_mul_cancel _
  · have agrees : p = (p.comp t).comp s := by
      apply FreeGroup.ext_hom
      intro j
      exact QuotientGroup.eq.mpr (Subgroup.subset_normalClosure
        (hT ▸ (Or.inr (Set.mem_range_self j) : diff j ∈ t '' (R : Set _) ∪ Set.range diff)))
    have kills : f.ker ≤ (p.comp t).ker := by
      rw [← hr]
      apply Subgroup.normalClosure_le_normal
      intro r h
      apply (QuotientGroup.eq_one_iff _).mpr
      exact Subgroup.subset_normalClosure
        (hT ▸ (Or.inl ⟨r, h, rfl⟩ : t r ∈ t '' (R : Set _) ∪ Set.range diff))
    intro x hx
    apply (QuotientGroup.eq_one_iff x).mp
    exact (DFunLike.congr_fun agrees x).trans (kills ((DFunLike.congr_fun hs x).trans hx : s x ∈ f.ker))

open Polynomial
variable {K : Type*} [Field K]
private abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K

private def rowForm (x y : K) : Mat K := !![x, -x; y, -y]

private theorem rowForm_mul (x y r s : K) :
    rowForm x y * rowForm r s = rowForm (x * (r-s)) (y * (r-s)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rowForm, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem trace_rowForm (x y : K) : (rowForm x y).trace = x-y := by
  simp [rowForm, Matrix.trace_fin_two, sub_eq_add_neg]

private theorem row_product (l : List (K × K)) (hl : l ≠ []) :
    ∃ x y : K, (l.map fun v => rowForm v.1 v.2).prod = rowForm x y ∧
      x-y = (l.map fun v => v.1-v.2).prod := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons v l ih =>
    cases l with
    | nil => exact ⟨v.1, v.2, by simp, by simp⟩
    | cons w l =>
      obtain ⟨r, s, h, h'⟩ := ih (by simp)
      refine ⟨v.1 * (r-s), v.2 * (r-s), ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, h, rowForm_mul]
      · rw [List.map_cons, List.prod_cons, ← h']
        ring

/-- Matrix coefficients of a polynomial are allowed to be noncommutative. -/
private theorem linear_product_coeff (l : List (Mat K × Mat K)) :
    let P := (l.map fun v => C v.1 + C v.2 * X).prod
    P.natDegree ≤ l.length ∧ P.coeff l.length = (l.map Prod.snd).prod := by
  induction l with
  | nil => simp
  | cons v l ih =>
    obtain ⟨hdegree, hcoeff⟩ := ih
    let B := C v.1 + C v.2 * X
    have hb : B.natDegree ≤ 1 := natDegree_add_le_of_degree_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp))
    have hc : B.coeff 1 = v.2 := by simp [B, coeff_mul_X]
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    constructor
    · exact natDegree_mul_le.trans ((Nat.add_le_add hb hdegree).trans_eq (Nat.add_comm 1 l.length))
    · rw [Nat.add_comm l.length 1, coeff_mul_add_eq_of_natDegree_le hb hdegree, hc, hcoeff]

private def constantBlock (u v : Kˣ) : Mat K :=
  !![(u:K) * (v:K), 0; (↑u⁻¹:K) * ((v:K) - ↑v⁻¹), (↑u⁻¹:K) * ↑v⁻¹]

private def topPair (v : Kˣ × Kˣ) : K × K :=
  ((v.1:K) * ((v.2:K) - ↑v.2⁻¹), (↑v.1⁻¹:K) * ((v.2:K) - ↑v.2⁻¹))

private def blockCoeffs (v : Kˣ × Kˣ) : Mat K × Mat K :=
  (constantBlock v.1 v.2, rowForm (topPair v).1 (topPair v).2)

/-- The linear block is diag(u,u⁻¹) H(z) diag(v,v⁻¹) H(z)⁻¹. -/
theorem block_formula (u v : Kˣ) (z : K) :
    (!![(u:K), 0; 0, (↑u⁻¹:K)] : Mat K) * !![1,z;1,1+z] *
      !![(v:K),0;0,(↑v⁻¹:K)] * !![1+z,-z;-1,1] =
    (blockCoeffs (u,v)).1 + z • (blockCoeffs (u,v)).2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockCoeffs, constantBlock, rowForm, topPair, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- For r nonempty alternating blocks the trace coefficient at r is the
product of the two eigenvalue differences in each block. All higher terms vanish. -/
theorem alternating_trace (l : List (Kˣ × Kˣ)) (hl : l ≠ []) :
    let P := (l.map fun v => C (blockCoeffs v).1 + C (blockCoeffs v).2 * X).prod
    P.natDegree ≤ l.length ∧ (P.coeff l.length).trace =
      (l.map fun v => ((v.1:K) - ↑v.1⁻¹) * ((v.2:K) - ↑v.2⁻¹)).prod := by
  have ⟨hd, hc⟩ := linear_product_coeff (l.map blockCoeffs)
  simp only [List.map_map, Function.comp_def, List.length_map] at hd hc
  refine ⟨hd, ?_⟩
  obtain ⟨x,y,h,h'⟩ := row_product (l.map topPair) (by simpa using hl)
  simp only [List.map_map, Function.comp_def] at h h'
  rw [hc]
  change (l.map fun v => rowForm (topPair v).1 (topPair v).2).prod.trace = _
  rw [h, trace_rowForm, h']
  congr 1
  apply List.map_congr_left
  intro v _
  dsimp [topPair]
  ring

/-- A vanishing two-term subsum of the three-term unit equation can only
cancel the diagonal terms when both off-diagonal entries are nonzero. -/
theorem trace_degeneracy (u v : K) (t s : Kˣ) (huv : u*v ≠ 1)
    (eqn : u*(t:K) + v*(↑t⁻¹:K) = (s:K) + (↑s⁻¹:K))
    (degenerate : u*(t:K) + v*(↑t⁻¹:K) = 0 ∨ u*(t:K) = s ∨ v*(↑t⁻¹:K) = s) :
    u*(t:K)^2 = -v := by
  have hprod : (u*(t:K)) * (v*(↑t⁻¹:K)) = u*v := by
    calc
      _ = u*v*((t:K)*(↑t⁻¹:K)) := by ring
      _ = _ := by simp
  rcases degenerate with h | h | h
  · calc
      u*(t:K)^2 = (u*(t:K))*(t:K) := by ring
      _ = -(v*(↑t⁻¹:K))*(t:K) := by rw [eq_neg_of_add_eq_zero_left h]
      _ = -v := by simp
  · rw [h] at eqn hprod
    have e := add_left_cancel eqn
    rw [e] at hprod
    exact (huv (by simpa using hprod.symm)).elim
  · rw [h, add_comm (s:K)] at eqn
    have e := add_right_cancel eqn
    rw [e, h] at hprod
    exact (huv (by simpa using hprod.symm)).elim

/-- With both diagonal entries nonzero, the quantitative trace calculation
costs at most one exceptional index beyond the nondegenerate unit solutions.
The input set V may contain the solutions given by a unit-equation theorem. -/
theorem trace_index_bound {ι : Type*} [Fintype ι] (u v : K) (hu : u ≠ 0)
    (huv : u*v ≠ 1) (t s : ι → Kˣ)
    (distinct : Function.Injective fun i => (t i : K)^2)
    (eqn : ∀ i, u*(t i:K) + v*(↑(t i)⁻¹:K) = (s i:K) + (↑(s i)⁻¹:K))
    (V : Finset (Kˣ × Kˣ × Kˣ))
    (cover : ∀ i, u*(t i:K) + v*(↑(t i)⁻¹:K) ≠ 0 →
      u*(t i:K) ≠ s i → v*(↑(t i)⁻¹:K) ≠ s i →
      (t i * s i, (t i)⁻¹ * s i, s i ^ 2) ∈ V) :
    Fintype.card ι ≤ V.card + 1 := by
  classical
  let code (i : ι) := (t i * s i, (t i)⁻¹ * s i, s i ^ 2)
  let good := Finset.univ.filter fun i => code i ∈ V
  let bad := Finset.univ.filter fun i => code i ∉ V
  have recover (i : ι) : ((code i).1 / (code i).2.1 : Kˣ) = t i ^ 2 := by
    simp [code, div_eq_mul_inv, pow_two, mul_comm, mul_left_comm]
  have inj : Function.Injective code := by
    intro i j h
    apply distinct
    have he := (recover i).symm.trans ((congrArg (fun z : Kˣ × Kˣ × Kˣ => z.1 / z.2.1) h).trans (recover j))
    simpa using congrArg (fun z : Kˣ => (z : K)) he
  have good_card : good.card ≤ V.card := by
    rw [← Finset.card_image_of_injective good inj]
    apply Finset.card_le_card
    rintro _ hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hi).2
  have excep (i : ι) (hi : i ∈ bad) : u*(t i:K)^2 = -v := by
    apply trace_degeneracy u v _ _ huv (eqn i)
    by_contra! h
    exact (Finset.mem_filter.mp hi).2 (cover i h.1 h.2.1 h.2.2)
  have bad_card : bad.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact distinct (mul_left_cancel₀ hu ((excep i hi).trans (excep j hj).symm))
  calc
    Fintype.card ι = good.card + bad.card := by
      simpa [good, bad] using (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ι)) (fun i => code i ∈ V)).symm
    _ ≤ V.card + 1 := Nat.add_le_add good_card bad_card

namespace Example2341

private abbrev F := ZMod 2341

/-- The four entries are in row-major order. -/
structure Entries where
  a : F
  b : F
  c : F
  d : F
deriving DecidableEq

def mul (x y : Entries) : Entries :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩

private def step (i : Fin 4) : Entries := match i.val with
  | 0 => ⟨7, 0, 0, 669⟩
  | 1 => ⟨669, 0, 0, 7⟩
  | 2 => ⟨251, 2097, 1923, 425⟩
  | _ => ⟨425, 244, 418, 251⟩

private def unit : Entries := ⟨1,0,0,1⟩
private def inverseIndex (i : Fin 4) : Nat := i.val ^^^ 1

private def root (t : F) : F := match t.val with
  | 0 => 306 | 1 => 128 | 21 => 99 | 70 => 616 | 80 => 760
  | 479 => 381 | 480 => 916 | 501 => 303 | 502 => 386 | 676 => 662
  | 746 => 576 | 826 => 531 | 980 => 428 | 1502 => 588 | 1572 => 997
  | 1595 => 576 | 1665 => 662 | 1862 => 381 | 2271 => 616 | 2340 => 128
  | _ => 0

private def valid (x : Entries) : Bool :=
  let t := x.a + x.d
  let δ := root t
  decide (δ ≠ 0 ∧ δ^2 = t^2-4)

/-- Check every nonempty reduced extension up to the supplied depth.
The sentinel 4 at the root allows all four possible first letters. -/
def checkBall (x : Entries) (forbidden : Nat) : Nat → Bool
  | 0 => true
  | d+1 => ([0,1,2,3] : List (Fin 4)).all fun i =>
      if i.val = forbidden then true else
        let y := mul x (step i)
        valid y && checkBall y (inverseIndex i) d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem radius_five : checkBall unit 4 5 = true := by decide

set_option maxRecDepth 8000 in
/-- A⁵B has nonsquare discriminant, certified by Euler's criterion. -/
theorem first_failing_word :
    let w := ([0,0,0,0,0,2] : List (Fin 4)).foldl (fun x i => mul x (step i)) unit
    let Δ := (w.a + w.d)^2-4
    Δ = 1406 ∧ Δ^1170 = -1 := by decide

private def firstTrace (target : F) (u v : F) : Nat → Bool
  | 0 => decide (u+v = target)
  | n+1 => decide (u+v ≠ target) && firstTrace target (7*u) (669*v) n

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
/-- Starting with the eigenvalues of A⁰, scan the traces of A⁰,A¹,...
The negative exponents have the same traces as the positive ones. -/
theorem exponents_at_radius_two :
    let ab := mul (step 0) (step 2)
    let aib := mul (step 1) (step 2)
    firstTrace (ab.a + ab.d) 1 1 1090 = true ∧
    firstTrace (aib.a + aib.d) 1 1 390 = true := by decide

end Example2341
end Kourovka.MarkedTorus
