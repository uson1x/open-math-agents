import OMAReductions.R_Kourovka_8_8_kourovka_8_8b_R1
import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.List.OfFn

/-!
Choose one conjugacy relator for each signed word within the radius.
The relators lie in the kernel of the map onto the input group, so the
finitely presented quotient also contains a noncommuting pair.
-/

namespace OMA.KourovkaFiniteWordCovers

private theorem finite_word_cover {d : ℕ} {G : Type} [Group G] (e : Fin d → G)
    (a : FreeGroup (Fin d)) (hgen : Function.Surjective (FreeGroup.lift e))
    (hnonabel : ∃ x y : G, x * y ≠ y * x) (R : ℕ)
    (hcover : ∀ w : List (Fin d × Bool), w.length ≤ R →
      ∃ n : ℤ, IsConj ((FreeGroup.lift e) (FreeGroup.mk w)) ((FreeGroup.lift e) a ^ n)) :
    ∃ (N : Subgroup (FreeGroup (Fin d))) (_ : N.Normal),
      N.IsFinitelyNormallyGenerated ∧
      (∃ x y : FreeGroup (Fin d) ⧸ N, x * y ≠ y * x) ∧
      ∀ w : List (Fin d × Bool), w.length ≤ R →
        ∃ n : ℤ, IsConj ((QuotientGroup.mk' N) (FreeGroup.mk w)) ((QuotientGroup.mk' N) a ^ n) := by
  classical
  let W := {w : List (Fin d × Bool) // w.length ≤ R}
  have hW : Finite W := by
    let index : W → Σ n : Fin (R + 1), (Fin n.val → Fin d × Bool) :=
      fun w => ⟨⟨w.val.length, Nat.lt_succ_of_le w.property⟩, w.val.get⟩
    apply Finite.of_injective index
    intro u v huv
    apply Subtype.ext
    have h := congrArg (fun t : Σ n : Fin (R + 1), (Fin n.val → Fin d × Bool) =>
      List.ofFn t.2) huv
    simpa [index] using h
  let f := FreeGroup.lift e
  have witnesses (w : W) : ∃ (n : ℤ) (c : FreeGroup (Fin d)),
      f (c * FreeGroup.mk w.val * c⁻¹) = f (a ^ n) := by
    obtain ⟨n, hn⟩ := hcover w.val w.property
    obtain ⟨c, hc⟩ := isConj_iff.mp hn
    obtain ⟨t, ht⟩ := hgen c
    exact ⟨n, t, by simpa [f, ht] using hc⟩
  choose n c hc using witnesses
  let rel (w : W) := (c w * FreeGroup.mk w.val * (c w)⁻¹)⁻¹ * a ^ n w
  let N := Subgroup.normalClosure (Set.range rel)
  have hle : N ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨w, rfl⟩
    change f (rel w) = 1
    dsimp only [rel]
    rw [map_mul, map_inv, hc, inv_mul_cancel]
  have hnoncommuting : ∃ u v : FreeGroup (Fin d) ⧸ N, u * v ≠ v * u := by
    let p := QuotientGroup.lift N f hle
    have hp : Function.Surjective p := QuotientGroup.lift_surjective_of_surjective N _ hgen hle
    obtain ⟨x, y, hxy⟩ := hnonabel
    obtain ⟨u, rfl⟩ := hp x
    obtain ⟨v, rfl⟩ := hp y
    exact ⟨u, v, fun huv => hxy (by simpa only [map_mul] using congrArg p huv)⟩
  refine ⟨N, inferInstance, ⟨Set.range rel, Set.finite_range rel, rfl⟩, hnoncommuting, ?_⟩
  · intro w hw
    let u : W := ⟨w, hw⟩
    refine ⟨n u, isConj_iff.mpr ⟨(QuotientGroup.mk' N) (c u), ?_⟩⟩
    have hrel : rel u ∈ N := Subgroup.subset_normalClosure (Set.mem_range_self u)
    have h := QuotientGroup.eq.mpr hrel
    change (QuotientGroup.mk' N) (c u * FreeGroup.mk w * (c u)⁻¹) =
      (QuotientGroup.mk' N) (a ^ n u) at h
    simpa using h

end OMA.KourovkaFiniteWordCovers

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8b_R1.H2 := by
  intro d G groupG e a hgen hnonabel R hcover
  exact OMA.KourovkaFiniteWordCovers.finite_word_cover e a hgen hnonabel R hcover
