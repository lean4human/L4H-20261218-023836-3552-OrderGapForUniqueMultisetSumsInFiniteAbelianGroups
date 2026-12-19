import Mathlib

namespace GenkinUMS

variable {n : ℕ} {G : Type*} [AddCommGroup G]

def unique (g : Fin n → G) : Prop :=
  ∀ k : Fin n → ℕ, (∑ i, k i) = n →
    (∑ i, k i • g i) = ∑ i, g i → ∀ i, k i = 1

def evaluate (g : Fin n → G) (z : Fin n → ℤ) : G := ∑ i, z i • g i

theorem no_one_sided_relation (g : Fin n → G) (ums : unique g)
    (z : Fin n → ℤ) (sumZero : (∑ i, z i) = 0)
    (lower : ∀ i, -1 ≤ z i) (relation : evaluate g z = 0) : z = 0 := by
  let k : Fin n → ℕ := fun i => (z i + 1).toNat
  have cast (i : Fin n) : (k i : ℤ) = z i + 1 :=
    Int.toNat_of_nonneg (by linarith [lower i])
  have sumK : (∑ i, k i) = n := by
    exact_mod_cast (show ((∑ i, k i : ℕ) : ℤ) = (n : ℤ) by
      simp [cast, Finset.sum_add_distrib, sumZero])
  have weightedK : (∑ i, k i • g i) = ∑ i, g i := by
    calc
      (∑ i, k i • g i) = ∑ i, (z i + 1) • g i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← cast, natCast_zsmul]
      _ = (∑ i, z i • g i) + ∑ i, g i := by simp [add_zsmul, Finset.sum_add_distrib]
      _ = ∑ i, g i := by rw [show (∑ i, z i • g i) = 0 from relation, zero_add]
  have ones := ums k sumK weightedK
  funext i
  have h := cast i
  rw [ones i] at h
  simp only [Pi.zero_apply]
  omega

theorem dyadic_collision_has_torsion (g : Fin n → G) (ums : unique g)
    (j : ℕ) (z : Fin n → ℤ) (nonzero : z ≠ 0) (sumZero : (∑ i, z i) = 0)
    (sided : (∀ i, -1 ≤ z i) ∨ (∀ i, z i ≤ 1))
    (collision : evaluate g (fun i => (2 : ℤ) ^ j * z i) = 0) :
    evaluate g z ≠ 0 ∧ (2 ^ j : ℕ) • evaluate g z = 0 := by
  constructor
  · intro evaluateZero
    apply nonzero
    rcases sided with lower | upper
    · exact no_one_sided_relation g ums z sumZero lower evaluateZero
    · have negZero : evaluate g (-z) = 0 := by
        simp [evaluate, Finset.sum_neg_distrib, show (∑ i, z i • g i) = 0 from evaluateZero]
      have negVector := no_one_sided_relation g ums (-z)
        (by simp [Finset.sum_neg_distrib, sumZero]) (fun i => by
          change -1 ≤ -z i
          linarith [upper i]) negZero
      simpa using negVector
  · rw [← natCast_zsmul]
    push_cast
    unfold evaluate at *
    rw [Finset.smul_sum]
    simpa only [mul_zsmul] using collision

theorem dyadic_collision_order (g : Fin n → G) (ums : unique g)
    (j : ℕ) (z : Fin n → ℤ) (nonzero : z ≠ 0) (sumZero : (∑ i, z i) = 0)
    (sided : (∀ i, -1 ≤ z i) ∨ (∀ i, z i ≤ 1))
    (collision : evaluate g (fun i => (2 : ℤ) ^ j * z i) = 0) :
    1 < addOrderOf (evaluate g z) ∧ addOrderOf (evaluate g z) ∣ 2 ^ j := by
  obtain ⟨valueNonzero, killed⟩ := dyadic_collision_has_torsion g ums j z nonzero sumZero sided collision
  have divides := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killed
  have positive := Nat.pos_of_dvd_of_pos divides (by positivity : 0 < (2 : ℕ) ^ j)
  have notOne : addOrderOf (evaluate g z) ≠ 1 := fun h =>
    valueNonzero (AddMonoid.addOrderOf_eq_one_iff.mp h)
  exact ⟨by omega, divides⟩

end GenkinUMS

#print axioms GenkinUMS.dyadic_collision_has_torsion

#print axioms GenkinUMS.dyadic_collision_order
