import DyadicCollisions

namespace GenkinUMS

theorem no_relation_in_two_element_quotient {n : ℕ} {G Q : Type*}
    [AddCommGroup G] [AddCommGroup Q]
    (g : Fin (n + 2) → G) (ums : unique g) (π : G →+ Q)
    (kernel : ∀ x, π x = 0 → x = 0 ∨ x = g 0 - g 1)
    (z : Fin (n + 1) → ℤ) (sumZero : (∑ i, z i) = 0)
    (lower : ∀ i, -1 ≤ z i) (relation : evaluate (fun i => π (g i.succ)) z = 0) :
    z = 0 := by
  classical
  let value := ∑ i : Fin (n + 1), z i • g i.succ
  have vanishes : π value = 0 := by
    simpa [value, evaluate, map_sum] using relation
  rcases kernel value vanishes with zero | toggle
  · have lift := no_one_sided_relation g ums (Fin.cons 0 z)
      (by simp [Fin.sum_univ_succ, sumZero])
      (by intro i; refine Fin.cases (by simp) (fun j => ?_) i; simpa using lower j)
      (by simpa [evaluate, Fin.sum_univ_succ, value] using zero)
    funext i
    have atSucc := congrFun lift i.succ
    simpa using atSucc
  · let bump : Fin (n + 1) → ℤ := fun i => if i = 0 then 1 else 0
    have bumpSum : (∑ i, bump i) = 1 := by simp [bump]
    have bumpValue : (∑ i : Fin (n + 1), bump i • g i.succ) = g 1 := by
      simp [bump]
    let adjusted : Fin (n + 2) → ℤ := Fin.cons (-1) (fun i => z i + bump i)
    have adjustedSum : (∑ i, adjusted i) = 0 := by
      simp [adjusted, Fin.sum_univ_succ, Finset.sum_add_distrib, sumZero, bumpSum]
    have adjustedLower : ∀ i, -1 ≤ adjusted i := by
      intro i
      refine Fin.cases (by simp [adjusted]) (fun j => ?_) i
      change -1 ≤ z j + bump j
      have : 0 ≤ bump j := by by_cases h : j = 0 <;> simp [bump, h]
      linarith [lower j]
    have adjustedRelation : evaluate g adjusted = 0 := by
      simp only [evaluate, adjusted, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        neg_one_zsmul, add_zsmul, Finset.sum_add_distrib, bumpValue]
      simp only [value, Fin.sum_univ_succ] at toggle
      rw [toggle]
      abel
    have wouldBeZero := no_one_sided_relation g ums adjusted adjustedSum adjustedLower adjustedRelation
    have impossible := congrFun wouldBeZero 0
    simp [adjusted] at impossible

theorem two_element_quotient_keeps_ums {n : ℕ} {G Q : Type*}
    [AddCommGroup G] [AddCommGroup Q]
    (g : Fin (n + 2) → G) (ums : unique g) (π : G →+ Q)
    (kernel : ∀ x, π x = 0 → x = 0 ∨ x = g 0 - g 1) :
    unique (fun i : Fin (n + 1) => π (g i.succ)) := by
  intro k weight totals i
  let z : Fin (n + 1) → ℤ := fun i => (k i : ℤ) - 1
  have zs : (∑ i, z i) = 0 := by simp [z, Finset.sum_sub_distrib, ← Nat.cast_sum, weight]
  have zl (j : Fin (n + 1)) : -1 ≤ z j := by unfold z; omega
  have zr : evaluate (fun i : Fin (n + 1) => π (g i.succ)) z = 0 := by
    simp [evaluate, z, sub_zsmul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, totals]
  have equal := congrFun (no_relation_in_two_element_quotient g ums π kernel z zs zl zr) i
  change (k i : ℤ) - 1 = 0 at equal
  omega

theorem quotient_zmultiples_keeps_ums {n : ℕ} {G : Type*} [AddCommGroup G]
    (g : Fin (n + 2) → G) (ums : unique g) (twoKills : (2 : ℤ) • (g 0 - g 1) = 0) :
    unique (fun i : Fin (n + 1) =>
      QuotientAddGroup.mk' (AddSubgroup.zmultiples (g 0 - g 1)) (g i.succ)) := by
  apply two_element_quotient_keeps_ums g ums
  intro x hx
  have member : x ∈ AddSubgroup.zmultiples (g 0 - g 1) := (QuotientAddGroup.eq_zero_iff _).mp hx
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp member
  have reduced : m • (g 0 - g 1) = (m % 2) • (g 0 - g 1) := by
    conv_lhs => rw [show m = m % 2 + (m / 2) * 2 by omega]
    rw [add_zsmul, mul_zsmul, twoKills]
    simp
  have remainder : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases remainder with parity | parity <;> simp [reduced, parity]

end GenkinUMS

#print axioms GenkinUMS.two_element_quotient_keeps_ums

#print axioms GenkinUMS.quotient_zmultiples_keeps_ums
