import PairDifferences

namespace GenkinPairDifferences

variable {G : Type*} [AddCommGroup G] {n : ℕ}

def twoTorsion (G : Type*) [AddCommGroup G] : AddSubgroup G :=
  (nsmulAddMonoidHom (α := G) 2).ker

private theorem mem_twoTorsion (x : G) : x ∈ twoTorsion G ↔ x + x = 0 := by
  simp [twoTorsion, two_nsmul]

theorem order_plus_twoTorsion_bound [Finite G] {g : Fin n → G}
    (unique : UniqueMultisetSums g) :
    n * (n - 1) + 2 ≤ Nat.card G + Nat.card (twoTorsion G) := by
  classical
  let pairs := (Finset.univ : Finset (Fin n)).offDiag
  let diff (p : Fin n × Fin n) := g p.1 - g p.2
  let rhs := G ⊕ twoTorsion G
  let encode (p : Fin n × Fin n) : rhs :=
    if h : p.2 < p.1 ∧ diff p + diff p = 0 then
      Sum.inr ⟨diff p, (mem_twoTorsion _).mpr h.2⟩
    else Sum.inl (diff p)
  have nonzero (p : Fin n × Fin n) (hp : p ∈ pairs) : diff p ≠ 0 := by
    intro zero
    exact (Finset.mem_offDiag.mp hp).2.2 (labels_injective unique (sub_eq_zero.mp zero))
  have inj : Set.InjOn encode pairs := by
    intro p hp q hq same
    have dP := (Finset.mem_offDiag.mp hp).2.2
    have dQ := (Finset.mem_offDiag.mp hq).2.2
    have recover (eq : diff p = diff q) := equal_pair_differences unique dP dQ eq
    by_cases hp' : p.2 < p.1 ∧ diff p + diff p = 0 <;>
      by_cases hq' : q.2 < q.1 ∧ diff q + diff q = 0
    · simp only [encode, dite_eq_left hp', dite_eq_left hq'] at same
      have orig : diff p = diff q := congrArg (fun x : twoTorsion G => x.val) (Sum.inr.inj same)
      rcases recover orig with eq | ⟨a,b,_⟩
      · exact Prod.ext eq.1 eq.2
      · have order := hp'.1
        rw [a,b] at order
        exact (lt_asymm order hq'.1).elim
    · simp [encode, hp', hq'] at same
    · simp [encode, hp', hq'] at same
    · simp only [encode, dite_eq_right hp', dite_eq_right hq'] at same
      have orig : diff p = diff q := Sum.inl.inj same
      rcases recover orig with eq | ⟨a,b,two⟩
      · exact Prod.ext eq.1 eq.2
      · have twoQ : diff q + diff q = 0 := by rwa [← orig]
        rcases lt_or_gt_of_ne dP with before | after
        · exact (hq' ⟨by simpa [a,b] using before, twoQ⟩).elim
        · exact (hp' ⟨after, two⟩).elim
  let used := pairs.image encode
  have omitLeft : (Sum.inl 0 : rhs) ∉ used := by
    intro mem
    obtain ⟨p, hp, eq⟩ := Finset.mem_image.mp mem
    unfold encode at eq
    split at eq
    · contradiction
    · exact nonzero p hp (Sum.inl.inj eq)
  have omitRight : (Sum.inr 0 : rhs) ∉ used := by
    intro mem
    obtain ⟨p, hp, eq⟩ := Finset.mem_image.mp mem
    unfold encode at eq
    split at eq
    · exact nonzero p hp (congrArg Subtype.val (Sum.inr.inj eq))
    · contradiction
  have secondStillMissing : (Sum.inr 0 : rhs) ∉ insert (Sum.inl 0) used := by
    simpa using omitRight
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (twoTorsion G) := Fintype.ofFinite (twoTorsion G)
  have count := Finset.card_le_univ (insert (Sum.inr 0) (insert (Sum.inl 0) used))
  rw [Finset.card_insert_of_notMem secondStillMissing, Finset.card_insert_of_notMem omitLeft] at count
  change (pairs.image encode).card + 1 + 1 ≤ Fintype.card (G ⊕ twoTorsion G) at count
  rw [Finset.card_image_of_injOn inj, Fintype.card_sum, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at count
  have pairCard : pairs.card = n * (n - 1) := by simp [pairs, Nat.mul_sub]
  omega

private theorem twoTorsion_has_half_order [Finite G] (proper : ∃ x : G, x + x ≠ 0) :
    2 * Nat.card (twoTorsion G) ≤ Nat.card G := by
  obtain ⟨x, hx⟩ := proper
  let K := twoTorsion G
  let quotient := G ⧸ K
  have difference : QuotientAddGroup.mk x ≠ (0 : quotient) := by
    intro equal
    exact hx ((mem_twoTorsion x).mp (QuotientAddGroup.eq_zero_iff x |>.mp equal))
  have nontrivial : Nontrivial quotient := nontrivial_of_ne _ _ difference
  let : Fintype quotient := Fintype.ofFinite quotient
  have number : 2 ≤ Nat.card quotient := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have count := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
  rw [count]
  exact Nat.mul_le_mul_right _ number

private theorem twoTorsion_card_even_or_one [Finite G] :
    Nat.card (twoTorsion G) = 1 ∨ 2 ∣ Nat.card (twoTorsion G) := by
  by_cases h : Subsingleton (twoTorsion G)
  · exact Or.inl (Nat.card_eq_one_iff_unique.mpr ⟨h, ⟨0⟩⟩)
  · apply Or.inr
    have : Nontrivial (twoTorsion G) := not_subsingleton_iff_nontrivial.mp h
    obtain ⟨a, ha⟩ := exists_ne (0 : twoTorsion G)
    let b : Multiplicative (twoTorsion G) := Multiplicative.ofAdd a
    have orderTwo : b ^ 2 = 1 := by
      rw [pow_two]
      exact congrArg Multiplicative.ofAdd (Subtype.ext ((mem_twoTorsion a.val).mp a.property))
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have order : orderOf b = 2 := orderOf_eq_prime orderTwo ha
    have divides := orderOf_dvd_natCard b
    rw [order] at divides
    exact divides

theorem order_gap_through_four_of_not_two_torsion [Finite G]
    (proper : ∃ x : G, x + x ≠ 0) {g : Fin n → G} (unique : UniqueMultisetSums g)
    (lower : 3 ≤ n) (upper : n ≤ 4) :
    3 * 2 ^ (n - 2) ≤ Nat.card G := by
  have count := order_plus_twoTorsion_bound unique
  have half := twoTorsion_has_half_order proper
  interval_cases n
  · change 8 ≤ Nat.card G + Nat.card (twoTorsion G) at count
    change 6 ≤ Nat.card G
    omega
  · change 14 ≤ Nat.card G + Nat.card (twoTorsion G) at count
    change 12 ≤ Nat.card G
    by_contra! small
    have lowerOrder : 10 ≤ Nat.card G := by omega
    have divisor : Nat.card (twoTorsion G) ∣ Nat.card G :=
      AddSubgroup.card_addSubgroup_dvd_card (twoTorsion G)
    have possible : Nat.card G = 10 ∨ Nat.card G = 11 := by omega
    rcases possible with order | order
    · rw [order] at count half divisor
      have smallT : Nat.card (twoTorsion G) = 4 ∨ Nat.card (twoTorsion G) = 5 := by omega
      rcases smallT with t | t
      · rw [t] at divisor
        exact (by decide : ¬ 4 ∣ 10) divisor
      · have even := twoTorsion_card_even_or_one (G := G)
        rw [t] at even
        exact (by decide : ¬ (5 = 1 ∨ 2 ∣ 5)) even
    · rw [order] at count half divisor
      have smallT :
          Nat.card (twoTorsion G) = 3 ∨ Nat.card (twoTorsion G) = 4 ∨
            Nat.card (twoTorsion G) = 5 := by omega
      rcases smallT with t | t | t <;> rw [t] at divisor <;> omega

end GenkinPairDifferences

#print axioms GenkinPairDifferences.order_plus_twoTorsion_bound
#print axioms GenkinPairDifferences.order_gap_through_four_of_not_two_torsion
