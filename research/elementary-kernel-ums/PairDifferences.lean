import Target

open scoped BigOperators

namespace GenkinPairDifferences

variable {G : Type*} [AddCommGroup G] {n : ℕ}

def UniqueMultisetSums (g : Fin n → G) : Prop :=
  ∀ k : Fin n → ℕ,
    Finset.univ.sum k = n →
    Finset.univ.sum (fun i => k i • g i) = Finset.univ.sum g →
    ∀ i, k i = 1

private def delta (i t : Fin n) : ℤ := if t = i then 1 else 0

private theorem sum_delta (i : Fin n) : ∑ t, delta i t = 1 := by
  simp [delta]

private theorem sum_delta_zsmul (g : Fin n → G) (i : Fin n) :
    (∑ t, delta i t • g t) = g i := by
  simp [delta]

/-- A pair with distinct labels gives a sum with a unique multiset of labels. -/
theorem pair_sum_unique {g : Fin n → G} (unique : UniqueMultisetSums g)
    {a b c d : Fin n} (distinct : c ≠ d) (eq : g a + g b = g c + g d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  let m (t : Fin n) : ℤ := 1 + delta a t + delta b t - delta c t - delta d t
  let k (t : Fin n) : ℕ := (m t).toNat
  have nonnegative (t : Fin n) : 0 ≤ m t := by
    dsimp [m, delta]
    split_ifs <;> omega
  have cast_m (t : Fin n) : (k t : ℤ) = m t := Int.toNat_of_nonneg (nonnegative t)
  have total : ∑ t, k t = n := by
    have totalInt : ∑ t, (k t : ℤ) = n := by
      simp only [cast_m, m, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_delta,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    exact_mod_cast totalInt
  have weighted : ∑ t, k t • g t = ∑ t, g t := by
    simp only [← natCast_zsmul, cast_m, m, sub_zsmul, add_zsmul, one_zsmul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_delta_zsmul]
    calc
      _ = (∑ t, g t) + (g a + g b) - (g c + g d) := by abel
      _ = _ := by rw [eq]; abel
  have atC := cast_m c
  have atD := cast_m d
  rw [unique k total weighted c] at atC
  rw [unique k total weighted d] at atD
  simp [m, delta, distinct] at atC
  simp [m, delta, Ne.symm distinct] at atD
  by_cases ac : a = c
  · left
    refine ⟨ac, ?_⟩
    by_contra bd
    have da : d ≠ a := by rw [ac]; exact distinct.symm
    have db : d ≠ b := Ne.symm bd
    simp [da, db] at atD
  · right
    have cb : c = b := by
      by_contra cb
      simp [Ne.symm ac, cb] at atC
    refine ⟨?_, cb.symm⟩
    by_contra ad
    have db : d ≠ b := by rw [← cb]; exact distinct.symm
    simp [Ne.symm ad, db] at atD

theorem labels_injective {g : Fin n → G} (unique : UniqueMultisetSums g) :
    Function.Injective g := by
  intro i j same
  by_contra distinct
  have p := pair_sum_unique unique distinct (a := i) (b := i) (by rw [same])
  rcases p with ⟨a,b⟩ | ⟨a,b⟩ <;> exact distinct (by omega)

theorem equal_pair_differences {g : Fin n → G} (unique : UniqueMultisetSums g)
    {i j k l : Fin n} (ij : i ≠ j) (_kl : k ≠ l)
    (same : g i - g j = g k - g l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k ∧ (g i - g j) + (g i - g j) = 0) := by
  by_cases jk : j = k
  · by_cases il : i = l
    · right
      refine ⟨il, jk, ?_⟩
      rw [← il, ← jk] at same
      nth_rewrite 2 [same]
      abel
    · exfalso
      have eq : g j + g k = g i + g l := by
        apply (sub_eq_sub_iff_add_eq_add).mp at same
        simpa [add_comm] using same.symm
      rcases pair_sum_unique unique il eq with ⟨h, _⟩ | ⟨_, h⟩
      · exact ij h.symm
      · exact ij (h.symm.trans jk.symm)
  · have eq : g i + g l = g k + g j := sub_eq_sub_iff_add_eq_add.mp same
    rcases pair_sum_unique unique (Ne.symm jk) eq with ⟨a, b⟩ | ⟨a, _⟩
    · exact Or.inl ⟨a, b.symm⟩
    · exact (ij a).elim

end GenkinPairDifferences
