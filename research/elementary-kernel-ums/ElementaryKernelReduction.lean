import InvolutionQuotient

namespace GenkinUMS

private theorem unique_inj {n : ℕ} {G : Type*} [AddCommGroup G]
    (g : Fin n → G) (h : unique g) : Function.Injective g := by
  classical
  intro i j equal
  by_contra distinct
  let delta (k : Fin n) : Fin n → ℤ := fun l => if l = k then 1 else 0
  let z := delta i - delta j
  have zero : ∑ l, z l = 0 := by simp [z, delta, Finset.sum_sub_distrib]
  have lower (l : Fin n) : -1 ≤ z l := by
    change -1 ≤ (if l = i then (1 : ℤ) else 0) - (if l = j then 1 else 0)
    split_ifs <;> omega
  have relation : evaluate g z = 0 := by
    simp [evaluate, z, delta, sub_zsmul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, equal]
  have impossible := congrFun (no_one_sided_relation g h z zero lower relation) i
  simp [z, delta, distinct] at impossible

private theorem unique_permute {n : ℕ} {G : Type*} [AddCommGroup G]
    (g : Fin n → G) (h : unique g) (σ : Equiv.Perm (Fin n)) : unique (g ∘ σ) := by
  intro k count relation i
  let l := k ∘ σ.symm
  have count' : (∑ j, l j) = n := by
    simpa only [l, Function.comp_apply] using ((Equiv.sum_comp σ.symm k).trans count)
  have lhs : (∑ j, l j • g j) = ∑ j, k j • g (σ j) := by
    simpa [l, Function.comp_apply] using (Equiv.sum_comp σ (fun j => l j • g j)).symm
  have rhs := Equiv.sum_comp σ g
  simpa [l] using h l count' (lhs.trans (relation.trans rhs)) (σ i)

private theorem pick_first_two {n : ℕ} (i j : Fin (n + 2)) (ne : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (n + 2)), σ 0 = i ∧ σ 1 = j := by
  let α := Equiv.swap 0 i
  have α0 : α 0 = i := by simp [α]
  let j' := α.symm j
  have j'_ne : j' ≠ 0 := by
    intro eq
    have := congrArg α eq
    exact ne (by simpa [j', α0] using this.symm)
  let β := Equiv.swap 1 j'
  refine ⟨β.trans α, ?_, ?_⟩
  · change α (β 0) = i
    rw [show β 0 = 0 from Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one j'_ne.symm, α0]
  · change α (β 1) = j
    rw [show β 1 = j' by simp [β]]
    exact α.apply_symm_apply j

private theorem quotient_step {n : ℕ} {G H : Type} [AddCommGroup G] [Finite G]
    [AddCommGroup H] [Finite H] (q : G →+ H) (onto : Function.Surjective q)
    (kills : ∀ x, q x = 0 → (2 : ℕ) • x = 0) (g : Fin (n + 2) → G) (h : unique g)
    (big : Nat.card H < n + 2) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Finite Q) (q' : Q →+ H),
      Function.Surjective q' ∧ (∀ x, q' x = 0 → (2 : ℕ) • x = 0) ∧
      ∃ f : Fin (n + 1) → Q, unique f ∧ Nat.card Q * 2 = Nat.card G := by
  classical
  have noInjection : ¬ Function.Injective (q ∘ g) := by
    intro inj
    have size := Nat.card_le_card_of_injective (q ∘ g) inj
    simp at size
    omega
  obtain ⟨i, j, eq, ne⟩ := Function.not_injective_iff.mp noInjection
  obtain ⟨σ, σ0, σ1⟩ := pick_first_two i j ne
  let g' := g ∘ σ
  let z := g' 0 - g' 1
  have qz : q z = 0 := by simpa [z, g', Function.comp_apply, σ0, σ1] using sub_eq_zero.mpr eq
  have killed := kills z qz
  have z_ne : z ≠ 0 := by
    intro zero
    have equal := (unique_inj g h) (sub_eq_zero.mp zero)
    exact ne (by simpa [g', Function.comp_apply, σ0, σ1] using equal)
  have order : addOrderOf z = 2 := by
    have divides := addOrderOf_dvd_iff_nsmul_eq_zero.mpr killed
    exact ((Nat.dvd_prime Nat.prime_two).mp divides).resolve_left
      (fun heq => z_ne (AddMonoid.addOrderOf_eq_one_iff.mp heq))
  let C := AddSubgroup.zmultiples z
  have subset : C ≤ q.ker := AddSubgroup.zmultiples_le.mpr qz
  let lift := QuotientAddGroup.lift C q subset
  refine ⟨G ⧸ C, inferInstance, inferInstance, lift, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := onto y
    exact ⟨QuotientAddGroup.mk' C x, rfl⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective C y
    have qx : q x = 0 := hy
    rw [← map_nsmul, kills x qx, map_zero]
  · refine ⟨fun i => QuotientAddGroup.mk' C (g' i.succ), ?_, ?_⟩
    · exact quotient_zmultiples_keeps_ums g' (unique_permute g h σ)
        (by exact_mod_cast killed)
    · have cardC : Nat.card C = 2 := (Nat.card_zmultiples z).trans order
      rw [← cardC, ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup]

theorem reduce_elementary_kernel_boundary {H : Type} [AddCommGroup H] [Finite H]
    (sizeH : Nat.card H = 23) (r : ℕ)
    (G : Type) [AddCommGroup G] [Finite G]
    (q : G →+ H) (onto : Function.Surjective q)
    (kills : ∀ x, q x = 0 → (2 : ℕ) • x = 0)
    (g : Fin (r + 5) → G) (h : unique g) (size : Nat.card G = 23 * 2^r) :
    ∃ r' ≤ r, r' ≤ 18 ∧
      ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Finite Q) (q' : Q →+ H),
        Function.Surjective q' ∧ (∀ x, q' x = 0 → (2 : ℕ) • x = 0) ∧
        ∃ f : Fin (r' + 5) → Q, unique f ∧ Nat.card Q = 23 * 2^r' := by
  induction r generalizing G with
  | zero => exact ⟨0, le_rfl, by decide, G, ‹_›, ‹_›, q, onto, kills, g, h, size⟩
  | succ r ih =>
    by_cases small : r + 1 ≤ 18
    · exact ⟨r + 1, le_rfl, small, G, ‹_›, ‹_›, q, onto, kills, g, h, size⟩
    · have big : Nat.card H < (r+4)+2 := by omega
      obtain ⟨Q, group, finite, q', onto', kills', f, h', card⟩ :=
        quotient_step (n := r+4) q onto kills g h big
      have size' : Nat.card Q = 23 * 2^r := by
        rw [size, pow_succ, ← Nat.mul_assoc] at card
        omega
      obtain ⟨r', le, small, rest⟩ := ih Q q' onto' kills' f h' size'
      exact ⟨r', le.trans (Nat.le_succ r), small, rest⟩

#print axioms reduce_elementary_kernel_boundary

end GenkinUMS
