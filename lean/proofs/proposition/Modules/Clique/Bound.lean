import Target

theorem clique_bound_with_equality {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℕ)
    (hs : ∀ i, 1 ≤ s i) :
    2 * ∑ i, ((s i : ℝ) - 1) * ((s i : ℝ) - 2) ≤ Bcomp ((∑ i, s i : ℕ) : ℝ) ∧
      (2 * ∑ i, ((s i : ℝ) - 1) * ((s i : ℝ) - 2) = Bcomp ((∑ i, s i : ℕ) : ℝ) ↔
        k = 1 ∨ (k = 2 ∧ ∀ i, s i = 1)) := by
  classical
  let u (i : Fin k) := (s i : ℝ) - 1
  let U := ∑ i, u i
  have hu (i : Fin k) : 0 ≤ u i := sub_nonneg.mpr (by exact_mod_cast hs i)
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ => hu i
  have hi (i : Fin k) : u i ≤ U := by
    change u i ≤ ∑ j, u j
    exact Finset.single_le_sum (f := u) (fun j _ => hu j) (Finset.mem_univ i)
  have hsq : ∑ i, u i ^ 2 ≤ U ^ 2 := by
    rw [pow_two, show U * U = (∑ i, u i) * U from rfl, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (hi i) (hu i)
  have hN : ((∑ i, s i : ℕ) : ℝ) = (k : ℝ) + U := by
    rw [Nat.cast_sum]
    dsimp [U, u]
    rw [Finset.sum_sub_distrib]
    simp
  have hQ : (∑ i, ((s i : ℝ) - 1) * ((s i : ℝ) - 2)) = (∑ i, u i ^ 2) - U := by
    change _ = (∑ i, u i ^ 2) - ∑ i, u i
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [u]
    ring
  have hdiff :
      Bcomp ((∑ i, s i : ℕ) : ℝ) - 2 * ∑ i, ((s i : ℝ) - 1) * ((s i : ℝ) - 2) =
        2 * (U ^ 2 - (∑ i, u i ^ 2) + (2 * (k : ℝ) - 2) * U + ((k : ℝ) - 1) * ((k : ℝ) - 2)) := by
    rw [Bcomp, hN, hQ]
    ring
  by_cases hk1 : k = 1
  · subst k
    simp [Bcomp, mul_assoc]
  have hk2 : 2 ≤ k := by omega
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hcross : 0 ≤ (2 * (k : ℝ) - 2) * U :=
    mul_nonneg (by linarith) hU
  have hbase : 0 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) :=
    mul_nonneg (by linarith) (by linarith)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro he
    have hzero : ((k : ℝ) - 1) * ((k : ℝ) - 2) = 0 := by linarith
    have hk2eq : k = 2 := by
      have h := (mul_eq_zero.mp hzero).resolve_left (by linarith)
      have h' : (k : ℝ) = 2 := sub_eq_zero.mp h
      exact_mod_cast h'
    have hc : (2 * (k : ℝ) - 2) * U = 0 := by linarith
    have hU0 := (mul_eq_zero.mp hc).resolve_left (by linarith)
    refine Or.inr ⟨hk2eq, fun i => ?_⟩
    have hz : u i = 0 := le_antisymm ((hi i).trans_eq hU0) (hu i)
    have hs' : (s i : ℝ) = 1 := sub_eq_zero.mp hz
    exact_mod_cast hs'
  · rintro (h | ⟨h, ha⟩)
    · exact (hk1 h).elim
    · subst k
      simp [ha, Bcomp]
