import Target

namespace CliqueSpectrum

open Matrix Polynomial Classical

noncomputable def allOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec (1 : Fin n → ℝ) (1 : Fin n → ℝ)

noncomputable def cliqueCN (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ((n : ℝ) - 2) • (allOnes n - 1)

theorem topAdj (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).adjMatrix ℝ = allOnes n - 1 := by
  classical
  ext i j
  by_cases h : i = j <;> simp [SimpleGraph.adjMatrix_apply, allOnes, h]

theorem topAdj_sq (n : ℕ) :
    ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) ^ 2 = ((n : ℝ) - 2) • allOnes n + 1 := by
  classical
  have hJ : allOnes n * allOnes n = (n : ℝ) • allOnes n := by
    ext i j
    simp [allOnes, Matrix.mul_apply]
  rw [topAdj, pow_two, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hJ]
  ext i j
  by_cases h : i = j <;> simp [allOnes, h] <;> ring

theorem topAdj_sq_dropDiagonal (n : ℕ) :
    ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) ^ 2 -
      Matrix.diagonal (fun p => (((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) ^ 2) p p) =
      cliqueCN n := by
  classical
  rw [topAdj_sq n]
  ext i j
  by_cases h : i = j <;> simp [allOnes, cliqueCN, h]

theorem unionAdj {k : ℕ} (s : Fin k → ℕ) :
    (cliqueUnion s).adjMatrix ℝ =
      Matrix.blockDiagonal' (fun i => (⊤ : SimpleGraph (Fin (s i))).adjMatrix ℝ) := by
  classical
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq, SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    have he : (cliqueUnion s).Adj ⟨i, a⟩ ⟨i, b⟩ ↔ a ≠ b := by
      change (i = i ∧ (⟨i, a⟩ : Σ i, Fin (s i)) ≠ ⟨i, b⟩) ↔ _
      simp
    simp [he]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    rw [SimpleGraph.adjMatrix_apply]
    have he : ¬(cliqueUnion s).Adj ⟨i, a⟩ ⟨j, b⟩ := fun hh => h hh.1
    simp [he]

theorem unionCN {k : ℕ} (s : Fin k → ℕ) [DecidableEq (Σ i, Fin (s i))] :
    ((cliqueUnion s).adjMatrix ℝ) ^ 2 - (cliqueUnion s).degMatrix ℝ =
      Matrix.blockDiagonal' (fun i => cliqueCN (s i)) := by
  classical
  let A := (cliqueUnion s).adjMatrix ℝ
  have hd : (cliqueUnion s).degMatrix ℝ = Matrix.diagonal (fun p => (A ^ 2) p p) := by
    simp only [SimpleGraph.degMatrix]
    congr 1
    funext p
    exact (by
      change ((cliqueUnion s).degree p : ℝ) = (A ^ 2) p p
      rw [pow_two, SimpleGraph.adjMatrix_mul_self_apply_self])
  rw [hd]
  change A ^ 2 - Matrix.diagonal (fun p => (A ^ 2) p p) = _
  have hpow : A ^ 2 = Matrix.blockDiagonal'
      (fun i => ((⊤ : SimpleGraph (Fin (s i))).adjMatrix ℝ) ^ 2) := by
    rw [show A = _ from unionAdj s, pow_two, ← Matrix.blockDiagonal'_mul]
    congr 1
    funext i
    rw [pow_two]
  rw [hpow]
  have hdiag :
      Matrix.diagonal (fun p : Σ i, Fin (s i) =>
        (Matrix.blockDiagonal' (fun i => ((⊤ : SimpleGraph (Fin (s i))).adjMatrix ℝ) ^ 2)) p p) =
      Matrix.blockDiagonal' (fun i => Matrix.diagonal
        (fun p => (((⊤ : SimpleGraph (Fin (s i))).adjMatrix ℝ) ^ 2) p p)) := by
    rw [Matrix.blockDiagonal'_diagonal]
    congr 1
    · exact Subsingleton.elim _ _
    · funext ⟨i, p⟩
      exact Matrix.blockDiagonal'_apply_eq _ _ _ _
  rw [hdiag, ← Matrix.blockDiagonal'_sub]
  congr 1
  funext i
  exact topAdj_sq_dropDiagonal _

theorem clique_charpoly (n : ℕ) (hn : 1 ≤ n) :
    (cliqueCN n).charpoly =
      (X - C (((n : ℝ) - 2) * ((n : ℝ) - 1))) * (X - C (-((n : ℝ) - 2))) ^ (n - 1) := by
  let c : ℝ := (n : ℝ) - 2
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec (fun _ => c) (fun _ => 1)
  have heq : cliqueCN n = J - Matrix.scalar (Fin n) c := by
    ext i j
    by_cases h : i = j <;> simp [cliqueCN, allOnes, J, c, Matrix.vecMulVec_apply, Matrix.scalar_apply, h]
  have hdot : (fun _ : Fin n => c) ⬝ᵥ (fun _ : Fin n => (1 : ℝ)) = (n : ℝ) * c := by
    simp [dotProduct]
  rw [heq, Matrix.charpoly_sub_scalar, show J.charpoly =
    X ^ n - ((n : ℝ) * c) • X ^ (n - 1) by
      dsimp only [J]
      rw [Matrix.charpoly_vecMulVec, Fintype.card_fin, hdot]]
  rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.smul_comp, Polynomial.pow_comp,
    Polynomial.X_comp, smul_eq_C_mul]
  have hpow : (X + C c : ℝ[X]) ^ n = (X + C c) * (X + C c) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  change _ = (X - C (c * ((n : ℝ) - 1))) * (X - C (-c)) ^ (n - 1)
  rw [hpow, ← sub_mul, map_neg, sub_neg_eq_add]
  congr 1
  rw [add_sub_assoc, ← map_sub, sub_eq_add_neg]
  have hc : c + -((n : ℝ) * c) = -(c * ((n : ℝ) - 1)) := by ring
  rw [hc, map_neg, ← sub_eq_add_neg]

theorem block_charpoly {k : ℕ} (s : Fin k → ℕ) [DecidableEq (Σ i, Fin (s i))]
    (hs : ∀ i, 1 ≤ s i) :
    (Matrix.blockDiagonal' (fun i => cliqueCN (s i))).charpoly =
      ∏ i, (cliqueCN (s i)).charpoly := by
  let A := Matrix.blockDiagonal' (fun i => cliqueCN (s i))
  have hb : Matrix.BlockTriangular A (Sigma.fst : (Σ i, Fin (s i)) → Fin k) := by
    intro i j h
    rcases i with ⟨a, i⟩
    rcases j with ⟨b, j⟩
    exact Matrix.blockDiagonal'_apply_ne _ _ _ (ne_of_gt h)
  have hsurj : Function.Surjective (Sigma.fst : (Σ i, Fin (s i)) → Fin k) :=
    fun i => ⟨⟨i, ⟨0, by have := hs i; omega⟩⟩, rfl⟩
  change A.charpoly = _
  rw [hb.charpoly]
  have himage : Finset.univ.image (Sigma.fst : (Σ i, Fin (s i)) → Fin k) = Finset.univ := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact hsurj i
  rw [himage]
  apply Finset.prod_congr rfl
  intro i _
  let e : Fin (s i) ≃ {p : (Σ j, Fin (s j)) // p.1 = i} :=
    { toFun := fun j => ⟨⟨i, j⟩, rfl⟩
      invFun := fun p => p.property ▸ p.val.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨j, p⟩, hj⟩
        change j = i at hj
        subst j
        rfl }
  have hM : (A.toSquareBlock Sigma.fst i).submatrix e e = cliqueCN (s i) := by
    ext a b
    change A ⟨i, a⟩ ⟨i, b⟩ = cliqueCN (s i) a b
    exact Matrix.blockDiagonal'_apply_eq (fun j => cliqueCN (s j)) i a b
  rw [← hM]
  exact (Matrix.charpoly_reindex e.symm (A.toSquareBlock Sigma.fst i)).symm

noncomputable def rootMass (p : ℝ[X]) : ℝ := (p.roots.map abs).sum

theorem rootMass_mul (p q : ℝ[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    rootMass (p * q) = rootMass p + rootMass q := by
  simp [rootMass, Polynomial.roots_mul (mul_ne_zero hp hq)]

theorem rootMass_prod {ι : Type} (p : ι → ℝ[X]) (s : Finset ι) (hp : ∀ i, p i ≠ 0) :
    rootMass (∏ i ∈ s, p i) = ∑ i ∈ s, rootMass (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rootMass]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      rootMass_mul _ _ (hp i) (Finset.prod_ne_zero_iff.mpr fun j _ => hp j), ih]

theorem rootMass_clique (n : ℕ) (hn : 1 ≤ n) :
    rootMass (cliqueCN n).charpoly = 2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  rw [clique_charpoly n hn, rootMass_mul _ _ (X_sub_C_ne_zero _)
    (pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp only [rootMass, Polynomial.roots_X_sub_C, Polynomial.roots_pow, Multiset.map_singleton,
    Multiset.sum_singleton, Multiset.map_nsmul, Multiset.sum_nsmul, abs_neg, nsmul_eq_mul]
  by_cases he : n = 1
  · subst n
    norm_num
  have hn2 : 2 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  rw [Nat.cast_sub hn, Nat.cast_one, abs_of_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith),
    abs_of_nonneg (mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith)
      (show 0 ≤ (n : ℝ) - 1 by linarith))]
  ring

private theorem hermitian_energy {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ)
    (h : M.IsHermitian) :
    (if hM : M.IsHermitian then ∑ i, |hM.eigenvalues i| else 0) = rootMass M.charpoly := by
  rw [dite_eq_left h, rootMass, h.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

theorem unionCN_mul {k : ℕ} (s : Fin k → ℕ) [DecidableEq (Σ i, Fin (s i))] :
    (cliqueUnion s).adjMatrix ℝ * (cliqueUnion s).adjMatrix ℝ - (cliqueUnion s).degMatrix ℝ =
      Matrix.blockDiagonal' (fun i => cliqueCN (s i)) := by
  simpa only [pow_two] using unionCN s

theorem union_energy {k : ℕ} (s : Fin k → ℕ) (hs : ∀ i, 1 ≤ s i) :
    cnEnergy (cliqueUnion s) = 2 * ∑ i, ((s i : ℝ) - 1) * ((s i : ℝ) - 2) := by
  let _ : DecidableEq (Σ i, Fin (s i)) := fun x y => Classical.propDecidable (x = y)
  let A := (cliqueUnion s).adjMatrix ℝ
  let D := (cliqueUnion s).degMatrix ℝ
  let M := A ^ 2 - D
  have hA : A.IsHermitian := by
    change A.conjTranspose = A
    exact (cliqueUnion s).isSymm_adjMatrix
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal _
  have h : M.IsHermitian := (hA.pow 2).sub hD
  have he : cnEnergy (cliqueUnion s) = rootMass M.charpoly := by
    unfold cnEnergy
    exact hermitian_energy M h
  have hM : M = Matrix.blockDiagonal' (fun i => cliqueCN (s i)) := by
    change A ^ 2 - D = _
    rw [pow_two]
    exact unionCN_mul s
  rw [he, hM, block_charpoly s hs,
    rootMass_prod _ _ (fun i => (Matrix.charpoly_monic (cliqueCN (s i))).ne_zero), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [rootMass_clique _ (hs i)]
  ring

end CliqueSpectrum
