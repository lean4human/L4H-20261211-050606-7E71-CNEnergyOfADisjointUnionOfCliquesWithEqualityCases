import Mathlib

open Classical in
/-- Source: $E_{CN}(H)=\sum_i|\lambda_i(\mathrm{CN}(H))|$, $\mathrm{CN}(H)=A^2-D$. -/
noncomputable def cnEnergy {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  if h : ((G.adjMatrix ℝ) ^ 2 - G.degMatrix ℝ).IsHermitian then ∑ i, |h.eigenvalues i| else 0

/-- Source: $B(n)=E_{CN}(K_n)=2(n-1)(n-2)$. -/
noncomputable def Bcomp (n : ℝ) : ℝ := 2 * (n - 1) * (n - 2)

/-- Disjoint union $K_{s_0}\sqcup\cdots\sqcup K_{s_{k-1}}$: vertices $(i,a)$ with $a<s_i$;
distinct vertices are adjacent iff they lie in the same component. -/
def cliqueUnion {k : ℕ} (s : Fin k → ℕ) : SimpleGraph (Σ i : Fin k, Fin (s i)) where
  Adj p q := p.1 = q.1 ∧ p ≠ q
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

def wishpool_target_prop : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ s : Fin k → ℕ, (∀ i, 1 ≤ s i) →
    cnEnergy (cliqueUnion s) = 2 * ∑ i, ((s i : ℝ) - 1) * ((s i : ℝ) - 2) ∧
    2 * ∑ i, ((s i : ℝ) - 1) * ((s i : ℝ) - 2) ≤ Bcomp ((∑ i, s i : ℕ) : ℝ) ∧
    (2 * ∑ i, ((s i : ℝ) - 1) * ((s i : ℝ) - 2) = Bcomp ((∑ i, s i : ℕ) : ℝ) ↔
      k = 1 ∨ (k = 2 ∧ ∀ i, s i = 1))
