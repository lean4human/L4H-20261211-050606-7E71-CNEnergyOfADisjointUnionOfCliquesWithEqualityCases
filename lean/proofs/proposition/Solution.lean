import Target
import Clique.Spectral
import Clique.Bound

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk s hs
  exact ⟨CliqueSpectrum.union_energy s hs, clique_bound_with_equality hk s hs⟩
