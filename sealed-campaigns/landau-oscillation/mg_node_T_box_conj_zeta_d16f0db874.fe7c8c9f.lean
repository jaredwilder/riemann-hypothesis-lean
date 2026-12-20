import Mathlib

theorem mg_node_T_box_conj_zeta_d16f0db874  : ∀ s : ℂ, riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  (expose_names; exact riemannZeta_conj s)
