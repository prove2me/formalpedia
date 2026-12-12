-- Prove2me | Theorems.hex_dd.hex_c2.Thm_MindUploadOpen_HeterogeneousStability_lds_global_stability_question
-- name    : MindUploadOpen.HeterogeneousStability.lds_global_stability_question
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:24:03.486328+00:00
-- url     : https://prove2.me/theorems/ddc2ab7e-59d8-54a2-bc1d-3cee0c86ca5f
-- title:
--   Open Conjecture 1: does diagonal stability imply global asymptotic stability under heterogeneous leak rates?
-- statement:
--   The conjecture is that for arbitrary positive leak rates, a real coupling matrix, and constant input, if $W-D$ is Lyapunov diagonally stable, then there is a unique equilibrium in the whole real state space and it is globally asymptotically stable on the source's activity region. Commutativity of the leak and coupling matrices is not assumed.
-- source:
--   William Retnaraj, Simone Betteti, Alexander Davydov, Francesco Bullo, and Jorge Cortés, Timescale Limits of Linear-Threshold Networks, arXiv:2604.16710v1, 17 April 2026, https://arxiv.org/html/2604.16710v1 . Section III, Conjecture 1 and the unresolved portion of Problem 1; Sections VII and VIII explicitly leave the full LTN stability question open. The domain X is fixed in Section III. Simone Betteti, William Retnaraj, Alexander Davydov, Jorge Cortés, and Francesco Bullo, Competition, stability, and functionality in excitatory-inhibitory neural circuits, arXiv:2512.05252v2, 3 June 2026, https://arxiv.org/html/2512.05252v2 . Section 3.2.2 Conjecture 1 explicitly states GAS on X for the broader firing-rate model; this mission fixes the saturated activation c(z)=max(0,min(z,1)) as in the 2026 LTN paper. This is not an assertion of GAS on all R^n, nor a formalization of a known linearized or commuting-dissipation result.

import Definitions.hex_93.hex_ec.Def_MOP_HeterogeneousStability

open MindUploadOpen.HeterogeneousStability

theorem MindUploadOpen.HeterogeneousStability.lds_global_stability_question
    (n : ℕ) (hn : 0 < n) (W : Matrix (Fin n) (Fin n) ℝ) (d u : State n)
    (hd : PositiveLeak d) (hLDS : DiagonallyStable (driftMatrix W d)) :
    ∃ e : State n,
      (∀ y : State n, rateField W d u y = 0 ↔ y = e) ∧
      GloballyAsymptoticallyStableOn (rateBox d) (rateField W d u) e := by sorry
