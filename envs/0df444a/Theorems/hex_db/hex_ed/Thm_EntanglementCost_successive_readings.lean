-- Prove2me | Theorems.hex_db.hex_ed.Thm_EntanglementCost_successive_readings
-- name    : EntanglementCost.successive_readings
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-13T17:34:26.473781+00:00
-- url     : https://prove2.me/theorems/dbed75e4-8bd0-5631-b856-d36ec4f7496c
-- title:
--   Prescribing every gain in successive readings of a local bit
-- statement:
--   For any pair of states with saving $\Delta=E_C(\rho)+E_C(\sigma)-E_C(\rho\otimes\sigma)>0$, there is one fair flagged state with equal conditional costs. For every list of positive gains summing to $\Delta/2$, Alice can read her bit successively so that both outcomes at step $j$ increase the cost by exactly $g_j$ after every history. The last reading reveals the bit. Forgetting the result of a step preserves its input density matrix. The cost is regularized entanglement of formation, measured in bits.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Theorem 9, p. 13.

import Definitions.hex_fc.hex_2c.Def_ECFlags

open EntanglementCost Nonadditivity Entropy Set Real

theorem EntanglementCost.successive_readings (ρ σ : PairState) (h : 0 < saving ρ σ) :
    ∃ ω : BitState, cost ω.left = cost ω.right ∧
      (∀ gs : List ℝ, (∀ g ∈ gs, 0 < g) → gs.sum = saving ρ σ/2 →
        Schedule (fun s => cost (ω.posterior s)) (1/2) (1/2) gs) ∧
      ∀ {t u v : ℝ}, t ∈ Icc (0:ℝ) 1 → u ∈ Icc (0:ℝ) 1 → v ∈ Icc (0:ℝ) 1 →
        Readout t u v → ∃ q ∈ Ioo (0:ℝ) 1,
          ((1-q : ℝ) : ℂ) • (ω.posterior u).matrix +
            (q : ℂ) • (ω.posterior v).matrix = (ω.posterior t).matrix := by sorry
