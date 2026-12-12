-- Prove2me | Theorems.hex_f5.hex_fa.Thm_HypercubeBirkhoffGapV3_hypercube_cross_ratio_weight_invariance_and_rigidity
-- name    : HypercubeBirkhoffGapV3.hypercube_cross_ratio_weight_invariance_and_rigidity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:28:59.755691+00:00
-- url     : https://prove2.me/theorems/f5fa99ff-68a0-55d9-bccd-74bfbf6cc398
-- title:
--   Hypercube cross ratio weight invariance and rigidity: Theorem 2a (Weight Invariance & Universal Hypercube Cross-Ratio Bounds `-4*L <= crossExp <= 4*L`):
-- statement:
--   Theorem 2a (Weight Invariance & Universal Hypercube Cross-Ratio Bounds `-4*L <= crossExp <= 4*L`):
--       1. Source weight `w` cancels identically from EVERY cross-ratio of `A = diag(w) K`.
--       2. For ALL `L : Nat` and ALL `σ, σ', τ, τ' ∈ {-1, 1}^L`:
--          `-4 * L <= hypercubeCrossExp σ σ' τ τ' L <= 4 * L`.
--       3. Exact attainment: at antipodal pairs `σ' = -σ, τ = σ, τ' = -σ`, `hypercubeCrossExp = 4 * L`.
--       4. Exact rigidity (proving strict submaximality for `L >= 2`!):
--          If `hypercubeCrossExp σ σ' τ τ' L = 4 * L`, then for EVERY `j < L`, `σ' j = -σ j`, `τ j = σ j`, and `τ' j = -σ j`!
--          Hence for `L >= 2`, ANY non-antipodal column `γ ∉ {+σ, -σ}` strictly violates maximality (`crossExp < 4*L`)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeBirkhoffGapV3.hypercube_cross_ratio_weight_invariance_and_rigidity` from `src/lean/HypercubeBirkhoffGapV3.lean` (`ARR-2026-1A608PTGTC9XX9JZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels", AIRR.SCIENCE record ARR-2026-1A608PTGTC9XX9JZ, https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/ (DOI: 10.5281/zenodo.24659600) — src/lean/HypercubeBirkhoffGapV3.lean#L438-L518

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem HypercubeBirkhoffGapV3.hypercube_cross_ratio_weight_invariance_and_rigidity
    (L : Nat) (σ σ' τ τ' : Nat → Int)
    (hσ  : ∀ j, j < L → σ j = 1 ∨ σ j = -1)
    (hσ' : ∀ j, j < L → σ' j = 1 ∨ σ' j = -1)
    (hτ  : ∀ j, j < L → τ j = 1 ∨ τ j = -1)
    (hτ' : ∀ j, j < L → τ' j = 1 ∨ τ' j = -1) :
    -- 1. Exact weight cancellation identity for any weights w1, w2 and kernel entries k11, k12, k21, k22
    (∀ w1 w2 k11 k12 k21 k22 : Int,
      (w1 * k11) * (w2 * k22) * (k12 * k21) = (w1 * k12) * (w2 * k21) * (k11 * k22)) ∧
    -- 2. Universal bounds -4*L <= crossExp <= 4*L
    (-4 * (L : Int) ≤ hypercubeCrossExp σ σ' τ τ' L ∧ hypercubeCrossExp σ σ' τ τ' L ≤ 4 * (L : Int)) ∧
    -- 3. Exact antipodal attainment
    hypercubeCrossExp σ (fun j => -σ j) σ (fun j => -σ j) L = 4 * (L : Int) ∧
    -- 4. Rigidity: crossExp = 4*L forces σ' = -σ, τ = σ, τ' = -σ at every coordinate j < L!
    (hypercubeCrossExp σ σ' τ τ' L = 4 * (L : Int) →
      ∀ j, j < L → σ' j = -σ j ∧ τ j = σ j ∧ τ' j = -σ j) := by sorry
