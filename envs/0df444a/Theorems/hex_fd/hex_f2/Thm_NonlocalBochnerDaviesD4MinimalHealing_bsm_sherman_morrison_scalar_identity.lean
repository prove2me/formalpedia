-- Prove2me | Theorems.hex_fd.hex_f2.Thm_NonlocalBochnerDaviesD4MinimalHealing_bsm_sherman_morrison_scalar_identity
-- name    : NonlocalBochnerDaviesD4MinimalHealing.bsm_sherman_morrison_scalar_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:00:56.314132+00:00
-- url     : https://prove2.me/theorems/fdf21566-1d32-5b22-a4da-750a28011693
-- title:
--   Bsm sherman morrison scalar identity
-- statement:
--   ============================================================================ Theorem 1: Exact Sherman-Morrison Scalar Identity for Global Harmonic Sum Phi Given S_w > 0, Sigma = sum_{j != w} 1/S_j, and Phi = 1/S_w + Sigma (cleared form: S_w * Phi = 1 + S_w * Sigma): Sigma / (1 + S_w * Sigma) = (1 / S_w) * (1 - 1 / (S_w * Phi)). Cleared of denominators: S_w * Sigma * (S_w * Phi) = (1 + S_w * Sigma) * (S_w * Phi - 1). For r-regular graphs with S_x = S_w for all d vertices: S_w * Phi = d. ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlocalBochnerDaviesD4MinimalHealing.bsm_sherman_morrison_scalar_identity` from `lean/NonlocalBochnerDaviesD4MinimalHealing.lean` (`ARR-2026-598NVGA40Z8Z980X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Nonlocal Quantum Bochner-Sherman-Morrison Formula for Davies Graphs, Exponential Hypercube Collapse, Exact D_4 Root-System Curvature, and Minimal Dimension ", AIRR.SCIENCE record ARR-2026-598NVGA40Z8Z980X, https://airr.science/papers/ARR-2026-598NVGA40Z8Z980X/ — lean/NonlocalBochnerDaviesD4MinimalHealing.lean#L43-L48

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem NonlocalBochnerDaviesD4MinimalHealing.bsm_sherman_morrison_scalar_identity (Sw Sig Phi d : Int)
    (hPhi : Sw * Phi = 1 + Sw * Sig) (hreg : Sw * Sig = d - 1) :
    Sw * Sig * (Sw * Phi) = (1 + Sw * Sig) * (Sw * Phi - 1) ∧
    Sw * Phi = d ∧
    Sw * (d - 1) = (d - 1) * Sw := by sorry
