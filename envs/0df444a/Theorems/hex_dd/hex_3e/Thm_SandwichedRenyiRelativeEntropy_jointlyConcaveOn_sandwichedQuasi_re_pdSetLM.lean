-- Prove2me | Theorems.hex_dd.hex_3e.Thm_SandwichedRenyiRelativeEntropy_jointlyConcaveOn_sandwichedQuasi_re_pdSetLM
-- name    : SandwichedRenyiRelativeEntropy.jointlyConcaveOn_sandwichedQuasi_re_pdSetLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:29:24.163344+00:00
-- url     : https://prove2.me/theorems/dd3e9a4a-07a4-54db-b165-721656b5b167
-- title:
--   Sandwiched Renyi Relative Entropy: jointly Concave On sandwiched Quasi re pd Set LM
-- statement:
--   Joint concavity of `(ρ, σ) ↦ Re Q_α(ρ‖σ)` on `pdSetLM × pdSetLM` for `1/2 ≤ α < 1`
--   (linear endomorphisms). The proof fixes the variational optimizer at the convex
--   combination and bounds the endpoint quasi-relative entropies by the fixed-optimizer
--   functional. Concavity of its sigma term and linearity of its rho term give the required
--   concavity inequality, with equality at the convex combination.
--
--   Source: arXiv:1306.5358v3, Proposition 3 (concavity part), p.2.
--   Source: this paper, arXiv:2607.05492v1, joint concavity of the quasi-relative entropy in
--   §4.D, p.31 (the displayed theorem).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/JointConvexityLinear.lean#L517-L580
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/JointConvexityLinear.lean#L517-L580

import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
import Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open LiebAndoTrace GeneralizedPerspectiveFunction
open scoped MatrixOrder
universe u₃
variable {ℋ : Type u₃} [Qudit ℋ]
variable [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.jointlyConcaveOn_sandwichedQuasi_re_pdSetLM {α : ℝ} (hα_ge : 1 / 2 ≤ α) (hα_lt : α < 1) :
    JointlyConcaveOn pdSetLM pdSetLM (fun ρ σ : L ℋ => (sandwichedQuasi α ρ σ).re) := by sorry
