-- Prove2me | Theorems.hex_f7.hex_58.Thm_GlobalTheory_T_mirabolic_unipotent_le_parabolic
-- name    : GlobalTheory.T.mirabolic_unipotent_le_parabolic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:53:59.114166+00:00
-- url     : https://prove2.me/theorems/f758ab6e-62a3-52ea-b1cb-21a6e364d4a4
-- title:
--   T: mirabolic unipotent le parabolic
-- statement:
--   The T construction uses the mirabolic unipotent le parabolic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicUnipotentLeParabolicStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicUnipotentLeParabolicStatement.lean#L8-L9

import Mathlib
import Definitions.hex_f7.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicUnipotentLeParabolic
import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_b0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicUnipotentLeParabolicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibPhi Topology
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mirabolic_unipotent_le_parabolic : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (m j : ℕ), MirUin k (m + j) ≤ MirabolicParabolic k m j := by sorry
