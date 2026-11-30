-- Prove2me | Theorems.hex_ef.hex_dd.Thm_GlobalTheory_T_mirabolic_psi_minus_exact
-- name    : GlobalTheory.T.mirabolic_psi_minus_exact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:18:37.850681+00:00
-- url     : https://prove2.me/theorems/efdd6302-6154-5c46-838b-f743f7a92b81
-- title:
--   T: mirabolic psi minus exact
-- statement:
--   The T construction uses the mirabolic psi minus exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicPsiMinusExactStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicPsiMinusExactStatement.lean#L6-L7

import Mathlib
import Definitions.hex_66.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPsiMinusExact
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_d9.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPsiMinusExactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mirabolic_psi_minus_exact : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.BZMir.Fun.ExPsiMinus k := by sorry
