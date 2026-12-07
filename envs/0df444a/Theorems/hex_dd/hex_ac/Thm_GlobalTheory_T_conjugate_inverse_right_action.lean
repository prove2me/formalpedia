-- Prove2me | Theorems.hex_dd.hex_ac.Thm_GlobalTheory_T_conjugate_inverse_right_action
-- name    : GlobalTheory.T.conjugate_inverse_right_action
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:03:42.255507+00:00
-- url     : https://prove2.me/theorems/ddac7d4a-89f0-5eaa-905e-8222ff01a650
-- title:
--   T: conjugate inverse right action
-- statement:
--   The T construction uses the conjugate inverse right action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjugateInverseRightActionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjugateInverseRightActionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_57.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjugateInverseRightAction
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_5e.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjugateInverseRightActionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec PositivityTheory.PRW.GKD
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conjugate_inverse_right_action : ∀ {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}, ∀ (o : Op E a) (φ : Sm E a) (h1 : (fun g => star (φ.1 (invA E a g))) ∈ Sm E a) (h2 : (fun g => star ((act (invTOp o) φ).1 (invA E a g))) ∈ Sm E a), act o (⟨fun g => star (φ.1 (invA E a g)), h1⟩ : Sm E a) = ⟨fun g => star ((act (invTOp o) φ).1 (invA E a g)), h2⟩ := by sorry
