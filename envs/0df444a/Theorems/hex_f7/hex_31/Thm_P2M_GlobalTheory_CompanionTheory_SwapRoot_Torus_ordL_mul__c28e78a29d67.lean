-- Prove2me | Theorems.hex_f7.hex_31.Thm_P2M_GlobalTheory_CompanionTheory_SwapRoot_Torus_ordL_mul__c28e78a29d67
-- name    : P2M_GlobalTheory_CompanionTheory_SwapRoot_Torus_ordL_mul__c28e78a29d67
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:10:09.784364+00:00
-- url     : https://prove2.me/theorems/f731c3f9-8a4f-53ff-b6cd-fbacf005f2df
-- title:
--   P2 M Global Theory Companion Theory Swap Root Torus ord L mul  c28e78a29d67: P2 M Global Theory Companion Theory Swap Root Torus ord L mul  c28e78a29d67
-- statement:
--   The P2 M Global Theory Companion Theory Swap Root Torus ord L mul  c28e78a29d67 construction uses the P2 M Global Theory Companion Theory Swap Root Torus ord L mul  c28e78a29d67 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionRootDiagonalConj.lean#L166-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionRootDiagonalConj.lean#L166-L170

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionRootDiagonalConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot GlobalTheory.CompanionTheory.SwapRoot.Torus
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem P2M_GlobalTheory_CompanionTheory_SwapRoot_Torus_ordL_mul__c28e78a29d67 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : ordL (x * y) = ordL x + ordL y := by sorry

alias «GlobalTheory».«CompanionTheory».«SwapRoot».«Torus».«ordL_mul'» := P2M_GlobalTheory_CompanionTheory_SwapRoot_Torus_ordL_mul__c28e78a29d67
