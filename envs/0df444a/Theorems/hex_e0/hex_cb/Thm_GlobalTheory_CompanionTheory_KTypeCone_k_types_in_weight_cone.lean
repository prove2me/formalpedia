-- Prove2me | Theorems.hex_e0.hex_cb.Thm_GlobalTheory_CompanionTheory_KTypeCone_k_types_in_weight_cone
-- name    : GlobalTheory.CompanionTheory.KTypeCone.k_types_in_weight_cone
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:28:46.937436+00:00
-- url     : https://prove2.me/theorems/e0cb4f0c-ac6f-50b8-820f-94da95eb27a1
-- title:
--   KType Cone: k types in weight cone
-- statement:
--   The KType Cone construction uses the k types in weight cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L419-L444
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L419-L444

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTypeCone
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)

theorem GlobalTheory.CompanionTheory.KTypeCone.k_types_in_weight_cone : KTypeGenerationHighest := by sorry
