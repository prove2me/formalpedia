-- Prove2me | Theorems.hex_e9.hex_24.Thm_GlobalTheory_CompanionTheory_QL_SphLaw_diag_ne_zero
-- name    : GlobalTheory.CompanionTheory.QL.SphLaw.diag_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T11:56:04.137809+00:00
-- url     : https://prove2.me/theorems/e9244ce8-887b-446d-b17b-da460dce24f5
-- title:
--   Sph Law: diag ne zero
-- statement:
--   The Sph Law construction uses the diag ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SphericalFunctionInvarianceProperties.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SphericalFunctionInvarianceProperties.lean#L22-L27

import Mathlib
import Definitions.hex_55.hex_e3.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InstBorelGL
import Definitions.hex_b8.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalFieldUniformizerNormPropertiesStatement
import Definitions.hex_6d.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeneralLinearIntegralCompactOpenStatement
import Definitions.hex_7f.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IwasawaDecompositionUpperTriangularStatement
import Definitions.hex_58.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SphericalFunctionInvarianceProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.QL
open scoped ComplexConjugate ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QL GlobalTheory.CompanionTheory.QL.SphLaw

theorem GlobalTheory.CompanionTheory.QL.SphLaw.diag_ne_zero {F : Type} [Field F] {c : ℕ} (b : GL (Fin c) F)
    (hb : (b : Matrix (Fin c) (Fin c) F).BlockTriangular id) (i : Fin c) :
    (b : Matrix (Fin c) (Fin c) F) i i ≠ 0 := by sorry
