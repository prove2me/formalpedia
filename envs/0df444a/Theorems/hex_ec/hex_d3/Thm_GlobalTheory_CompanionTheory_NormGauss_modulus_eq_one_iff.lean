-- Prove2me | Theorems.hex_ec.hex_d3.Thm_GlobalTheory_CompanionTheory_NormGauss_modulus_eq_one_iff
-- name    : GlobalTheory.CompanionTheory.NormGauss.modulus_eq_one_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:20:40.830359+00:00
-- url     : https://prove2.me/theorems/ecd36267-b9e4-5986-94ed-39e083448a91
-- title:
--   Norm Gauss: modulus eq one iff
-- statement:
--   The Norm Gauss construction uses the modulus eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulIntInd.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulIntInd.lean#L35-L43

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
import Theorems.hex_66.hex_b1.Thm_GroundTheory_LocalField_modulus_eq_one_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormGauss
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem GlobalTheory.CompanionTheory.NormGauss.modulus_eq_one_iff {x : K} (hx : x ≠ 0) : modulus x = 1 ↔ ord x = 0 := by sorry
