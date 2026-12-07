-- Prove2me | Theorems.hex_e5.hex_24.Thm_GlobalTheory_CompanionTheory_KUnit_finite_nonunit_places
-- name    : GlobalTheory.CompanionTheory.KUnit.finite_nonunit_places
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:46.477857+00:00
-- url     : https://prove2.me/theorems/e524e560-95d0-5a97-9ad6-c1d9f82ee962
-- title:
--   KUnit: finite nonunit places
-- statement:
--   The KUnit construction uses the finite nonunit places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalUnitIntegralAlmostEverywhere.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalUnitIntegralAlmostEverywhere.lean#L17-L21

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_f1.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalUnitIntegralAlmostEverywhere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KUnit

theorem GlobalTheory.CompanionTheory.KUnit.finite_nonunit_places (K : Type) [Field K] [NumberField K] (κ : Kˣ) :
    {w : PlK K | 1 < w.valuation K (κ : K) ∨ 1 < w.valuation K ((κ⁻¹ : Kˣ) : K)}.Finite := by sorry
