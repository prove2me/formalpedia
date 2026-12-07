-- Prove2me | Theorems.hex_de.hex_e7.Thm_GlobalTheory_CompanionTheory_FexTheta_Stab_split_datum_unit_coordinate
-- name    : GlobalTheory.CompanionTheory.FexTheta.Stab.split_datum_unit_coordinate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:49:31.32179+00:00
-- url     : https://prove2.me/theorems/dee719ca-d55e-5d93-8a00-23d5112d5d73
-- title:
--   Stab: split datum unit coordinate
-- statement:
--   The Stab construction uses the split datum unit coordinate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteNormOneUnitsTrivialValuation.lean#L88-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteNormOneUnitsTrivialValuation.lean#L88-L93

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_70.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaValueIndicator
import Definitions.hex_db.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralBasisLocalIntegrality
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_3c.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteNormOneUnitsTrivialValuation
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
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.Stab
variable {K : Type} [Field K] [NumberField K]
variable {c : HeckeCharacter K} {v : Pl}

theorem GlobalTheory.CompanionTheory.FexTheta.Stab.split_datum_unit_coordinate (w₁ w₂ : PlK K) [w₁.asIdeal.LiesOver v.asIdeal] [w₂.asIdeal.LiesOver v.asIdeal]
    (Φ : Qv v × Qv v → ℂ) (κ : Kˣ) (h : dg1 v w₁ (κ : K) ≠ 0) :
    ((k1 (LM.sp (c := c) w₁ w₂ Φ) κ : (Qv v)ˣ) : Qv v) = dg1 v w₁ (κ : K) := by sorry
