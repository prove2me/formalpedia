-- Prove2me | Theorems.hex_e2.hex_0c.Thm_GlobalTheory_CompanionTheory_ThetaBound_exists_nat_val_lt_one
-- name    : GlobalTheory.CompanionTheory.ThetaBound.exists_nat_val_lt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:32:17.196834+00:00
-- url     : https://prove2.me/theorems/e20c0116-4d44-5c81-a080-3ea18c89ba50
-- title:
--   Theta Bound: exists nat val lt one
-- statement:
--   The Theta Bound construction uses the exists nat val lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedLocalThetaBoundedIntegral.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedLocalThetaBoundedIntegral.lean#L24-L36

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
import Definitions.hex_22.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesisStatement
import Definitions.hex_dc.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionTorusEquivariantStatement
import Definitions.hex_11.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLocalThetaBoundedIntegral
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaBound
open Filter Topology ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.ThetaBound.exists_nat_val_lt_one [CharZero F] : ∃ p : ℕ, p ≠ 0 ∧ valuation F (p : F) < 1 := by sorry
