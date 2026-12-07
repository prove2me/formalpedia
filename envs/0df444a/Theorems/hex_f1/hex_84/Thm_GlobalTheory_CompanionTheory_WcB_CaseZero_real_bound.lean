-- Prove2me | Theorems.hex_f1.hex_84.Thm_GlobalTheory_CompanionTheory_WcB_CaseZero_real_bound
-- name    : GlobalTheory.CompanionTheory.WcB.CaseZero.real_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:02:36.570288+00:00
-- url     : https://prove2.me/theorems/f18418ef-54cf-5336-805e-bdb4818100e4
-- title:
--   Case Zero: real bound
-- statement:
--   The Case Zero construction uses the real bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilWhittakerIntegrableQuadratic.lean#L28-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilWhittakerIntegrableQuadratic.lean#L28-L49

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_a6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerBoundQuadraticExtensionStatement
import Definitions.hex_25.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerSupportQuadraticExtensionStatement
import Definitions.hex_2f.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilCharacterTwistNontrivialGaloisStatement
import Definitions.hex_12.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerGaloisConjugateStatement
import Definitions.hex_ae.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerNontrivialGaloisIntegralStatement
import Definitions.hex_fc.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactTranslateEntriesBoundedStatement
import Definitions.hex_19.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenNormImageUnitsStatement
import Definitions.hex_66.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormImageNeighbourhoodEventuallyStatement
import Definitions.hex_7a.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerContinuityQuadraticExtensionStatement
import Definitions.hex_be.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerMeasureIndependenceStatement
import Definitions.hex_3d.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerIntegrableQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WcB GlobalTheory.CompanionTheory.WcB.CaseZero

theorem GlobalTheory.CompanionTheory.WcB.CaseZero.real_bound {X Y a b δ M S P : ℝ} (hX : 0 < X) (hY : 0 < Y) (ha : 0 < a) (hb : 0 < b)
    (hδ : δ = a * b) (hbM : b ≤ M) (hP0 : 0 ≤ P) (hPS : P ≤ S) :
    (X * Y * δ) ^ (1 / 2 : ℝ) * (Y * a)⁻¹ * P ≤ δ ^ (1 / 2 : ℝ) * δ⁻¹ * M * S * (X / Y) ^ (1 / 2 : ℝ) := by sorry
