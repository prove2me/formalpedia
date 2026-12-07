-- Prove2me | Theorems.hex_e8.hex_9a.Thm_GlobalTheory_CompanionTheory_GL2Factorization_IwasawaCoord_continuous_diagonal_real_torus
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.IwasawaCoord.continuous_diagonal_real_torus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:34.140484+00:00
-- url     : https://prove2.me/theorems/e89a8eec-da42-5e75-b878-71396c01684a
-- title:
--   Iwasawa Coord: continuous diagonal real torus
-- statement:
--   The Iwasawa Coord construction uses the continuous diagonal real torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousIwasawaRealParametrization.lean#L21-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousIwasawaRealParametrization.lean#L21-L39

import Mathlib
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_b7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightUnits
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_bf.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousIwasawaRealParametrization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.IwasawaCoord

theorem GlobalTheory.CompanionTheory.GL2Factorization.IwasawaCoord.continuous_diagonal_real_torus :
    Continuous (fun q : ℝˣ × ℝˣ => (dg2 q.1 q.2 : GL (Fin 2) ℝ)) := by sorry
