-- Prove2me | Theorems.hex_fc.hex_08.Thm_GlobalTheory_CompanionTheory_CenTheta_realPart_multiplicative_and_diagonal
-- name    : GlobalTheory.CompanionTheory.CenTheta.realPart_multiplicative_and_diagonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:46:58.094304+00:00
-- url     : https://prove2.me/theorems/fc081619-24da-5789-87c4-998a4f951f2a
-- title:
--   Cen Theta: real Part multiplicative and diagonal
-- statement:
--   The Cen Theta construction uses the real Part multiplicative and diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicRealPartProperties.lean#L15-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicRealPartProperties.lean#L15-L36

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
import Definitions.hex_02.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicRealPartProperties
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
open GlobalTheory.CompanionTheory.CenTheta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CenTheta

theorem GlobalTheory.CompanionTheory.CenTheta.realPart_multiplicative_and_diagonal :
    (∀ (v : Pl) (a b : Jd), finAt v (dg2 a b : G2) = dg2 (Ad3.R.lc v a) (Ad3.R.lc v b)) ∧
    (∀ g h : G2, GL2Classical.realPart (g * h) = GL2Classical.realPart g * GL2Classical.realPart h) ∧
    (∀ a b : Jd, GL2Classical.realPart (dg2 a b : G2) =
      dg2 (RationalIdeles.realPart a) (RationalIdeles.realPart b)) ∧
    (∀ z : Jd, ∃ S : Finset Pl, ∀ v ∉ S, Ad3.R.lc v z ∈ unQ v) := by sorry
