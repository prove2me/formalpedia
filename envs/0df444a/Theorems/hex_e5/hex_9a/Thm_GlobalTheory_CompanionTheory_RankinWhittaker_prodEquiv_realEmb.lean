-- Prove2me | Theorems.hex_e5.hex_9a.Thm_GlobalTheory_CompanionTheory_RankinWhittaker_prodEquiv_realEmb
-- name    : GlobalTheory.CompanionTheory.RankinWhittaker.prodEquiv_realEmb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:44.16172+00:00
-- url     : https://prove2.me/theorems/e59afd43-3fbd-5c09-bc93-dded07ce2805
-- title:
--   Rankin Whittaker: prod Equiv real Emb
-- statement:
--   The Rankin Whittaker construction uses the prod Equiv real Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinEulerProduct.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinEulerProduct.lean#L17-L19

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_e7.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinEulerProduct
import Theorems.hex_d6.hex_d7.Thm_GroundTheory_Automorphic_GL2Classical_prodEquiv_realEmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3 Ad3.R
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinWhittaker

theorem GlobalTheory.CompanionTheory.RankinWhittaker.prodEquiv_realEmb (x : GL (Fin 2) ℝ) :
    AdelicGLn.prodEquiv ℚ 2 (realEmb x) = (GL2Classical.realInf x, 1) := by sorry
