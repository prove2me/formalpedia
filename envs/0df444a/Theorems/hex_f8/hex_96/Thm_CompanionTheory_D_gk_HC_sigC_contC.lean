-- Prove2me | Theorems.hex_f8.hex_96.Thm_CompanionTheory_D_gk_HC_sigC_contC
-- name    : CompanionTheory.D.gk.HC.sigC_contC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:41:12.182193+00:00
-- url     : https://prove2.me/theorems/f8961c76-a424-59a4-a925-efae2284b455
-- title:
--   HC: sig C cont C
-- statement:
--   The HC construction uses the sig C cont C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/PCDesc.lean#L269-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/PCDesc.lean#L269-L309

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_8c.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_DjCurveA
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_1e.hex_7a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH (GrpData URep GKMod)

theorem CompanionTheory.D.gk.HC.sigC_contC {p q : ℕ} {T : GrpData p q} (πU : URep T) {j : ℕ} {σ : Matrix (Fin (p + q)) (Fin (p + q)) ℂ → (πU.H →L[ℂ] πU.H)}
    (hσ : ∀ x, σ (rx (covC T x)) = ((((T.sq x : ℂˣ) : ℂ))⁻¹ ^ j) • πU.π x) (v : πU.H) :
    ContinuousOn (fun g => σ g v) (Formalism.MainNotions.S.UJset (epq p q)) := by sorry
