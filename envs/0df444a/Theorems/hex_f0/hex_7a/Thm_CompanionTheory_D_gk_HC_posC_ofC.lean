-- Prove2me | Theorems.hex_f0.hex_7a.Thm_CompanionTheory_D_gk_HC_posC_ofC
-- name    : CompanionTheory.D.gk.HC.posC_ofC
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:21:33.398894+00:00
-- url     : https://prove2.me/theorems/f07a5669-a959-5671-95ef-6662cc8687ce
-- title:
--   HC: pos C of C
-- statement:
--   The HC construction uses the pos C of C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/AdmissibleVectors.lean#L132-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/AdmissibleVectors.lean#L132-L139

import Definitions.hex_1e.hex_7a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
import Definitions.hex_d0.hex_c5.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_AdmissibleVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
open Formalism.BasicNotions.TH (GrpData URep GKMod Mat upq IsKC Eab wtSub hwSub posC)

theorem CompanionTheory.D.gk.HC.posC_ofC {p q : ℕ} {a b : Formalism.BasicNotions.TH.Ix p q} (h : finSumFinEquiv a < finSumFinEquiv b)
    (he : epq p q (finSumFinEquiv a) = epq p q (finSumFinEquiv b)) : posC a b := by sorry
