-- Prove2me | Theorems.hex_ed.hex_8d.Thm_UpperTheory_V_Af_Smo_eigMap
-- name    : UpperTheory.V.Af.Smo.eigMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:37:41.434594+00:00
-- url     : https://prove2.me/theorems/ed8d330e-1bbb-5515-9147-728344abdbc6
-- title:
--   Smo: eig Map
-- statement:
--   The Smo construction uses the eig Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SmoothRepresentationsGL/EigMap.lean#L53-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SmoothRepresentationsGL/EigMap.lean#L53-L81

import Mathlib
import Definitions.hex_8d.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_ExistsCombComb
import Definitions.hex_33.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_EigMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (whittaker)
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin pLoc sFin sLoc)
open UpperTheory.V UpperTheory.V.Af.Smo
open UpperTheory.V.TR (Rinf Lie chart infGL pInf sInf toL lmul oneL invSet CuspSub)
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff Topology
open GroundTheory.Automorphic.FourierWhittaker

theorem UpperTheory.V.Af.Smo.eigMap :
    UpperTheory.V.Af.Smo.ChartCont → UpperTheory.V.Af.Smo.EigMap := by sorry
