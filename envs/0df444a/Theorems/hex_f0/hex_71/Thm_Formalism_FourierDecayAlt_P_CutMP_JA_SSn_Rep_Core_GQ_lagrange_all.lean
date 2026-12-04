-- Prove2me | Theorems.hex_f0.hex_71.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_lagrange_all
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ.lagrange_all
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:19:28.024482+00:00
-- url     : https://prove2.me/theorems/f071d716-ae22-538f-a1f1-61918469d0e3
-- title:
--   GQ: lagrange all
-- statement:
--   The GQ construction uses the lagrange all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAGQQSSFKap.lean#L15-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAGQQSSFKap.lean#L15-L53

import Definitions.hex_97.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGQQSSFCut
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_22.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferFn
import Definitions.hex_90.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCRadSpSmooth
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_8a.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGQQSSFKap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ.lagrange_all {T : Type} [Fintype T] (K : (T → ℂ) → Prop) (hc : ∀ c : ℂ, K fun _ => c)
    (hadd : ∀ f g, K f → K g → K (f + g)) (hmul : ∀ f g, K f → K g → K (f * g))
    (x : T → ℂ) (hx : K x) (hinj : Function.Injective x) : ∀ f, K f := by sorry
