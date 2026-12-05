-- Prove2me | Theorems.hex_dc.hex_79.Thm_GlobalTheory_HalfAverage_restEmb_add
-- name    : GlobalTheory.HalfAverage.restEmb_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:16:24.450572+00:00
-- url     : https://prove2.me/theorems/dc795514-f3f3-5a7d-96d3-8d19644cca8e
-- title:
--   Half Average: rest Emb add
-- statement:
--   The Half Average construction uses the rest Emb add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/T2SpaceHalfAdelicMatrixAddSubgroup.lean#L94-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/T2SpaceHalfAdelicMatrixAddSubgroup.lean#L94-L95

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_cf.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_T2SpaceHalfAdelicMatrixAddSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HalfAverage
variable {D : D7}

theorem GlobalTheory.HalfAverage.restEmb_add (V W : HSp D) {r : ℕ} (K : Matrix (Fin r) (Fin V.rank) D.host.E) (t t' : Mx D W.rank r) :
    restEmb V W K (t + t') = restEmb V W K t + restEmb V W K t' := by sorry
