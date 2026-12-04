-- Prove2me | Theorems.hex_fa.hex_fb.Thm_GlobalTheory_PhaseReal_finPart_trace
-- name    : GlobalTheory.PhaseReal.finPart_trace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:12:16.215299+00:00
-- url     : https://prove2.me/theorems/fafb8f95-9c77-5cb5-a292-6daa64c01de1
-- title:
--   Phase Real: fin Part trace
-- statement:
--   The Phase Real construction uses the fin Part trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedModelHeisenbergPhaseEqCexpRealPoints.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedModelHeisenbergPhaseEqCexpRealPoints.lean#L89-L92

import Mathlib
import Definitions.hex_c8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerAlong
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_00.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelHeisenbergPhaseEqCexpRealPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.MixedTerm
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.PhaseReal
variable {D : D7}

theorem GlobalTheory.PhaseReal.finPart_trace {m n : ℕ} (P : Matrix (Fin n) (Fin m) (AE D)) (κ : Mx D m n)
    (hκ : κ.map (finPart D) = 0) : finPart D (Matrix.trace (P * κ)) = 0 := by sorry
