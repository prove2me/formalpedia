-- Prove2me | Theorems.hex_e4.hex_e2.Thm_GlobalTheory_RealPar_TorusWt_flow_eq
-- name    : GlobalTheory.RealPar.TorusWt.flow_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:29:01.38705+00:00
-- url     : https://prove2.me/theorems/e4e237da-b6f9-517f-a867-f3bf3f110d06
-- title:
--   Torus Wt: flow eq
-- statement:
--   The Torus Wt construction uses the flow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/TorusWeightVectorIffCartanWeightVector.lean#L68-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/TorusWeightVectorIffCartanWeightVector.lean#L68-L96

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_18.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TorusWeightVectorIffCartanWeightVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.RealPar Matrix MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.TorusWt
variable {p q n : ℕ}

theorem GlobalTheory.RealPar.TorusWt.flow_eq {T : GrpData p q} (R : DSRep T) {X : Mat p q} (hX : X ∈ upq p q) {v : R.HK.V} {c : ℂ}
    (hv : R.HK.act X v = c • v) : R.U.π (T.expt X) (R.ι v) = Complex.exp c • R.ι v := by sorry
