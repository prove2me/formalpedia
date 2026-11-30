-- Prove2me | Theorems.hex_fe.hex_9e.Thm_P2M_Formalism_MainNotions_BridgeCPX_UH_mul_exp__8cc4b7973aca
-- name    : P2M_Formalism_MainNotions_BridgeCPX_UH_mul_exp__8cc4b7973aca
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:59:17.340426+00:00
-- url     : https://prove2.me/theorems/fe9e0bce-8b5c-5b37-a3d3-f0674db4267e
-- title:
--   P2 M Formalism Main Notions Bridge CPX UH mul exp  8cc4b7973aca: P2 M Formalism Main Notions Bridge CPX UH mul exp  8cc4b7973aca
-- statement:
--   The P2 M Formalism Main Notions Bridge CPX UH mul exp  8cc4b7973aca construction uses the P2 M Formalism Main Notions Bridge CPX UH mul exp  8cc4b7973aca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCPX.lean#L977-L982
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCPX.lean#L977-L982

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Hm Pc : Matrix (Fin n) (Fin n) ℂ}

theorem P2M_Formalism_MainNotions_BridgeCPX_UH_mul_exp__8cc4b7973aca (hP : IsCay ε Hm Pc) {g X : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ Formalism.QuantumDeterminants.UH Hm)
    (hX : Xᴴ * Hm + Hm * X = 0) (t : ℝ) : g * NormedSpace.exp ((t : ℂ) • X) ∈ Formalism.QuantumDeterminants.UH Hm := by sorry

alias «Formalism».«MainNotions».«BridgeCPX».«UH_mul_exp'» := P2M_Formalism_MainNotions_BridgeCPX_UH_mul_exp__8cc4b7973aca
