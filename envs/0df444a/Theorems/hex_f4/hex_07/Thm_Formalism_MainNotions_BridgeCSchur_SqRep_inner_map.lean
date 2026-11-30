-- Prove2me | Theorems.hex_f4.hex_07.Thm_Formalism_MainNotions_BridgeCSchur_SqRep_inner_map
-- name    : Formalism.MainNotions.BridgeCSchur.SqRep.inner_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:45:43.983005+00:00
-- url     : https://prove2.me/theorems/f40752f4-2130-4104-856f-c7250088c7ca
-- title:
--   Sq Rep: inner map
-- statement:
--   The Sq Rep construction uses the inner map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSchur.lean#L155-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSchur.lean#L155-L158

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSchur
open Formalism.MainNotions.S
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {μ : Measure G} {ρ : G → (H →L[ℂ] H)}

theorem Formalism.MainNotions.BridgeCSchur.SqRep.inner_map (h : SqRep μ ρ) (g : G) (x y : H) : ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ := by sorry
