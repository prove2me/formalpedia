-- Prove2me | Theorems.hex_ef.hex_db.Thm_UpperTheory_Lit_Bur_Unitarize_compactSpace_UJ_allPos
-- name    : UpperTheory.Lit.Bur.Unitarize.compactSpace_UJ_allPos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:19:49.545572+00:00
-- url     : https://prove2.me/theorems/efdbbc37-f324-5847-9c4c-61738e8b3b3a
-- title:
--   Unitarize: compact Space UJ all Pos
-- statement:
--   The Unitarize construction uses the compact Space UJ all Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/ContIrredCompactUnitaryGroupRepIsUnitarizable.lean#L84-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/ContIrredCompactUnitaryGroupRepIsUnitarizable.lean#L84-L93

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_a0.hex_1c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_ContIrredCompactUnitaryGroupRepIsUnitarizable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.Unitarize

theorem UpperTheory.Lit.Bur.Unitarize.compactSpace_UJ_allPos (k : ℕ) : CompactSpace (PI.UpqRep.UJ (PI.UpqRep.allPos k)) := by sorry
