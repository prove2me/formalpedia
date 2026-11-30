-- Prove2me | Theorems.hex_fd.hex_6b.Thm_GlobalTheory_ToricDenomBridge_finrank_le_of_isCMType
-- name    : GlobalTheory.ToricDenomBridge.finrank_le_of_isCMType
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:03:01.271177+00:00
-- url     : https://prove2.me/theorems/fd6b7d1f-a2c4-5136-8692-5841ff1033d4
-- title:
--   Toric Denom Bridge: finrank le of is CMType
-- statement:
--   The Toric Denom Bridge construction uses the finrank le of is CMType property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ClassTermBoundBetaOfToricDenominator.lean#L95-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ClassTermBoundBetaOfToricDenominator.lean#L95-L101

import Mathlib
import Definitions.hex_78.hex_e3.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdCMTypeEmbeddingsRootOfUnityEqOne
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3b.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BoundedDenominatorsOfBeta
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_7d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassTermBoundBetaOfToricDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds
open GlobalTheory GlobalTheory.ToricDenomBridge
variable {R : Ranks} (H : Host R)

theorem GlobalTheory.ToricDenomBridge.finrank_le_of_isCMType {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {φ : I → E →+* ℂ}
    (h : IsCMType φ) : Module.finrank ℚ E ≤ 2 * Fintype.card I := by sorry
