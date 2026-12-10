-- Prove2me | Theorems.hex_f0.hex_15.Thm_P2M_GlobalTheory_PDForm_ctr___11b004c5bc04
-- name    : P2M_GlobalTheory_PDForm_ctr___11b004c5bc04
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:15:42.86943+00:00
-- url     : https://prove2.me/theorems/f015aac6-2c67-53fe-9082-8251685c0125
-- title:
--   P2 M Global Theory PDForm ctr   11b004c5bc04: P2 M Global Theory PDForm ctr   11b004c5bc04
-- statement:
--   The P2 M Global Theory PDForm ctr   11b004c5bc04 construction uses the P2 M Global Theory PDForm ctr   11b004c5bc04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationContractionLieDerivativeDeRhamRules.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationContractionLieDerivativeDeRhamRules.lean#L21-L22

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_b4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationContractionLieDerivativeDeRhamRules
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] (v : Derivation R B B)

theorem P2M_GlobalTheory_PDForm_ctr___11b004c5bc04 (ω : Ω[B⁄R]) : ctr v (ι1 ω) = algebraMap B (DR R B) (v.liftKaehlerDifferential ω) := by sorry

alias «GlobalTheory».«PDForm».«ctr_ι» := P2M_GlobalTheory_PDForm_ctr___11b004c5bc04
