-- Prove2me | Theorems.hex_ff.hex_dc.Thm_GlobalTheory_FrameAway_intAtA_pow
-- name    : GlobalTheory.FrameAway.intAtA_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-11T06:12:00.209205+00:00
-- url     : https://prove2.me/theorems/ffdc12a3-599a-5371-b56d-bd1b603cbc5e
-- title:
--   Frame Away: int At A pow
-- statement:
--   The Frame Away construction uses the int At A pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChainChartFramesBadPrimeCongruentOneOfAdelicAgre.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChainChartFramesBadPrimeCongruentOneOfAdelicAgre.lean#L37-L41

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_cd.hex_a0.Def_Formalism_LocalToGlobal_Columns_QthExistsBound
import Definitions.hex_15.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfComponentZeroUnderPrimeStatement
import Definitions.hex_27.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfAdelicIntegralAtStatement
import Definitions.hex_d5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainChartFramesBadPrimeCongruentOneOfAdelicAgre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameAway
open NumberField IsDedekindDomain Matrix _root_.Formalism.BasicNotions _root_.Formalism.UG _root_.Formalism.L2.Col GlobalTheory.TwU GlobalTheory.TwU.Model
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}

theorem GlobalTheory.FrameAway.intAtA_pow (P : HeightOneSpectrum (𝓞 E)) {a : E ⊗[F] FiniteAdeleRing (𝓞 F) F} (h : IntAtA (F := F) P a) (m : ℕ) :
    IntAtA (F := F) P (a ^ m) := by sorry
