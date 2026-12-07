-- Prove2me | Theorems.hex_fb.hex_6c.Thm_GlobalTheory_SkewLocDual_isIntegral_conj
-- name    : GlobalTheory.SkewLocDual.isIntegral_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:00:06.561535+00:00
-- url     : https://prove2.me/theorems/fb6cfdf2-4ef1-5d82-85fd-2c541860b5c0
-- title:
--   Skew Loc Dual: is Integral conj
-- statement:
--   The Skew Loc Dual construction uses the is Integral conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewSelfDualLatticeLocalisedAtPlace.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewSelfDualLatticeLocalisedAtPlace.lean#L39-L40

import Mathlib
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_c5.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqAdeleSupportedAtFinitePlaceOfSupportedAt
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralPointsIndicatorIsVacuum
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_34.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrAt
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_96.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewSelfDualLatticeLocalisedAtPlace
import Theorems.hex_f0.hex_98.Thm_GlobalTheory_HermDen_isIntegral_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix GlobalTheory.VacAny
open GlobalTheory GlobalTheory.SkewLocDual
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SkewLocDual.isIntegral_conj (σ : E →ₐ[F] E) (o : 𝓞 E) : IsIntegral ℤ (σ (o : E)) := by sorry
