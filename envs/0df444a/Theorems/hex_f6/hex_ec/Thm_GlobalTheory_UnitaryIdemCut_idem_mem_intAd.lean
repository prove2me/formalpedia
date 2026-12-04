-- Prove2me | Theorems.hex_f6.hex_ec.Thm_GlobalTheory_UnitaryIdemCut_idem_mem_intAd
-- name    : GlobalTheory.UnitaryIdemCut.idem_mem_intAd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:12.429097+00:00
-- url     : https://prove2.me/theorems/f6ec52a1-ad3d-5b91-9efd-d563adcdf9dc
-- title:
--   Unitary Idem Cut: idem mem int Ad
-- statement:
--   The Unitary Idem Cut construction uses the idem mem int Ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdempotentTwistedGroupEndomorphism.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdempotentTwistedGroupEndomorphism.lean#L74-L79

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_ec.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentTwistedGroupEndomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitaryIdemCut
open NumberField IsDedekindDomain Formalism.UG Formalism.L2.DIV
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.UnitaryIdemCut.idem_mem_intAd (a : FiniteAdeleRing (𝓞 F) F) (ha : a * a = a) : a ∈ intAd F := by sorry
