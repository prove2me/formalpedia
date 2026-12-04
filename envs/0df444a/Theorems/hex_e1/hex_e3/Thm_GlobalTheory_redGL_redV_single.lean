-- Prove2me | Theorems.hex_e1.hex_e3.Thm_GlobalTheory_redGL_redV_single
-- name    : GlobalTheory.redGL_redV_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:38:47.160227+00:00
-- url     : https://prove2.me/theorems/e1e389ff-d1cf-5921-8ba1-2817e3337196
-- title:
--   Global Theory: red GL red V single
-- statement:
--   The Global Theory construction uses the red GL red V single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralGlReductionModPrime.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralGlReductionModPrime.lean#L34-L43

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_ff.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E] {n : ℕ}

theorem GlobalTheory.redGL_redV_single (P : HeightOneSpectrum (𝓞 E)) (j : Fin n) :
    redV P (Pi.single j 1 : Sp E n) = Pi.single j 1 := by sorry
