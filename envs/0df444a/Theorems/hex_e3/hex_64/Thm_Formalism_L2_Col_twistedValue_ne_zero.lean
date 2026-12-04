-- Prove2me | Theorems.hex_e3.hex_64.Thm_Formalism_L2_Col_twistedValue_ne_zero
-- name    : Formalism.L2.Col.twistedValue_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:15:08.07148+00:00
-- url     : https://prove2.me/theorems/e364a5ca-8ed3-5d8e-90c6-db65fb426c48
-- title:
--   Col: twisted Value ne zero
-- statement:
--   The Col construction uses the twisted Value ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CyclotomicIsCyclotomicExtension.lean#L646-L655
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CyclotomicIsCyclotomicExtension.lean#L646-L655

import Mathlib
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host Formalism.FrobeniusOrbits
variable {X : Fields} {Pr : Primes X} {R : Ranks}

theorem Formalism.L2.Col.twistedValue_ne_zero (χ : HChar X.E) (s : ℝ) (v : HeightOneSpectrum (𝓞 X.E)) : χ.valTw s v ≠ 0 := by sorry
