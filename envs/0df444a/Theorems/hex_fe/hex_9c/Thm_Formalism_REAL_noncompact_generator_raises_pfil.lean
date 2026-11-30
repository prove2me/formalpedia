-- Prove2me | Theorems.hex_fe.hex_9c.Thm_Formalism_REAL_noncompact_generator_raises_pfil
-- name    : Formalism.REAL.noncompact_generator_raises_pfil
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:08:38.265803+00:00
-- url     : https://prove2.me/theorems/fe9c003e-dfb4-4be9-816c-c074ae41737e
-- title:
--   REAL: noncompact generator raises pfil
-- statement:
--   The REAL construction uses the noncompact generator raises pfil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RealPlaceAnalysis/RealPlaceTaylor/NoncompactGeneratorRaisesPfil.lean#L61-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RealPlaceAnalysis/RealPlaceTaylor/NoncompactGeneratorRaisesPfil.lean#L61-L76

import Definitions.hex_39.hex_20.Def_Formalism_RealPlaceAnalysis_StatementU
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_b5.hex_34.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_NoncompactGeneratorRaisesPfil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open Finset
noncomputable section
open Formalism Formalism.REAL
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (ε : Fin n → Bool)
    (E : Fin n → Fin n → Module.End ℂ V) (u : V)

theorem Formalism.REAL.noncompact_generator_raises_pfil (j : ℕ) (a b : Fin n) (hab : ε a ≠ ε b) :
    ∀ x ∈ pfil ε E u j, E a b x ∈ pfil ε E u (j + 1) := by sorry
