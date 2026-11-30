-- Prove2me | Theorems.hex_db.hex_eb.Thm_UpperTheory_V_AlgebraTools_regOfDim
-- name    : UpperTheory.V.AlgebraTools.regOfDim
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:26.69855+00:00
-- url     : https://prove2.me/theorems/dbeb9bdb-4b4f-4517-9164-911d651c97d5
-- title:
--   Algebra Tools: reg Of Dim
-- statement:
--   The Algebra Tools construction uses the reg Of Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/RegOfDim.lean#L6-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/RegOfDim.lean#L6-L31

import Mathlib
import Definitions.hex_6e.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RegularLocalRegularSequence_RingKrullDimQuotientSpanSingletonAddOne
import Definitions.hex_84.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_RegOfDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix

theorem UpperTheory.V.AlgebraTools.regOfDim :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (J : Ideal R), J ≠ ⊤ →
      ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ J) → J = ⊥ := by sorry
