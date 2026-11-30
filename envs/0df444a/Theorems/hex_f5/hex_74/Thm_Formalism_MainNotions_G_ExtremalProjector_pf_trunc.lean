-- Prove2me | Theorems.hex_f5.hex_74.Thm_Formalism_MainNotions_G_ExtremalProjector_pf_trunc
-- name    : Formalism.MainNotions.G.ExtremalProjector.pf_trunc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:33:02.27629+00:00
-- url     : https://prove2.me/theorems/f5742fc8-d51f-5a5f-898b-ad1672db417f
-- title:
--   Extremal Projector: pf trunc
-- statement:
--   The Extremal Projector construction uses the pf trunc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/PfTrunc.lean#L44-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/PfTrunc.lean#L44-L61

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
import Definitions.hex_96.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_PfTrunc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.G.ExtremalProjector.pf_trunc {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {n : ℕ}
    (E : GLOps n K V) (hE : IsGLRep E) (a b : Fin n) (hab : a ≠ b) (c T T' : ℕ)
    (hT : Module.finrank K V ≤ T) (hT' : Module.finrank K V ≤ T') : pf E a b c T = pf E a b c T' := by sorry
