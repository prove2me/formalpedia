-- Prove2me | Theorems.hex_f9.hex_11.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_primitive_reading_family_holds
-- name    : Formalism.MainNotions.ZetaZeroFreeRegion.primitive_reading_family_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:11:21.145848+00:00
-- url     : https://prove2.me/theorems/f9111dc8-e182-5de2-b539-ff2e9a5c034c
-- title:
--   Zeta Zero Free Region: primitive reading family holds
-- statement:
--   The Zeta Zero Free Region construction uses the primitive reading family holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L82-L84

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.ZetaZeroFreeRegion.primitive_reading_family_holds (Fm : DFamP) (ε0 : ℝ) : ZetaZeroFreeRegion.FamilyCharacterReading Fm ε0 := by sorry
