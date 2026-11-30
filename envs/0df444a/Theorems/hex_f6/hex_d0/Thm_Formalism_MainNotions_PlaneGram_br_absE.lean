-- Prove2me | Theorems.hex_f6.hex_d0.Thm_Formalism_MainNotions_PlaneGram_br_absE
-- name    : Formalism.MainNotions.PlaneGram.br_absE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:30:57.714478+00:00
-- url     : https://prove2.me/theorems/f6d0d793-800e-5d57-817d-420197077008
-- title:
--   Plane Gram: br abs E
-- statement:
--   The Plane Gram construction uses the br abs E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L52-L54

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.PlaneGram.br_absE {r : ℕ} (β : Fin r →₀ ℕ) : absE β = ∑ a, β a := by sorry
