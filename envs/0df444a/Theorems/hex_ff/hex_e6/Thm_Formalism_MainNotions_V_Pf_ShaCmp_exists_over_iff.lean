-- Prove2me | Theorems.hex_ff.hex_e6.Thm_Formalism_MainNotions_V_Pf_ShaCmp_exists_over_iff
-- name    : Formalism.MainNotions.V.Pf.ShaCmp.exists_over_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:38:43.718089+00:00
-- url     : https://prove2.me/theorems/ffe66d0d-3ff0-5844-88b6-0817fc000b2a
-- title:
--   Sha Cmp: exists over iff
-- statement:
--   The Sha Cmp construction uses the exists over iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/PrimesOverExistence/Places.lean#L41-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/PrimesOverExistence/Places.lean#L41-L69

import Definitions.hex_78.hex_31.Def_Formalism_ConjugateSelfDual_Statement
import Definitions.hex_03.hex_bd.Def_Formalism_ConjugateSelfDual_StatementRest
import Definitions.hex_2d.hex_8a.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_PrimesOverExistence_Places
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.ShaCmp
variable {K Ω' : Type*} [Field K] [NumberField K] [Field Ω'] [Algebra K Ω'] (A : ValuationSubring Ω')

theorem Formalism.MainNotions.V.Pf.ShaCmp.exists_over_iff : (∃ v : HeightOneSpectrum (𝓞 K), Formalism.ConjugateSelfDual.IsPlaceOver A v) ↔
    ∃ n : ℕ, 0 < n ∧ A.valuation (n : Ω') < 1 := by sorry
