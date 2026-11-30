-- Prove2me | Theorems.hex_dc.hex_19.Thm_GlobalTheory_LocM_Loc_pi_fjN
-- name    : GlobalTheory.LocM.Loc.pi_fjN
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:34:34.280641+00:00
-- url     : https://prove2.me/theorems/dc1997bf-7e2d-55cb-addb-2a94ea3410a0
-- title:
--   Loc: pi fj N
-- statement:
--   The Loc construction uses the pi fj N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L469-L471
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L469-L471

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} {r j p : ℕ} {ι : Type}
variable (L : ι → ModuliIntegralCharts.Loc D r j p)

theorem GlobalTheory.LocM.Loc.pi_fjN (l : ModuliIntegralCharts.PsiT D → ℕ → ℤ) (f : (Loc.pi L).Sec ((Loc.pi L).Lb l)) (v : ι)
    (t : (L v).FJd) (χ : (L v).Chr t) :
    (Loc.pi L).fjN l f ⟨v, t⟩ χ = (L v).fjN l (f v) t χ := by sorry

attribute [defeq] GlobalTheory.LocM.Loc.pi_fjN
