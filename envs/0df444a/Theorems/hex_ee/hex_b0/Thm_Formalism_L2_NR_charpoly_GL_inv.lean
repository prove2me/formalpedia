-- Prove2me | Theorems.hex_ee.hex_b0.Thm_Formalism_L2_NR_charpoly_GL_inv
-- name    : Formalism.L2.NR.charpoly_GL_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:22:19.960758+00:00
-- url     : https://prove2.me/theorems/eeb0b13f-e4cc-5169-9e15-75697f24fbf3
-- title:
--   NR: charpoly GL inv
-- statement:
--   The NR construction uses the charpoly GL inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ValLeOneOfIsIntegral.lean#L130-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ValLeOneOfIsIntegral.lean#L130-L134

import Definitions.hex_e8.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RhoDefs
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_d5.hex_87.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ValLeOneOfIsIntegral
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual NumberField IsDedekindDomain Polynomial
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.NR
variable {K : Type} [Field K]

theorem Formalism.L2.NR.charpoly_GL_inv {n : ℕ} (g : GL (Fin n) K) (s : Multiset K)
    (hs : (g : Matrix (Fin n) (Fin n) K).charpoly = (s.map fun μ => X - C μ).prod) :
    ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).charpoly = (s.map fun μ => X - C μ⁻¹).prod := by sorry
