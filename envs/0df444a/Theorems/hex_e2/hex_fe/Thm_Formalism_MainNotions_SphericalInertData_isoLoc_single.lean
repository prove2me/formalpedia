-- Prove2me | Theorems.hex_e2.hex_fe.Thm_Formalism_MainNotions_SphericalInertData_isoLoc_single
-- name    : Formalism.MainNotions.SphericalInertData.isoLoc_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:12:53.966323+00:00
-- url     : https://prove2.me/theorems/e2fe0c65-192e-4551-857d-5fdb5f878a52
-- title:
--   Spherical Inert Data: iso Loc single
-- statement:
--   The Spherical Inert Data construction uses the iso Loc single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SphericalInertData.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SphericalInertData.lean#L74-L79

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SphericalInertData
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual Polynomial Filter
variable (D : D7)
variable {D}

theorem Formalism.MainNotions.SphericalInertData.isoLoc_single {a : ℕ} (P : D.naut.CG a) (w : PlE D.host) :
    isoLoc D.nd D.naut [⟨a, P, 1⟩] w = D.naut.locG P w := by sorry
