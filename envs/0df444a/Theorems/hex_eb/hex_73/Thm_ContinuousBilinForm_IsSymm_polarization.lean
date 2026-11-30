-- Prove2me | Theorems.hex_eb.hex_73.Thm_ContinuousBilinForm_IsSymm_polarization
-- name    : ContinuousBilinForm.IsSymm.polarization
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T01:57:33.472995+00:00
-- url     : https://prove2.me/theorems/eb73ba02-3cb4-4d19-b8d0-0220e944a15f
-- title:
--   Continuous Bilin Form Is Symm: polarization
-- statement:
--   Polarization identity: a symmetric continuous bilinear form can be expressed through values
--   it takes on the diagonal.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ContinuousBilinForm.lean#L62-L68

import Definitions.hex_44.hex_23.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F001


/-!
# Continuous bilinear forms
-/


open Module
open scoped Matrix

open ContinuousBilinForm

variable {𝕜 E n : Type*} [NormedAddCommGroup E]



variable [RCLike 𝕜] [NormedSpace 𝕜 E]

variable (f : ContinuousBilinForm 𝕜 E) (b : Basis n 𝕜 E)



variable {f}

theorem ContinuousBilinForm.IsSymm.polarization (x y : E) (hf : f.IsSymm) :
    f x y = (f (x + y) (x + y) - f x x - f y y) / 2 := by sorry
