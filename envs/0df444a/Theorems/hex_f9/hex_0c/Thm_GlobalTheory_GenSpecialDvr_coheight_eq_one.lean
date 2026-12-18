-- Prove2me | Theorems.hex_f9.hex_0c.Thm_GlobalTheory_GenSpecialDvr_coheight_eq_one
-- name    : GlobalTheory.GenSpecialDvr.coheight_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:39:49.140324+00:00
-- url     : https://prove2.me/theorems/f90c1748-8b16-51cc-80be-416d320830ee
-- title:
--   Gen Special Dvr: coheight eq one
-- statement:
--   The Gen Special Dvr construction uses the coheight eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalModelGenericSpecialDvr.lean#L20-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalModelGenericSpecialDvr.lean#L20-L75

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_5e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfHomPull
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_a6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelGenericSpecialDvr
import Theorems.hex_1f.hex_4a.Thm_GlobalTheory_Discrepancy_DivOver_IsAt_coheight_eq_one
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobFilt
open GlobalTheory GlobalTheory.GenSpecialDvr
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.GenSpecialDvr.coheight_eq_one (B : GlobalTheory.Vert.Model O) (η : B.X) (hη : IsGenSpecial B η) :
    Order.coheight η = 1 := by sorry
