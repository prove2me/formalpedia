-- Prove2me | Theorems.hex_ea.hex_d5.Thm_UpperTheory_Gal_Mod_towES
-- name    : UpperTheory.Gal.Mod.towES
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:56:11.604489+00:00
-- url     : https://prove2.me/theorems/ead5e94c-8e09-5874-8fdc-269dcf2d26d9
-- title:
--   Mod: tow ES
-- statement:
--   The Mod construction uses the tow ES property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PTowES.lean#L147-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PTowES.lean#L147-L220

import Definitions.hex_39.hex_50.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PlaceData
import Definitions.hex_c7.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_AllHolds
import Definitions.hex_f8.hex_d5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PResClosed
import Definitions.hex_fe.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProperSemiAbelianFamily
import Definitions.hex_99.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PTowES
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et NumberField IsDedekindDomain TensorProduct
open GlobalTheory.GalV (HTower Htot hop galV Splits IsCorrOp IsGalois pullTot galTot galTotRep pullTot_comp)
open UpperTheory.Gal.TranscendenceTraces (Wt trHQ)
open UpperTheory.Gal UpperTheory.Gal.Mod UpperTheory.Gal.Int.Geo
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open UpperTheory.Gal.Mod.EtaleTowerBaseChange

theorem UpperTheory.Gal.Mod.towES :
    ESGen → BCEx → LiesOp → FixDesc → TowES := by sorry
