-- Prove2me | Theorems.hex_ed.hex_39.Thm_LateralTheory_EtaleFoundations_ResSecPf_part2
-- name    : LateralTheory.EtaleFoundations.ResSecPf.part2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:50:34.816261+00:00
-- url     : https://prove2.me/theorems/ed398d65-45d2-5f8e-bdf6-643274161459
-- title:
--   Res Sec Pf: part2
-- statement:
--   The Res Sec Pf construction uses the part2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionInitialShortComplex.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionInitialShortComplex.lean#L90-L93

import Definitions.hex_d5.hex_0e.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionSectionsLocallyExact
import Definitions.hex_6c.hex_2f.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionInitialShortComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ResSecPf
variable (R : Type) [CommRing R]

theorem LateralTheory.EtaleFoundations.ResSecPf.part2 (F : Shv R) (U : Scheme.{0}) : Function.Injective (Sec.map (resι R F) (U := U)) := by sorry
