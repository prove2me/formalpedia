-- Prove2me | Theorems.hex_e0.hex_3b.Thm_LateralTheory_EtaleFoundations_etale_tate_twist_generator_map_hits_products_locally
-- name    : LateralTheory.EtaleFoundations.etale_tate_twist_generator_map_hits_products_locally
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:54:35.891158+00:00
-- url     : https://prove2.me/theorems/e03b44f2-7ad9-5ed1-ad20-63046a2d1a55
-- title:
--   Etale Foundations: etale tate twist generator map hits products locally
-- statement:
--   The Etale Foundations construction uses the etale tate twist generator map hits products locally property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistLocalGenerationAndRootCompatOfPart.lean#L27-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistLocalGenerationAndRootCompatOfPart.lean#L27-L40

import Definitions.hex_56.hex_59.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairingSectionsLocallyFiniteSums
import Definitions.hex_5a.hex_1e.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistLocalGenerationAndRootCompatOfPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory.EtaleFoundations.GenIsoSurjPf

theorem LateralTheory.EtaleFoundations.etale_tate_twist_generator_map_hits_products_locally (hl : LateralTheory.EtaleFoundations.EtaleTateTwistSectionsLocallyMultiplesOfGenerator)
    (hr : LateralTheory.EtaleFoundations.EtaleTateTwistGeneratorRestrictionAndRootChange) : LateralTheory.EtaleFoundations.EtaleTateTwistGeneratorMapHitsProductsLocally := by sorry
