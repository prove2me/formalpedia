-- Prove2me | Theorems.hex_ec.hex_30.Thm_LateralTheory_EtaleFoundations_mu_root_relation_submodule_etale_locally_zero_of_root_lists
-- name    : LateralTheory.EtaleFoundations.mu_root_relation_submodule_etale_locally_zero_of_root_lists
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:33:22.988412+00:00
-- url     : https://prove2.me/theorems/ec300599-1e2e-5f53-a7cb-4df3a8d38b97
-- title:
--   Etale Foundations: mu root relation submodule etale locally zero of root lists
-- statement:
--   The Etale Foundations construction uses the mu root relation submodule etale locally zero of root lists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsEtaleMonoMuTwistQuotientOfRootListsLocally.lean#L10-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsEtaleMonoMuTwistQuotientOfRootListsLocally.lean#L10-L30

import Definitions.hex_a9.hex_8d.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistQuotientOfLocalCriterionAn
import Definitions.hex_f9.hex_f6.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistQuotientOfRootListsLocally
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.mu_root_relation_submodule_etale_locally_zero_of_root_lists (h : MuRootListProductOneSumEtaleLocallyZero) : MuRootRelationSubmoduleEtaleLocallyZero := by sorry
