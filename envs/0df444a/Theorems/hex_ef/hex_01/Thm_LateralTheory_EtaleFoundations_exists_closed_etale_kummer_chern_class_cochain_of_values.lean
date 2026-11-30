-- Prove2me | Theorems.hex_ef.hex_01.Thm_LateralTheory_EtaleFoundations_exists_closed_etale_kummer_chern_class_cochain_of_values
-- name    : LateralTheory.EtaleFoundations.exists_closed_etale_kummer_chern_class_cochain_of_values
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:30:32.517241+00:00
-- url     : https://prove2.me/theorems/ef0162c1-2e74-5eb9-afea-48d65d3af0a9
-- title:
--   Etale Foundations: exists closed etale kummer chern class cochain of values
-- statement:
--   The Etale Foundations construction uses the exists closed etale kummer chern class cochain of values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsEtaleKummerChernClassCochainOfDegreeValues.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsEtaleKummerChernClassCochainOfDegreeValues.lean#L73-L77

import Definitions.hex_7b.hex_f4.Def_Development_EtaleCohomology_TateTwists_FirstChernSpecOfRepresentative
import Definitions.hex_2a.hex_fd.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleKummerChernClassCochainOfDegreeValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.exists_closed_etale_kummer_chern_class_cochain_of_values (hmk : EvMk) (h1 : ExistsNaturalEtaleKummerChernClassDegreeOneValue) (h2 : ExistsNaturalEtaleKummerChernClassDegreeTwoValue) (hd : EtaleKummerChernClassCochainIsCocycle) :
    LateralTheory.EtaleFoundations.first_chern_class_exists := by sorry
