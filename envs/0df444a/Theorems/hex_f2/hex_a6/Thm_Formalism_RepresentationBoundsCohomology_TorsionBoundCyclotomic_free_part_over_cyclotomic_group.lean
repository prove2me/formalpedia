-- Prove2me | Theorems.hex_f2.hex_a6.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_free_part_over_cyclotomic_group
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.free_part_over_cyclotomic_group
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:40:29.346579+00:00
-- url     : https://prove2.me/theorems/f2a6ea58-3d20-46b0-8c6a-322eb6e8e3f8
-- title:
--   Torsion Bound Cyclotomic: free part over cyclotomic group
-- statement:
--   The Torsion Bound Cyclotomic construction uses the free part over cyclotomic group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/CorrectedHypothesisWConsequences.lean#L37-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/CorrectedHypothesisWConsequences.lean#L37-L37

import Definitions.hex_c5.hex_42.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FiltPow
import Definitions.hex_63.hex_71.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbation
import Definitions.hex_b7.hex_4a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_InjectivityPassesToCompletion
import Definitions.hex_d5.hex_36.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CycLen
import Definitions.hex_ee.hex_ac.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_H2KilledByTateDuality
import Definitions.hex_f4.hex_4e.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FrobeniusPowerCongruenceHolds
import Definitions.hex_8d.hex_36.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbationStatement
import Definitions.hex_12.hex_77.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_GeomFact
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
import Definitions.hex_f9.hex_2b.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MapmapSubOne
import Definitions.hex_fd.hex_3c.Def_Formalism_WachLatticeTwists_HodgeTateChains_CorrectedHypothesisWConsequences
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.free_part_over_cyclotomic_group : StatFreeGm' ∧ StatFreeKTop := by sorry
