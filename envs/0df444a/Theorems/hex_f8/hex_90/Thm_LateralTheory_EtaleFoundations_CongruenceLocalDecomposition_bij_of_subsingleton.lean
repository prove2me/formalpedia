-- Prove2me | Theorems.hex_f8.hex_90.Thm_LateralTheory_EtaleFoundations_CongruenceLocalDecomposition_bij_of_subsingleton
-- name    : LateralTheory.EtaleFoundations.CongruenceLocalDecomposition.bij_of_subsingleton
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:38:38.579606+00:00
-- url     : https://prove2.me/theorems/f89090ee-dc5e-5a0e-9b31-01348f4824e6
-- title:
--   Congruence Local Decomposition: bij of subsingleton
-- statement:
--   The Congruence Local Decomposition construction uses the bij of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/StrictHenselianAcyclic.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/StrictHenselianAcyclic.lean#L74-L76

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6a.hex_06.Def_Development_EtaleCohomology_TateTwists_EtaleChapterCThree
import Definitions.hex_4d.hex_28.Def_Development_EtaleCohomology_TateTwists_EtaleChapterCTwo
import Definitions.hex_c8.hex_9e.Def_Development_EtaleCohomology_TateTwists_FinitaryBaseChangeInjective
import Definitions.hex_5b.hex_d2.Def_Development_EtaleCohomology_TateTwists_FinitaryFilteredColimit
import Definitions.hex_a5.hex_98.Def_Development_EtaleCohomology_TateTwists_FinitaryLowerBound
import Definitions.hex_d2.hex_a5.Def_Development_EtaleCohomology_TateTwists_StrictHenselianEtaleSection
import Definitions.hex_ac.hex_86.Def_Development_EtaleCohomology_TateTwists_EtaleChapterAFive
import Definitions.hex_cd.hex_50.Def_Development_EtaleCohomology_TateTwists_StrictHenselianAcyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.CongruenceLocalDecomposition

theorem LateralTheory.EtaleFoundations.CongruenceLocalDecomposition.bij_of_subsingleton {α β : Type*} [Zero α] (f : α → β) (ha : Subsingleton α) (hb : Subsingleton β) :
    Function.Bijective f := by sorry
