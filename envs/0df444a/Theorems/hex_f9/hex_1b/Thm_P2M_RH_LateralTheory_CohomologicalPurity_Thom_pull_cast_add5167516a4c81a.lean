-- Prove2me | Theorems.hex_f9.hex_1b.Thm_P2M_RH_LateralTheory_CohomologicalPurity_Thom_pull_cast_add5167516a4c81a
-- name    : P2M_RH_LateralTheory_CohomologicalPurity_Thom_pull_cast_add5167516a4c81a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:44:33.989684+00:00
-- url     : https://prove2.me/theorems/f91ba51d-afc6-4dba-b9c7-0b11f8bb0dcb
-- title:
--   P2 M RH Lateral Theory Cohomological Purity Thom pull cast add5167516a4c81a: P2 M RH Lateral Theory Cohomological Purity Thom pull cast add5167516a4c81a
-- statement:
--   The P2 M RH Lateral Theory Cohomological Purity Thom pull cast add5167516a4c81a construction uses the P2 M RH Lateral Theory Cohomological Purity Thom pull cast add5167516a4c81a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauResPf.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauResPf.lean#L8-L11

import Definitions.hex_c7.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauPf
import Definitions.hex_5e.hex_fd.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauResPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem P2M_RH_LateralTheory_CohomologicalPurity_Thom_pull_cast_add5167516a4c81a {q : ℕ} {E E' : Spc} (f : E ⟶ E') {n i n' i' : ℤ} (h1 : n = n') (h2 : i = i')
    (a : Ht q E' n i) :
    pull _ f (tw q i') n' (Ht.cast h1 h2 a) = Ht.cast h1 h2 (pull _ f (tw q i) n a) := by sorry

alias «LateralTheory».«CohomologicalPurity».«Thom».«pull_cast» := P2M_RH_LateralTheory_CohomologicalPurity_Thom_pull_cast_add5167516a4c81a
