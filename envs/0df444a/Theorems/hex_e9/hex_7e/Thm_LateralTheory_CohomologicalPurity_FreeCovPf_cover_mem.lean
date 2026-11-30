-- Prove2me | Theorems.hex_e9.hex_7e.Thm_LateralTheory_CohomologicalPurity_FreeCovPf_cover_mem
-- name    : LateralTheory.CohomologicalPurity.FreeCovPf.cover_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:52:15.906837+00:00
-- url     : https://prove2.me/theorems/e97efeb2-69c7-5a9c-a2b4-65884c7f86c1
-- title:
--   Free Cov Pf: cover mem
-- statement:
--   The Free Cov Pf construction uses the cover mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCovPf.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCovPf.lean#L18-L28

import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf
import Definitions.hex_ba.hex_ac.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCovPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.FreeCovPf
variable {X : Scheme.{0}} (U V : X.Opens)

theorem LateralTheory.CohomologicalPurity.FreeCovPf.cover_mem :
    Sieve.ofArrows (pieces U V) (incl U V) ∈ Scheme.etaleTopology.{0} (U ⊔ V : X.Opens).toScheme := by sorry
