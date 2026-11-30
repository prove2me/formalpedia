-- Prove2me | Theorems.hex_f2.hex_c4.Thm_LateralTheory_CohomologicalPurity_opIso_inv
-- name    : LateralTheory.CohomologicalPurity.opIso_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:43:19.726133+00:00
-- url     : https://prove2.me/theorems/f2c45e27-5450-5e0c-98b7-cdb5bd5897ee
-- title:
--   Cohomological Purity: op Iso inv
-- statement:
--   The Cohomological Purity construction uses the op Iso inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L23-L26

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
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
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.opIso_inv {R : CommRingCat.{0}} (g : R) (U : (Spec R).Opens)
    (hU : U = PrimeSpectrum.basicOpen g) :
    (opIso g U hU).inv ≫ U.ι = Spec.map (CommRingCat.ofHom (algebraMap R _)) := by sorry
