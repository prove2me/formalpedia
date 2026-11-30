-- Prove2me | Theorems.hex_eb.hex_53.Thm_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_iCyc_inj
-- name    : LateralTheory.CohomologicalPurity.TubeCut.HomLocPf.iCyc_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:54:54.308242+00:00
-- url     : https://prove2.me/theorems/eb53fed0-4c04-59e7-8dc1-6940fc6dae2f
-- title:
--   Hom Loc Pf: i Cyc inj
-- statement:
--   The Hom Loc Pf construction uses the i Cyc inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHomLocPf.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHomLocPf.lean#L21-L23

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_f6.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHomLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
open LateralTheory.CohomologicalPurity.TubeCut.HomLocPf
variable {R : Type} [CommRing R]

theorem LateralTheory.CohomologicalPurity.TubeCut.HomLocPf.iCyc_inj (K : PCx R) (n : ℕ) (T : Scheme.{0}ᵒᵖ) : Function.Injective ((K.iCycles n).app T).hom := by sorry
