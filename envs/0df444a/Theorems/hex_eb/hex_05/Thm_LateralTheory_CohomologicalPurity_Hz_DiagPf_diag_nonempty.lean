-- Prove2me | Theorems.hex_eb.hex_05.Thm_LateralTheory_CohomologicalPurity_Hz_DiagPf_diag_nonempty
-- name    : LateralTheory.CohomologicalPurity.Hz.DiagPf.diag_nonempty
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:44:51.401137+00:00
-- url     : https://prove2.me/theorems/eb058ff4-9a5e-55bb-9f98-4f0e44f45a4a
-- title:
--   Diag Pf: diag nonempty
-- statement:
--   The Diag Pf construction uses the diag nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiagPf.lean#L51-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiagPf.lean#L51-L72

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_f7.hex_e5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiagPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz LateralTheory.CohomologicalPurity.Hz.DiagPf
variable {A : Type} [CommRing A] (I : Ideal A)
variable {I}

theorem LateralTheory.CohomologicalPurity.Hz.DiagPf.diag_nonempty (hC : LeafComp) (hS : LeafSup) (hQ : LeafCoeq) (A : Type) [CommRing A] (I : Ideal A) :
    Nonempty (Diag A I) := by sorry
