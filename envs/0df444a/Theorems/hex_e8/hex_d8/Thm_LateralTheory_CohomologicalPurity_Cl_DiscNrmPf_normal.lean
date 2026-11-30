-- Prove2me | Theorems.hex_e8.hex_d8.Thm_LateralTheory_CohomologicalPurity_Cl_DiscNrmPf_normal
-- name    : LateralTheory.CohomologicalPurity.Cl.DiscNrmPf.normal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:57:01.781884+00:00
-- url     : https://prove2.me/theorems/e8d8ced3-42d5-562d-ba38-c99d221e189c
-- title:
--   Disc Nrm Pf: normal
-- statement:
--   The Disc Nrm Pf construction uses the normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiscNrmPf.lean#L15-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiscNrmPf.lean#L15-L61

import Definitions.hex_f1.hex_7a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiscPf
import Definitions.hex_30.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainExistsOfEvalData
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_6c.hex_bc.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiscNrmPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.DiscNrmPf

theorem LateralTheory.CohomologicalPurity.Cl.DiscNrmPf.normal (R : Type) [CommRing R] (I : Cx R) (P : PSh) (n : ℤ) (α : Cocycle ((chains R).obj (disc.obj P)) I n) :
    ∃ β : Cochain ((chains R).obj (disc.obj P)) I (n - 1), ∀ p s h U y,
      ev (α.1 - δ (n - 1) n β) (p + 1) s h U y = 0 := by sorry
