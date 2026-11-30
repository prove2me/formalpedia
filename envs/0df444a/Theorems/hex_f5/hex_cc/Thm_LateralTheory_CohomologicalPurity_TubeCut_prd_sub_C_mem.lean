-- Prove2me | Theorems.hex_f5.hex_cc.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_sub_C_mem
-- name    : LateralTheory.CohomologicalPurity.TubeCut.prd_sub_C_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:25.580499+00:00
-- url     : https://prove2.me/theorems/f5cccb93-b0d7-5b15-8136-ef15f0e534f9
-- title:
--   Tube Cut: prd sub C mem
-- statement:
--   The Tube Cut construction uses the prd sub C mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdRingPf.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdRingPf.lean#L8-L21

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_1f.hex_00.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdRingPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.prd_sub_C_mem {σ R : Type} [CommRing R] (p : MvPolynomial σ R) :
    p - MvPolynomial.C (MvPolynomial.constantCoeff p) ∈
      Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ R)) := by sorry
