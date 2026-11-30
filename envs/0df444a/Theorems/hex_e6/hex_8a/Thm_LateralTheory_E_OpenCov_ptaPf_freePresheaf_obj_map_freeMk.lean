-- Prove2me | Theorems.hex_e6.hex_8a.Thm_LateralTheory_E_OpenCov_ptaPf_freePresheaf_obj_map_freeMk
-- name    : LateralTheory.E.OpenCov_ptaPf.freePresheaf_obj_map_freeMk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:55.045001+00:00
-- url     : https://prove2.me/theorems/e68a2f1c-8a63-5d78-9be4-8dd7605938e8
-- title:
--   Open Cov pta Pf: free Presheaf obj map free Mk
-- statement:
--   The Open Cov pta Pf construction uses the free Presheaf obj map free Mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OpenCovPtaPf.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OpenCovPtaPf.lean#L26-L30

import Definitions.hex_04.hex_1c.Def_Development_EtaleCohomology_EtaleSheaves_MayerVietorisSequence
import Definitions.hex_53.hex_37.Def_Development_EtaleCohomology_EtaleSheaves_OpenCovPtaPf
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
open LateralTheory LateralTheory.E LateralTheory.E.OpenCov_ptaPf
variable (R : Type) [CommRing R]

theorem LateralTheory.E.OpenCov_ptaPf.freePresheaf_obj_map_freeMk (P : PSh) {W W' : Scheme.{0}ᵒᵖ} (h : W ⟶ W') (x : P.obj W) :
    ((freeP R).obj P).map h (gen R P x) = gen R P (P.map h x) := by sorry
