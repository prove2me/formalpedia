-- Prove2me | Theorems.hex_ec.hex_40.Thm_LateralTheory_EtaleFoundations_zc_pull_mk
-- name    : LateralTheory.EtaleFoundations.zc_pull_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:57.040939+00:00
-- url     : https://prove2.me/theorems/ec403175-fe72-560e-912f-d9b316d06564
-- title:
--   Etale Foundations: zc pull mk
-- statement:
--   The Etale Foundations construction uses the zc pull mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwpairZcFunPf.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwpairZcFunPf.lean#L10-L14

import Definitions.hex_51.hex_61.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistCupPairingOfTensorAndResolutionPro
import Definitions.hex_3e.hex_d3.Def_Development_EtaleCohomology_TateTwists_TwpairZcFunPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.zc_pull_mk {K L I : Cx R} (f : K ⟶ L) (n : ℤ) (b : Cocycle L I n) :
    cpull f I n (CohomologyClass.mk b) =
      CohomologyClass.mk (Cocycle.mk ((Cochain.ofHom f).comp b.1 (zero_add n)) (n + 1) rfl
        (by rw [δ_ofHom_comp, Cocycle.δ_eq_zero, Cochain.comp_zero])) := by sorry
