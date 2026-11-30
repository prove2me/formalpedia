-- Prove2me | Theorems.hex_e3.hex_71.Thm_GlobalTheory_InertiaEigenvalues_FreeHausdorff_isHausdorff_ring
-- name    : GlobalTheory.InertiaEigenvalues.FreeHausdorff.isHausdorff_ring
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:37:06.795123+00:00
-- url     : https://prove2.me/theorems/e371cfa4-07a9-578c-bea3-7fdf24a37342
-- title:
--   Free Hausdorff: is Hausdorff ring
-- statement:
--   The Free Hausdorff construction uses the is Hausdorff ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsHausdorffInvariantsQuotientOfFiniteFree.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsHausdorffInvariantsQuotientOfFiniteFree.lean#L27-L31

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_90.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsHausdorffInvariantsQuotientOfFiniteFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InertiaEigenvalues GlobalTheory.InertiaEigenvalues.FreeHausdorff
open PowerSeries GlobalTheory.BK

theorem GlobalTheory.InertiaEigenvalues.FreeHausdorff.isHausdorff_ring {O K : Type} [CommRing O] [NormedField K] [Algebra O K]
    [IsUnitBall O K] {l : ℕ} (hl : ‖(l : K)‖ < 1) : IsHausdorff (Ideal.span {(l : O)}) O := by sorry
