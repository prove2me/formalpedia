-- Prove2me | Theorems.hex_e7.hex_80.Thm_GlobalTheory_GeoFix_zp_eq_algebraMap_zpAlg
-- name    : GlobalTheory.GeoFix.zp_eq_algebraMap_zpAlg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:35:48.167541+00:00
-- url     : https://prove2.me/theorems/e7805edd-a4be-4b5b-be4b-1ef60e1454a1
-- title:
--   Geo Fix: zp eq algebra Map zp Alg
-- statement:
--   The Geo Fix construction uses the zp eq algebra Map zp Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinitePadicSpanOfPowPMulMem.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinitePadicSpanOfPowPMulMem.lean#L12-L15

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapZpInjective
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePadicSpanOfPowPMulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.GeoFix
noncomputable section
open GlobalTheory GlobalTheory.GeoFix

theorem GlobalTheory.GeoFix.zp_eq_algebraMap_zpAlg {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω] (m : ℤ_[p]) :
    zp Ω m = @algebraMap ℤ_[p] Ω _ _ (zpAlg p Ω) m := by sorry
