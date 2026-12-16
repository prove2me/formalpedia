-- Prove2me | Theorems.hex_f4.hex_df.Thm_GlobalTheory_PolFan_CoverSuper_add_mem_psdCone
-- name    : GlobalTheory.PolFan.CoverSuper.add_mem_psdCone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:08:16.763265+00:00
-- url     : https://prove2.me/theorems/f4dfa2ca-7af9-54f9-abab-3a78fb7372c7
-- title:
--   Cover Super: add mem psd Cone
-- statement:
--   The Cover Super construction uses the add mem psd Cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SuperadditiveOfCellsCoverCone.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SuperadditiveOfCellsCoverCone.lean#L35-L44

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_4f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegCombOfMemPsdCone
import Definitions.hex_61.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuperadditiveOfCellsCoverCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.CoverSuper

theorem GlobalTheory.PolFan.CoverSuper.add_mem_psdCone (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O)
    (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] {B B' : X →ₗ[ℤ] X →ₗ[ℤ] ℝ}
    (hB : B ∈ psdCone bar X) (hB' : B' ∈ psdCone bar X) : B + B' ∈ psdCone bar X := by sorry
