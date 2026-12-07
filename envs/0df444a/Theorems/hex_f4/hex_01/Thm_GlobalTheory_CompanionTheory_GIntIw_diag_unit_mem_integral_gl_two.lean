-- Prove2me | Theorems.hex_f4.hex_01.Thm_GlobalTheory_CompanionTheory_GIntIw_diag_unit_mem_integral_gl_two
-- name    : GlobalTheory.CompanionTheory.GIntIw.diag_unit_mem_integral_gl_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:09:31.927408+00:00
-- url     : https://prove2.me/theorems/f4013cf7-d71f-506d-abd3-ab1352f57dae
-- title:
--   GInt Iw: diag unit mem integral gl two
-- statement:
--   The GInt Iw construction uses the diag unit mem integral gl two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaDecompositionGlTwoHolds.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaDecompositionGlTwoHolds.lean#L21-L33

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_a4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformTorusVanishing
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GIntIw
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.GIntIw.diag_unit_mem_integral_gl_two {e f : Fˣ} (he : ord (e : F) = 0) (hf : ord (f : F) = 0) :
    Ad3.dg2 e f ∈ GLnLocal.integralGL F 2 := by sorry
