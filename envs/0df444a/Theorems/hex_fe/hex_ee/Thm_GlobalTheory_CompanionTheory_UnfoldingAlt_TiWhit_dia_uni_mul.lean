-- Prove2me | Theorems.hex_fe.hex_ee.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiWhit_dia_uni_mul
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit.dia_uni_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:09:27.875932+00:00
-- url     : https://prove2.me/theorems/feee4f4a-fb5a-5d67-a52b-aaec828fbaba
-- title:
--   Ti Whit: dia uni mul
-- statement:
--   The Ti Whit construction uses the dia uni mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCompTransposeInv.lean#L199-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCompTransposeInv.lean#L199-L204

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_47.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCompTransposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit
open GroundTheory.Automorphic.FourierWhittaker

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit.dia_uni_mul (r : ℚ) (x y z : 𝔸[ℚ]) :
    dia (uni (0 : ℚ) r 0) * uni x y z = uni x (algebraMap ℚ 𝔸[ℚ] r + y) z := by sorry
