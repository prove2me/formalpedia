-- Prove2me | Theorems.hex_ef.hex_49.Thm_P2M_GlobalTheory_Core_Rk_BasicId_measurable_tsum_of_summable__2cbb3e0ac61e
-- name    : P2M_GlobalTheory_Core_Rk_BasicId_measurable_tsum_of_summable__2cbb3e0ac61e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:45:26.919963+00:00
-- url     : https://prove2.me/theorems/ef49ee3c-3797-5c9b-ad81-bfcf9e03e245
-- title:
--   P2 M Global Theory Core Rk Basic Id measurable tsum of summable  2cbb3e0ac61e: P2 M Global Theory Core Rk Basic Id measurable tsum of summable  2cbb3e0ac61e
-- statement:
--   The P2 M Global Theory Core Rk Basic Id measurable tsum of summable  2cbb3e0ac61e construction uses the P2 M Global Theory Core Rk Basic Id measurable tsum of summable  2cbb3e0ac61e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingBasicIdentityUnfolding.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingBasicIdentityUnfolding.lean#L22-L27

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Definitions.hex_6c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualCFrameLat
import Definitions.hex_40.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingIntegralNegligibleOrbitsEqZeroCuspFormStatement
import Definitions.hex_d6.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingOpenOrbitUnfoldsToAdelicIntegralStatement
import Definitions.hex_3b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingBasicIdentityUnfolding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.BasicId
open Filter Set GlobalTheory.Eis

theorem P2M_GlobalTheory_Core_Rk_BasicId_measurable_tsum_of_summable__2cbb3e0ac61e {X I : Type} [MeasurableSpace X] [Countable I]
    (F : I → X → ℂ) (hF : ∀ i, Measurable (F i)) (hs : ∀ x, Summable fun i => F i x) :
    Measurable fun x => ∑' i, F i x := by sorry

alias «GlobalTheory».«Core».«Rk».«BasicId».«measurable_tsum_of_summable'» := P2M_GlobalTheory_Core_Rk_BasicId_measurable_tsum_of_summable__2cbb3e0ac61e
