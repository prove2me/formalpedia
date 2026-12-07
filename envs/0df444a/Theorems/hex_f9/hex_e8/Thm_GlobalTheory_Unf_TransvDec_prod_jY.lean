-- Prove2me | Theorems.hex_f9.hex_e8.Thm_GlobalTheory_Unf_TransvDec_prod_jY
-- name    : GlobalTheory.Unf.TransvDec.prod_jY
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:00:25.859246+00:00
-- url     : https://prove2.me/theorems/f9e88000-9644-5086-a3a1-a7a1aef109e0
-- title:
--   Transv Dec: prod j Y
-- statement:
--   The Transv Dec construction uses the prod j Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryTransvectionEqLeviUnipotentProduct.lean#L108-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnitaryTransvectionEqLeviUnipotentProduct.lean#L108-L126

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_78.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryTransvectionEqLeviUnipotentProduct
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.TransvDec
open GlobalTheory.IndefiniteRowSideFullHecke.TransvectionAction
variable {D : D7}
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) {A α γ : Mx D ρ 1} {β : Mx D S₀.rank 1} (h : adj γ ⬝ A = 0)
set_option maxHeartbeats 1000000

theorem GlobalTheory.Unf.TransvDec.prod_jY :
    mt S (d.levi (unip A γ h) * d.nB (A ⬝ (adj β ⬝ gA S₀)) * d.nC (skewPart A α γ)) ⬝ d.jY =
      d.jY + d.jX ⬝ (A ⬝ adj α) - (d.jX ⬝ α + d.j0 ⬝ β + d.jY ⬝ γ) ⬝ adj A -
        half D • (d.jX ⬝ (A ⬝ ((adj γ ⬝ α + adj β ⬝ (gA S₀ ⬝ β) + adj α ⬝ γ) ⬝ adj A))) := by sorry
