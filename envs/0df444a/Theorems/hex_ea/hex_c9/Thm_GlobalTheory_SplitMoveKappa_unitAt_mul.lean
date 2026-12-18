-- Prove2me | Theorems.hex_ea.hex_c9.Thm_GlobalTheory_SplitMoveKappa_unitAt_mul
-- name    : GlobalTheory.SplitMoveKappa.unitAt_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:14:25.366352+00:00
-- url     : https://prove2.me/theorems/eac9a177-2cec-50ad-9f29-649cde99b986
-- title:
--   Split Move Kappa: unit At mul
-- statement:
--   The Split Move Kappa construction uses the unit At mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JetScalarIdempotentValue.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JetScalarIdempotentValue.lean#L41-L49

import Mathlib
import Definitions.hex_f2.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitOff
import Definitions.hex_42.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyEqTensorPowerVacuum
import Definitions.hex_32.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetScalarUnitModulusStatement
import Definitions.hex_8b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentUnitDecompositionStatement
import Definitions.hex_2c.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetScalarLocalIdentityStatement
import Definitions.hex_b0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetScalarIdempotentValue
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_38.hex_b8.Thm_Formalism_L2_Th1_E_Ser_unitAt_mul
import Theorems.hex_32.hex_33.Thm_PI_TwistedEisensteinNonvanishing_W_unitAt_mul
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
noncomputable section
open GlobalTheory GlobalTheory.SplitMoveKappa

theorem GlobalTheory.SplitMoveKappa.unitAt_mul {q : ℕ} [Fact q.Prime] {x y : ℂ} (hx : x ∈ TaylorLogMetric.Qbar) (hy : y ∈ TaylorLogMetric.Qbar)
    (ux : GlobalTheory.MovedKappaEx.UnitAt q x) (uy : GlobalTheory.MovedKappaEx.UnitAt q y) : GlobalTheory.MovedKappaEx.UnitAt q (x * y) := by sorry
