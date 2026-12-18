-- Prove2me | Theorems.hex_e9.hex_f2.Thm_GlobalTheory_TwV_Xc_DetIdChi_toLE_coGL
-- name    : GlobalTheory.TwV.Xc.DetIdChi.toLE_coGL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T23:26:25.25741+00:00
-- url     : https://prove2.me/theorems/e9f2d062-5edb-5a7d-8f4d-d042267a12ab
-- title:
--   Det Id Chi: to LE co GL
-- statement:
--   The Det Id Chi construction uses the to LE co GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelLatticeDetIdealCharacterEqConstMulDet.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelLatticeDetIdealCharacterEqConstMulDet.lean#L26-L31

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_78.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepCoordsConjUnitaryAndCarriesCompanionStatement
import Definitions.hex_fd.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParametersCharOnNormOneIdelesMulUnramifiedClassValueStatement
import Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ToMatrixCoMulSymm
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetUnitaryAdelicPointGramStepNormOne
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeDetIdealCharacterEqConstMulDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc GlobalTheory.TwV.Xc.DetIdChi
open Matrix

theorem GlobalTheory.TwV.Xc.DetIdChi.toLE_coGL {E : Type} [Field E] [NumberField E] [StarRing E] {N : ℕ} (f : (Fin N → E) ≃ₗ[E] (Fin N → E)) : toLE (coGL f) = f := by sorry
