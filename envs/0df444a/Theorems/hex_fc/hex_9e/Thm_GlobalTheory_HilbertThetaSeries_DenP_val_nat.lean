-- Prove2me | Theorems.hex_fc.hex_9e.Thm_GlobalTheory_HilbertThetaSeries_DenP_val_nat
-- name    : GlobalTheory.HilbertThetaSeries.DenP.val_nat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T13:44:38.411789+00:00
-- url     : https://prove2.me/theorems/fc9e791b-4795-5542-b3e8-9671ceea6aeb
-- title:
--   Den P: val nat
-- statement:
--   The Den P construction uses the val nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/IsDelNeZeroCoprimeDenominatorsDifferentGenerator.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/IsDelNeZeroCoprimeDenominatorsDifferentGenerator.lean#L11-L12

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_5c.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_IsDelNeZeroCoprimeDenominatorsDifferentGenerator
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_db.hex_76.Thm_GlobalTheory_BXOf_val_nat
import Theorems.hex_f8.hex_78.Thm_GlobalTheory_NormSum_RepAt_val_nat
import Theorems.hex_e8.hex_d3.Thm_PI_UnitaryGroupMassFormula_ScXuExists_Gl_val_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.DenP
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HilbertThetaSeries.DenP.val_nat (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) : w.valuation F (n : F) = w.intValuation (n : 𝓞 F) := by sorry
