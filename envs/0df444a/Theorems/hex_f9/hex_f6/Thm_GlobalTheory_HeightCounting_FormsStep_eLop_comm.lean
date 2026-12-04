-- Prove2me | Theorems.hex_f9.hex_f6.Thm_GlobalTheory_HeightCounting_FormsStep_eLop_comm
-- name    : GlobalTheory.HeightCounting.FormsStep.eLop_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:20:20.29132+00:00
-- url     : https://prove2.me/theorems/f9f6a782-cb7b-5256-a7e2-0eaa39237d0b
-- title:
--   Forms Step: e Lop comm
-- statement:
--   The Forms Step construction uses the e Lop comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckePolyMulCentralIdempotentMulGenericProjector.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckePolyMulCentralIdempotentMulGenericProjector.lean#L46-L47

import Definitions.hex_f5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvRoots
import Definitions.hex_1c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCentralGroupAlgebraIdempotentUniversal
import Definitions.hex_5a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupEigenspaceEqTopOfAeval
import Definitions.hex_37.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckePolyMulCentralIdempotentMulGenericProjector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep
variable (D : D7) (S : RatDat D.ntw)

theorem GlobalTheory.HeightCounting.FormsStep.eLop_comm (j : ℕ) (g : G0g D.nd) : eLop D S j * actL D S j g = actL D S j g * eLop D S j := by sorry
