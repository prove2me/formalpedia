-- Prove2me | Theorems.hex_ef.hex_c9.Thm_GlobalTheory_BCT_InertChar_ord_eq_ordL
-- name    : GlobalTheory.BCT.InertChar.ord_eq_ordL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:36:42.520036+00:00
-- url     : https://prove2.me/theorems/efc90884-8286-5084-a863-6c9b3a6573fd
-- title:
--   Inert Char: ord eq ord L
-- statement:
--   The Inert Char construction uses the ord eq ord L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryHeckeCharCMLocKNonsplitEqNegOnePow.lean#L26-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryHeckeCharCMLocKNonsplitEqNegOnePow.lean#L26-L70

import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_64.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharCMLocKNonsplitEqNegOnePow
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.InertChar
open ValuativeRel
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.BCT.InertChar.ord_eq_ordL (v : HeightOneSpectrum (𝓞 F)) (x : (v.adicCompletion F)ˣ) :
    GlobalTheory.SmGL.ord (v.adicCompletion F) x = Formalism.UG.ordL (x : v.adicCompletion F) := by sorry
