-- Prove2me | Theorems.hex_f0.hex_af.Thm_UpperTheory_V_Th_Db_cc_sq
-- name    : UpperTheory.V.Th.Db.cc_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T16:06:27.564726+00:00
-- url     : https://prove2.me/theorems/f0afff21-b87b-5b60-8da6-ddc439bd82ac
-- title:
--   Db: cc sq
-- statement:
--   The Db construction uses the cc sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/MatrixIrreducibility/IrrOfMatIrr.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/MatrixIrreducibility/IrrOfMatIrr.lean#L54-L60

import Definitions.hex_9d.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_EveryPointSatisfiesFrameCondition
import Definitions.hex_22.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_MatrixIrreducibility_IrrOfMatIrr
import Theorems.hex_d0.hex_20.Thm_Formalism_L2_G_cc_sq
import Theorems.hex_45.hex_5c.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_cc_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base
open scoped Matrix
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDomain UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
open UpperTheory UpperTheory.V UpperTheory.V.Th UpperTheory.V.Th.Db

theorem UpperTheory.V.Th.Db.cc_sq {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {σ : G F Ω}
    (h : ∃ j : Ω →+* ℂ, ∀ x, j (σ x) = starRingEnd ℂ (j x)) : σ * σ = 1 := by sorry
