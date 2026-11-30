-- Prove2me | Theorems.hex_ee.hex_a9.Thm_Formalism_MainNotions_G_CountingStatementReduction_wtProj_other
-- name    : Formalism.MainNotions.G.CountingStatementReduction.wtProj_other
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:31:25.609135+00:00
-- url     : https://prove2.me/theorems/eea93f33-8e1f-510c-9a8e-586397eacb58
-- title:
--   Counting Statement Reduction: wt Proj other
-- statement:
--   The Counting Statement Reduction construction uses the wt Proj other property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1936-L1940
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1936-L1940

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.wtProj_other {n : ℕ} {E : GLOps n K V} (hE : IsGLRep E) (la : Fin n → ℤ) {x : V}
    (hx : x ∈ ⨆ (ν : Fin n → ℤ) (_ : ν ≠ la), weightSp E ν) : wtProj hE la x = 0 := by sorry
