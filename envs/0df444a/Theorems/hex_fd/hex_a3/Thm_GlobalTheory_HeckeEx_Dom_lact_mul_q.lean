-- Prove2me | Theorems.hex_fd.hex_a3.Thm_GlobalTheory_HeckeEx_Dom_lact_mul_q
-- name    : GlobalTheory.HeckeEx.Dom.lact_mul_q
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:18:11.756897+00:00
-- url     : https://prove2.me/theorems/fda3bada-f76c-5c92-980e-6f52abc4af44
-- title:
--   Dom: lact mul q
-- statement:
--   The Dom construction uses the lact mul q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemCuspSectionsOfDominatedRationalIsometries.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemCuspSectionsOfDominatedRationalIsometries.lean#L66-L71

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_21.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemCuspFormsOfMultipleRationalIsometryMove
import Definitions.hex_9b.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteClassesRationalIsometriesBoundedDenominatoStatement
import Definitions.hex_c0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BoundedSectionTendstoConstantTermImaginaryFlowStatement
import Definitions.hex_61.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCuspSectionsOfDominatedRationalIsometries
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.HeckeEx
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HeckeEx GlobalTheory.HeckeEx.Dom
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.HeckeEx.Dom.lact_mul_q {Ψ : Finset (E →+* ℂ)} (a b : GL (Fin r) E) (x : Frame Ψ r) :
    lact (a * b) x = lact a (lact b x) := by sorry
