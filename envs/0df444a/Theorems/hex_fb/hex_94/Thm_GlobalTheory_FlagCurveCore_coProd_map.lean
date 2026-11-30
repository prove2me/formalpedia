-- Prove2me | Theorems.hex_fb.hex_94.Thm_GlobalTheory_FlagCurveCore_coProd_map
-- name    : GlobalTheory.FlagCurveCore.coProd_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:10:21.588042+00:00
-- url     : https://prove2.me/theorems/fb944dc2-03f2-517f-bf5e-a44c9b61db5a
-- title:
--   Flag Curve Core: co Prod map
-- statement:
--   The Flag Curve Core construction uses the co Prod map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffWindowCrossingFiberPoint.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffWindowCrossingFiberPoint.lean#L74-L78

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve GlobalTheory.FlagFormDeg Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagCurveCore
variable {σ β : Type} [DecidableEq σ] [DecidableEq β]

theorem GlobalTheory.FlagCurveCore.coProd_map {E E' R : Type} [DecidableEq E] [DecidableEq E'] [CommRing R] (A : Finset E) (g : E ↪ E')
    (f : E' → R) : coProd (A.map g) f = coProd A fun a => f (g a) := by sorry
