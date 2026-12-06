-- Prove2me | Theorems.hex_f8.hex_3f.Thm_GlobalTheory_PointFormSign_mContDiffAt_domGram
-- name    : GlobalTheory.PointFormSign.mContDiffAt_domGram
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:04:43.431479+00:00
-- url     : https://prove2.me/theorems/f83f8efc-1c2d-5b64-afcc-537203ebda28
-- title:
--   Point Form Sign: m Cont Diff At dom Gram
-- statement:
--   The Point Form Sign construction uses the m Cont Diff At dom Gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsNegHermitianSquareCurvatureOfHolomorphicFrameC.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsNegHermitianSquareCurvatureOfHolomorphicFrameC.lean#L13-L18

import Mathlib
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegSqZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_6b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegHermitianSquareCurvatureOfHolomorphicFrameC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Matrix MvPolynomial GlobalTheory.GoodMetric GlobalTheory.HermFrame GlobalTheory.PointFormSign
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexOrder Topology
open GlobalTheory GlobalTheory.PointFormSign

theorem GlobalTheory.PointFormSign.mContDiffAt_domGram {m r : ℕ} {k : WithTop ℕ∞} (x : Fin m → Fin r → ℂ)
    (hx : IsUnit (1 - Matrix.of x * (Matrix.of x)ᴴ).det) : MContDiffAt k (domGram m r) x := by sorry
