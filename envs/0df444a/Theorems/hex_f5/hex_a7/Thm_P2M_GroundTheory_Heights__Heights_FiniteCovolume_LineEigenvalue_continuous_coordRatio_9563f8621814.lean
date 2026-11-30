-- Prove2me | Theorems.hex_f5.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_continuous_coordRatio_9563f8621814
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_continuous_coordRatio_9563f8621814
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:15:58.390199+00:00
-- url     : https://prove2.me/theorems/f5a71e4c-eba6-54a8-bf46-5167a2901b33
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue continuous coord Ratio 9563f8621814: P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue continuous coord Ratio 9563
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue continuous coord Ratio 9563f8621814 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Line Eigenvalue continuous coord Ratio 9563f8621814 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PLineEigenvalue.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PLineEigenvalue.lean#L21-L28

import Mathlib
import Definitions.hex_5a.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsLineEigenvalue
import Definitions.hex_1c.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PVecAtNeZero
import Definitions.hex_62.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLineEigenvalue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix
noncomputable section
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [NumberField E]
omit [NumberField E]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_continuous_coordRatio_9563f8621814 (h : HermitianForm F E W) (v : Basis ι E W) (x₀ : W)
    (i : InfinitePlace E → ι) (w : InfinitePlace E) :
    Continuous fun g : archUnitary h v => _root_.GroundTheory.Heights₂.Heights.FiniteCovolume.LineEigenvalue.coordRatio h v x₀ i g w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«LineEigenvalue».«continuous_coordRatio» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_continuous_coordRatio_9563f8621814
