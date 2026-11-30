-- Prove2me | Theorems.hex_e3.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_specFirstVar_isWeightedHomogeneous__465127dd608e
-- name    : P2M_GroundTheory_Heights__Heights_ObjectsChow_specFirstVar_isWeightedHomogeneous__465127dd608e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:52:18.756889+00:00
-- url     : https://prove2.me/theorems/e34a1361-9389-4f0a-9d47-b289bdf2ad7b
-- title:
--   P2 M Ground Theory Heights  Heights Objects Chow spec First Var is Weighted Homogeneous  465127dd608e: P2 M Ground Theory Heights  Heights Objects Chow spec First Var is Weighted Homogeneous  465127dd
-- statement:
--   The P2 M Ground Theory Heights  Heights Objects Chow spec First Var is Weighted Homogeneous  465127dd608e construction uses the P2 M Ground Theory Heights  Heights Objects Chow spec First Var is Weighted Homogeneous  465127dd608e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChowDegreeSection.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChowDegreeSection.lean#L14-L31

import Mathlib
import Definitions.hex_7f.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeSection
import Definitions.hex_ca.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PIntChowFormExists
import Definitions.hex_f3.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ChowDegree
import Definitions.hex_ac.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PChowFormHomog
import Definitions.hex_28.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChowDegreeSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open MvPolynomial

theorem P2M_GroundTheory_Heights__Heights_ObjectsChow_specFirstVar_isWeightedHomogeneous__465127dd608e {R : Type*} [CommSemiring R] {k n : ℕ} (u : Fin n → R)
    (ij : Fin (k + 1) × Fin n) :
    IsWeightedHomogeneous (groupWeight k n) (specFirstVar u ij)
      (fun i : Fin k => groupWeight (k + 1) n ij i.succ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ObjectsChow».«specFirstVar_isWeightedHomogeneous'» := P2M_GroundTheory_Heights__Heights_ObjectsChow_specFirstVar_isWeightedHomogeneous__465127dd608e
