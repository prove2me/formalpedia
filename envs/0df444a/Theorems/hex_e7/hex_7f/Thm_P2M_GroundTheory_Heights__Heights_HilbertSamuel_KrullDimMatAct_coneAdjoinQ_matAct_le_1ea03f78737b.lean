-- Prove2me | Theorems.hex_e7.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_coneAdjoinQ_matAct_le_1ea03f78737b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_coneAdjoinQ_matAct_le_1ea03f78737b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:22:37.491159+00:00
-- url     : https://prove2.me/theorems/e77f76ec-046e-597c-aee3-ba730367eb66
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Krull Dim Mat Act cone Adjoin Q mat Act le 1ea03f78737b: P2 M Ground Theory Heights  Heights Hilbert Samuel Krull Dim Mat Act cone Adjoin Q mat Act l
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Krull Dim Mat Act cone Adjoin Q mat Act le 1ea03f78737b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Krull Dim Mat Act cone Adjoin Q mat Act le 1ea03f78737b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKrullDimMatAct.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKrullDimMatAct.lean#L31-L33

import Mathlib
import Definitions.hex_24.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKrullDimMatAct
import Definitions.hex_c2.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_IsAlgebraicAdjoinRangeIff
import Definitions.hex_de.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStA
import Definitions.hex_ae.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKrullDimMatAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KrullDimMatAct
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_coneAdjoinQ_matAct_le_1ea03f78737b (A : Matrix J J ℚ) (x : J → Ω) :
    coneAdjoinQ (matAct A x) ≤ coneAdjoinQ x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KrullDimMatAct».«coneAdjoinQ_matAct_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_coneAdjoinQ_matAct_le_1ea03f78737b
