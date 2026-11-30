-- Prove2me | Theorems.hex_ed.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_one_mem_locPart_c9730f40c03f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_one_mem_locPart_c9730f40c03f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:31:37.264375+00:00
-- url     : https://prove2.me/theorems/edbd7f19-3bde-43cc-aee9-a7903ec4e9a8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel one mem loc Part c9730f40c03f: P2 M Ground Theory Heights  Heights Hilbert Samuel one mem loc Part c9730f40c03f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel one mem loc Part c9730f40c03f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel one mem loc Part c9730f40c03f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsPerturb.lean#L75-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsPerturb.lean#L75-L82

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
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
open ProjLine

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_one_mem_locPart_c9730f40c03f (T : Submonoid (MRingOver ℚ (GlobalTheory (Fin 2)))) (c : Unit → ℤ) (hc : c = 0) :
    (1 : LocalizedModule T (MRingOver ℚ (GlobalTheory (Fin 2)) ⧸ (⊥ : Ideal (MRingOver ℚ (GlobalTheory (Fin 2)))))) ∈
      KH.locPart (GlobalTheory (Fin 2)) (KH.quotPart ℚ (⊥ : Ideal (MRingOver ℚ (GlobalTheory (Fin 2))))) T c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«one_mem_locPart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_one_mem_locPart_c9730f40c03f
