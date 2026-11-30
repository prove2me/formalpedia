-- Prove2me | Theorems.hex_f4.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_proof_3738bd26e4c0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_proof_3738bd26e4c0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:22:13.085511+00:00
-- url     : https://prove2.me/theorems/f4fa4011-cd3a-43ad-9ca9-3259e3af5726
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg proof 3738bd26e4c0: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg proof 3738bd26e4c0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg proof 3738bd26e4c0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg proof 3738bd26e4c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageGenDeg.lean#L100-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageGenDeg.lean#L100-L195

import Mathlib
import Definitions.hex_7c.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageGenDeg
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_6c.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibreVar
import Definitions.hex_3c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Statements
import Definitions.hex_ed.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenFibreHomog
import Definitions.hex_9d.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageHilb
import Definitions.hex_2e.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHeightsirationalHilb
import Definitions.hex_bd.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPolySandwich
import Definitions.hex_a0.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageGenDeg
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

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
open GroundTheory.Heights₂.Heights.NumbersDVR (hilbFn mixedDiff eventualValue)
open BlockImageGenDeg

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_proof_3738bd26e4c0 (hMHP : MultigradedHilbertPolynomial.Statement.{0})
    (hGFV : GenericFibreVar.Statement) (hHEP : GroundTheory.Heights₂.Heights.FieldNumbers.HilbEventuallyPoly.Statement.{0})
    (hHom : GenFibreHomog.Statement) (hImg : BlockImageHilb.Statement) (hBir : BlockBirationalHilbert.Statement)
    (hSand : PolySandwich.Statement) : BlockImageGenDeg.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageGenDeg».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_proof_3738bd26e4c0
