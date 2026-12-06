-- Prove2me | Theorems.hex_ff.hex_2b.Thm_GlobalTheory_WeilIntegral_Local_section_comp
-- name    : GlobalTheory.WeilIntegral.Local.section_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:47:17.20684+00:00
-- url     : https://prove2.me/theorems/ff2b2d06-0e75-5f99-9e3e-ed285c012da9
-- title:
--   Local: section comp
-- statement:
--   The Local construction uses the section comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingIntegral.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingIntegral.lean#L33-L39

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteDualNumber
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfFiniteBasis
import Definitions.hex_52.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingIntegral
import Theorems.hex_ef.hex_3d.Thm_GlobalTheory_Retract_section_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WeilIntegral GlobalTheory.WeilIntegral.Local

theorem GlobalTheory.WeilIntegral.Local.section_comp {O : Type} [CommRing O] {B : Type} [CommRing B] [Algebra O B] (ψ : B →ₐ[O] O) :
    ptMap ψ ≫ ptMap (Algebra.ofId O B) = 𝟙 _ := by sorry
