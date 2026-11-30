-- Prove2me | Theorems.hex_e9.hex_c4.Thm_GlobalTheory_EZ_Acyc_simplexClampedFaceHom_zero_comp_simplexConeMap
-- name    : GlobalTheory.EZ.Acyc.simplexClampedFaceHom_zero_comp_simplexConeMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:43:38.007136+00:00
-- url     : https://prove2.me/theorems/e9c4a810-75c2-5cff-b74e-6ce4043387e4
-- title:
--   Acyc: simplex Clamped Face Hom zero comp simplex Cone Map
-- statement:
--   The Acyc construction uses the simplex Clamped Face Hom zero comp simplex Cone Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BisimplicialOperatorChainsAcyclicPositiveDegree.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BisimplicialOperatorChainsAcyclicPositiveDegree.lean#L74-L80

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_ed.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwOCommD
import Definitions.hex_e6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BisimplicialOperatorChainsAcyclicPositiveDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Acyc
open GlobalTheory.EZ.AWChain

theorem GlobalTheory.EZ.Acyc.simplexClampedFaceHom_zero_comp_simplexConeMap {a p : ℕ} (α : SimplexCategory.mk p ⟶ SimplexCategory.mk a) :
    fc (p + 1) p 0 ≫ cone α = α := by sorry
