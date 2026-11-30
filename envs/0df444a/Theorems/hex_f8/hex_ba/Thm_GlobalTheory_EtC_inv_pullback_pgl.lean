-- Prove2me | Theorems.hex_f8.hex_ba.Thm_GlobalTheory_EtC_inv_pullback_pgl
-- name    : GlobalTheory.EtC.inv_pullback_pgl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T23:28:58.735013+00:00
-- url     : https://prove2.me/theorems/f8bafecf-1c55-5765-ab39-ea386bac8cd5
-- title:
--   Et C: inv pullback pgl
-- statement:
--   The Et C construction uses the inv pullback pgl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvPullbackPgl.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvPullbackPgl.lean#L20-L21

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_b9.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupChernKummerPullbackNaturalityStatement
import Definitions.hex_77.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvPullbackPgl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.inv_pullback_pgl (q : ℕ) {E : Spc} {N : ℕ} (V : E ⟶ ofCat (glCat N)) (hE : Inv q E) :
    Inv q (pullback V (PGL.pr N)) := by sorry
