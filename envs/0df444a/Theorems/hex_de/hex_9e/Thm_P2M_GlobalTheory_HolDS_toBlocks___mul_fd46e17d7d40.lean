-- Prove2me | Theorems.hex_de.hex_9e.Thm_P2M_GlobalTheory_HolDS_toBlocks___mul_fd46e17d7d40
-- name    : P2M_GlobalTheory_HolDS_toBlocks___mul_fd46e17d7d40
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:19:39.164736+00:00
-- url     : https://prove2.me/theorems/de9e69a7-c666-5789-aa0a-0488db7c59c7
-- title:
--   P2 M Global Theory Hol DS to Blocks   mul fd46e17d7d40: P2 M Global Theory Hol DS to Blocks   mul fd46e17d7d40
-- statement:
--   The P2 M Global Theory Hol DS to Blocks   mul fd46e17d7d40 construction uses the P2 M Global Theory Hol DS to Blocks   mul fd46e17d7d40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InstSecondCountable.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InstSecondCountable.lean#L99-L102

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ae.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BlockOrderedSquareIntegrable
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.HolDS
variable {p q : ℕ}

theorem P2M_GlobalTheory_HolDS_toBlocks___mul_fd46e17d7d40 (g x : Mat p q) :
    (g * x).toBlocks₁₂ = g.toBlocks₁₁ * x.toBlocks₁₂ + g.toBlocks₁₂ * x.toBlocks₂₂ := by sorry

alias «GlobalTheory».«HolDS».«toBlocks₁₂_mul» := P2M_GlobalTheory_HolDS_toBlocks___mul_fd46e17d7d40
