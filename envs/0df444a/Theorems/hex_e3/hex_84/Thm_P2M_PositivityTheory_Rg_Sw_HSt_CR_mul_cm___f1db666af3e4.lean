-- Prove2me | Theorems.hex_e3.hex_84.Thm_P2M_PositivityTheory_Rg_Sw_HSt_CR_mul_cm___f1db666af3e4
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_CR_mul_cm___f1db666af3e4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:51:16.812782+00:00
-- url     : https://prove2.me/theorems/e384808c-7672-5435-ade6-74089e94ce3f
-- title:
--   P2 M Positivity Theory Rg Sw HSt CR mul cm   f1db666af3e4: P2 M Positivity Theory Rg Sw HSt CR mul cm   f1db666af3e4
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt CR mul cm   f1db666af3e4 construction uses the P2 M Positivity Theory Rg Sw HSt CR mul cm   f1db666af3e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CauchyRiemannFacts.lean#L72-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CauchyRiemannFacts.lean#L72-L73

import Definitions.hex_90.hex_43.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolomorphicSectionLoweringInvariant
import Definitions.hex_e8.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CauchyRiemannFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CR
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem P2M_PositivityTheory_Rg_Sw_HSt_CR_mul_cm___f1db666af3e4 (x : M2 n) : (x * Cm n).toBlocks₁₁ = Nm x := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«CR».«mul_cm₁₁» := P2M_PositivityTheory_Rg_Sw_HSt_CR_mul_cm___f1db666af3e4
