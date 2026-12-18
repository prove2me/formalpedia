-- Prove2me | Theorems.hex_f7.hex_45.Thm_GlobalTheory_BalRankSym_comp_rt_antisymm
-- name    : GlobalTheory.BalRankSym.comp_rt_antisymm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:42:16.9345+00:00
-- url     : https://prove2.me/theorems/f7457d9a-c3db-5d33-b5ab-bc06854a1acb
-- title:
--   Bal Rank Sym: comp rt antisymm
-- statement:
--   The Bal Rank Sym construction uses the comp rt antisymm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoMulFinrankBalancedSymmIntBilinForms.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoMulFinrankBalancedSymmIntBilinForms.lean#L59-L61

import Mathlib
import Definitions.hex_9a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBalBil
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_c7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulFinrankBalancedSymmIntBilinForms
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.BalRankSym
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (H : Host E) (X : Type) [AddCommGroup X] [Module (𝓞 E) X]
variable {H X}

theorem GlobalTheory.BalRankSym.comp_rt_antisymm {β : LinearMap.BilinForm ℤ X} (hβ : β ∈ GlobalTheory.BalRank.balBil H.bar X)
    (hs : ∀ y z, β y z = β z y) (y z : X) : β (H.rt • y) z = -β (H.rt • z) y := by sorry
