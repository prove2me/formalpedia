-- Prove2me | Theorems.hex_ff.hex_08.Thm_P2M_Formalism_L2_Col_ChainCounts_mem_localization_of_smul_mem__f04ca9c88b1f
-- name    : P2M_Formalism_L2_Col_ChainCounts_mem_localization_of_smul_mem__f04ca9c88b1f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:19:14.195181+00:00
-- url     : https://prove2.me/theorems/ff08ea1a-6e48-5ce1-8877-0640f5e40199
-- title:
--   P2 M Formalism L2 Col Chain Counts mem localization of smul mem  f04ca9c88b1f: P2 M Formalism L2 Col Chain Counts mem localization of smul mem  f04ca9c88b1f
-- statement:
--   The P2 M Formalism L2 Col Chain Counts mem localization of smul mem  f04ca9c88b1f construction uses the P2 M Formalism L2 Col Chain Counts mem localization of smul mem  f04ca9c88b1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L66-L70

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
variable {E : Type} [Field E] [NumberField E]

theorem P2M_Formalism_L2_Col_ChainCounts_mem_localization_of_smul_mem__f04ca9c88b1f [StarRing E] {n : ℕ} (P : HeightOneSpectrum (𝓞 E)) (N : Submodule (𝓞 E) (Sp E n)) {s : 𝓞 E}
    (hs : s ∉ P.asIdeal) {w : Sp E n} (h : s • w ∈ localization₂ P.asIdeal N) : w ∈ localization₂ P.asIdeal N := by sorry

alias «Formalism».«L2».«Col».«ChainCounts».«mem_localization_of_smul_mem₂» := P2M_Formalism_L2_Col_ChainCounts_mem_localization_of_smul_mem__f04ca9c88b1f
