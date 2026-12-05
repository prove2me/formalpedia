-- Prove2me | Theorems.hex_fa.hex_f5.Thm_GlobalTheory_T_tDat_laws_of_ok
-- name    : GlobalTheory.T.tDat_laws_of_ok
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:35:18.893848+00:00
-- url     : https://prove2.me/theorems/faf5270b-c3b3-542b-ad72-708a681f6a6d
-- title:
--   T: t Dat laws of ok
-- statement:
--   The T construction uses the t Dat laws of ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LawsOfOkStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LawsOfOkStatement.lean#L6-L7

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsOfOkAlt
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_83.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsOfOkStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tDat_laws_of_ok : ∀ {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ} {S : GStep E K n} {ST : Finset (HeightOneSpectrum (𝓞 E))} (A : TDat S ST) (T : ℕ), S.Ok → A.Ok T → A.Laws T := by sorry
