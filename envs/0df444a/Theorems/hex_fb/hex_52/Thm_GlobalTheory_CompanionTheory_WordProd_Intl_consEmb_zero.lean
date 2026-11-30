-- Prove2me | Theorems.hex_fb.hex_52.Thm_GlobalTheory_CompanionTheory_WordProd_Intl_consEmb_zero
-- name    : GlobalTheory.CompanionTheory.WordProd.Intl.consEmb_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:09:32.800398+00:00
-- url     : https://prove2.me/theorems/fb529cb5-064d-5b91-ad75-d9662b4d7b6e
-- title:
--   Intl: cons Emb zero
-- statement:
--   The Intl construction uses the cons Emb zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterleavingTwoColourEmbedding.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterleavingTwoColourEmbedding.lean#L24-L28

import Mathlib
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClOfSelf
import Definitions.hex_ac.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterleavingTwoColourEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M GlobalTheory.CompanionTheory.WordProd
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WordProd GlobalTheory.CompanionTheory.WordProd.Intl

theorem GlobalTheory.CompanionTheory.WordProd.Intl.consEmb_zero {m k : ℕ} (σ : Fin m ↪o Fin k) : consEmb σ 0 = 0 := by sorry
