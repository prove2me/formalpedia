-- Prove2me | Theorems.hex_f1.hex_0b.Thm_GlobalTheory_BaseChars_exists_chars_of_roots
-- name    : GlobalTheory.BaseChars.exists_chars_of_roots
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:27.839045+00:00
-- url     : https://prove2.me/theorems/f10bbde3-0cf2-5977-964f-734071a26b9b
-- title:
--   Base Chars: exists chars of roots
-- statement:
--   The Base Chars construction uses the exists chars of roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCharactersPrescribedValues.lean#L51-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCharactersPrescribedValues.lean#L51-L119

import Mathlib
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValues
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open Formalism.L2.Col
open GlobalTheory GlobalTheory.BaseChars

theorem GlobalTheory.BaseChars.exists_chars_of_roots {X : Fields} (Pr : Primes X) (hPr : Pr.Ok) (m : ℕ) (hm : ∀ i, 2 * m < Pr.g i - 1)
    (hz : ∀ i, ∃ z : X.K, IsPrimitiveRoot z (Pr.g i * (Pr.g i - 1)))
    (mu : Fin m → HeightOneSpectrum (𝓞 X.E) → X.Kˣ) (eta : HeightOneSpectrum (𝓞 X.E) → X.Kˣ) :
    ∃ Ch : Chars X Pr m, Ch.Ok ∧ Ch.muVal = mu ∧ Ch.etaVal = eta := by sorry
