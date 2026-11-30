-- Prove2me | Theorems.hex_e9.hex_56.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_fix_mk
-- name    : UpperTheory.Esk.HeightsOnQuotientLemmas.fix_mk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:28:30.946021+00:00
-- url     : https://prove2.me/theorems/e9563dff-a5b1-5037-8076-2034c709c8e8
-- title:
--   Heights On Quotient Lemmas: fix mk
-- statement:
--   The Heights On Quotient Lemmas construction uses the fix mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L195-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L195-L216

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)

theorem UpperTheory.Esk.HeightsOnQuotientLemmas.fix_mk (t : Fin 2 → F) (g : GL (Fin 2) F) : Fix t (g : PG F) ↔ ∃ c : F, t ᵥ* g.val = c • t := by sorry
