-- Prove2me | Theorems.hex_f5.hex_ad.Thm_GlobalTheory_Survey_EmbeddingValuationsAnti_nodup_hcSigma
-- name    : GlobalTheory.Survey.EmbeddingValuationsAnti.nodup_hcSigma
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:20:58.164183+00:00
-- url     : https://prove2.me/theorems/f5ad53a1-994e-58eb-8c54-f802d9db96d8
-- title:
--   Embedding Valuations Anti: nodup hc Sigma
-- statement:
--   The Embedding Valuations Anti construction uses the nodup hc Sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/EmbeddingValuationsAnti.lean#L58-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/EmbeddingValuationsAnti.lean#L58-L72

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CMTypeEmbeddings
import Definitions.hex_a2.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_EmbeddingValuationsAnti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.EmbeddingValuationsAnti
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.L2.Host NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings GlobalTheory.HeightCounting

theorem GlobalTheory.Survey.EmbeddingValuationsAnti.nodup_hcSigma {R : Ranks} (P : HCParam R) : (hcSigma P).Nodup := by sorry
