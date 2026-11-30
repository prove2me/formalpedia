-- Prove2me | Theorems.hex_ed.hex_80.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Density_denseRange_real_places_5a8db0ff5a8a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Density_denseRange_real_places_5a8db0ff5a8a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:09:35.492967+00:00
-- url     : https://prove2.me/theorems/ed80b025-4a08-5942-9e32-d66eb91aa5f0
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Density dense Range real places 5a8db0ff5a8a: P2 M Global Theory Companion Theory Hypotheses  Shintani Density dense Range real places 5a8db0ff
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Density dense Range real places 5a8db0ff5a8a construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Density dense Range real places 5a8db0ff5a8a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TotallyRealFieldDenseEmbeddings.lean#L10-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TotallyRealFieldDenseEmbeddings.lean#L10-L38

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_bd.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TotallyRealFieldDenseEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Density

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Density_denseRange_real_places_5a8db0ff5a8a (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    DenseRange fun (x : F) (w : InfinitePlace F) =>
      InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w) x := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Density».«denseRange_real_places» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Density_denseRange_real_places_5a8db0ff5a8a
