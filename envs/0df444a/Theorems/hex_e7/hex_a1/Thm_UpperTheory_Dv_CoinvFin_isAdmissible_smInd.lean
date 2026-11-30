-- Prove2me | Theorems.hex_e7.hex_a1.Thm_UpperTheory_Dv_CoinvFin_isAdmissible_smInd
-- name    : UpperTheory.Dv.CoinvFin.isAdmissible_smInd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:49.830054+00:00
-- url     : https://prove2.me/theorems/e7a1de9b-f341-42be-8187-aad7eed3e839
-- title:
--   Coinv Fin: is Admissible sm Ind
-- statement:
--   The Coinv Fin construction uses the is Admissible sm Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/CoinvFin.lean#L140-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/CoinvFin.lean#L140-L162

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_09.hex_18.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CoinvFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Topology Filter
open UpperTheory UpperTheory.Dv UpperTheory.Dv.CoinvFin
variable {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

theorem UpperTheory.Dv.CoinvFin.isAdmissible_smInd [FiniteDimensional ℂ W] (P : Subgroup G) (σ : Representation ℂ P W) {C : Set G} (hC : IsCompact C)
    (hPC : ∀ x : G, ∃ p : P, ∃ w ∈ C, x = p * w) : IsAdmissible (smInd P σ) := by sorry
