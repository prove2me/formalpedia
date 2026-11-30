-- Prove2me | Theorems.hex_f3.hex_5b.Thm_Formalism_FourierDecayAlt_P_PBF_word_transfer_mem_entrywise
-- name    : Formalism.FourierDecayAlt.P.PBF.word_transfer_mem_entrywise
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:36:40.777247+00:00
-- url     : https://prove2.me/theorems/f35bae9c-9118-54a0-8e56-212525173b5b
-- title:
--   PBF: word transfer mem entrywise
-- statement:
--   The PBF construction uses the word transfer mem entrywise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ModuleFormPositivity.lean#L181-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ModuleFormPositivity.lean#L181-L191

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_1c.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferWordEntriesMem
import Definitions.hex_df.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualKernelLemmas
import Definitions.hex_f8.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormPositivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5.HerA
open scoped ComplexConjugate
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S]
variable {𝒜 : StarSubalgebra ℂ A}

theorem Formalism.FourierDecayAlt.P.PBF.word_transfer_mem_entrywise (QQ : ℂ → M2 A) (w : List (Letter ℂ S)) (Y : ℂ) (hQ : ∀ a b, QQ Y a b ∈ 𝒜) :
    E2 𝒜 (TTw QQ w Y) := by sorry
