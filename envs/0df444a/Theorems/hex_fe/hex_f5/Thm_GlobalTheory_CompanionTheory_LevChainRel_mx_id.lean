-- Prove2me | Theorems.hex_fe.hex_f5.Thm_GlobalTheory_CompanionTheory_LevChainRel_mx_id
-- name    : GlobalTheory.CompanionTheory.LevChainRel.mx_id
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:55:24.227668+00:00
-- url     : https://prove2.me/theorems/fef5aae3-8cb9-5b0f-bd15-fff77152e01a
-- title:
--   Lev Chain Rel: mx id
-- statement:
--   The Lev Chain Rel construction uses the mx id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L193-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L193-L203

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_25.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRelationsReal
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.LvChain
open Formalism.REAL (GlRel)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevChainRel
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.LevChainRel.mx_id {lev : Fin n → ℕ} (hm : Monotone lev) (s t : Bool) {a b c d : Fin n} (hab : lev a = lev b)
    (hcd : lev c = lev d) (l k : Lt n) :
    ∑ j, Mx lev t c d l j * Mx lev s a b j k - ∑ j, Mx lev s a b l j * Mx lev t c d j k =
      (if b = c then Mx lev (xor s t) a d l k else 0) - (if d = a then Mx lev (xor s t) c b l k else 0) := by sorry
