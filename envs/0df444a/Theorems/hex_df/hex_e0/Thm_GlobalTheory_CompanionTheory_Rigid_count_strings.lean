-- Prove2me | Theorems.hex_df.hex_e0.Thm_GlobalTheory_CompanionTheory_Rigid_count_strings
-- name    : GlobalTheory.CompanionTheory.Rigid.count_strings
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:04:22.602496+00:00
-- url     : https://prove2.me/theorems/dfe07a12-3dbd-5ef6-a356-270866a79ae1
-- title:
--   Rigid: count strings
-- statement:
--   The Rigid construction uses the count strings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultisetOfStringsDeterminesPointsDegrees.lean#L41-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultisetOfStringsDeterminesPointsDegrees.lean#L41-L54

import Mathlib
import Definitions.hex_e5.hex_0e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_ResidualRigidity_StringsTwo
import Definitions.hex_ed.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultisetOfStringsDeterminesPointsDegrees
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DiscSpec
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rigid
open Classical

theorem GlobalTheory.CompanionTheory.Rigid.count_strings {X ι : Type} [Fintype ι] (p : ι → X) (d : ι → ℕ) (x : X) (m : ℕ) (hm : 1 ≤ m) :
    (GlobalTheory.Rigid.strings p d).count (x, ((m : ℝ) - 1) / 2) =
      (Finset.univ.filter fun i => p i = x ∧ m ≤ d i ∧ Even (d i - m)).card := by sorry
