-- Prove2me | Theorems.hex_ff.hex_33.Thm_Formalism_MainNotions_BridgeLemma_std_sizes
-- name    : Formalism.MainNotions.BridgeLemma.std_sizes
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:56:52.7695+00:00
-- url     : https://prove2.me/theorems/ff3390df-b1aa-5fcc-a215-bea135b308ce
-- title:
--   Bridge Lemma: std sizes
-- statement:
--   The Bridge Lemma construction uses the std sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L144-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L144-L168

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge Formalism.QuantumDeterminants
variable {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT C0 : ℝ}

theorem Formalism.MainNotions.BridgeLemma.std_sizes (H : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (hCl : 8 ≤ Cl) :
    (8 : ℝ) ≤ D.R.m ∧ (D.R.m : ℝ) ≤ D.R.k ∧ 8 * (D.R.m : ℝ) ^ 2 ≤ D.R.k ∧ (D.R.k : ℝ) ^ 2 ≤ (D.s.Del : ℝ) ∧
      (1 : ℝ) ≤ D.R.f := by sorry
