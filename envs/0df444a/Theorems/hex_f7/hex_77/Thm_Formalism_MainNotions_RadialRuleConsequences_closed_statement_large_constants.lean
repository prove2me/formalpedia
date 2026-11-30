-- Prove2me | Theorems.hex_f7.hex_77.Thm_Formalism_MainNotions_RadialRuleConsequences_closed_statement_large_constants
-- name    : Formalism.MainNotions.RadialRuleConsequences.closed_statement_large_constants
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:06:54.158645+00:00
-- url     : https://prove2.me/theorems/f777ba88-008c-56e3-baeb-f6df87e1b7af
-- title:
--   Radial Rule Consequences: closed statement large constants
-- statement:
--   The Radial Rule Consequences construction uses the closed statement large constants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RadialLemmaE.lean#L313-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RadialLemmaE.lean#L313-L321

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_f9.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyBlockLiftEstimate
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Polynomial
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RadialRuleConsequences
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR

theorem Formalism.MainNotions.RadialRuleConsequences.closed_statement_large_constants (𝒞 : Formalism.MainNotions.FamClass) (H : UniformExportStatement) (CB Co Cd Cv C1 C2 Cs c C₁ : ℝ) :
    Formalism.MainNotions.Closed 𝒞 (fun Fm _ => KudlaFamilyStatement Fm CB Co Cd Cv C1 C2 Cs c C₁ (sCl Fm) (sCl Fm) (sCl Fm) (sCl Fm)) := by sorry
