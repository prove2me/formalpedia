-- Prove2me | Theorems.hex_ea.hex_6e.Thm_P2M_UpperTheory_Comparison__windowInequality_of_artinInputs_6b3c924687e5
-- name    : P2M_UpperTheory_Comparison__windowInequality_of_artinInputs_6b3c924687e5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:47:56.881058+00:00
-- url     : https://prove2.me/theorems/ea6ef3a2-b2eb-5f64-924c-dccb1d6364fc
-- title:
--   P2 M Upper Theory Comparison  window Inequality of artin Inputs 6b3c924687e5: P2 M Upper Theory Comparison  window Inequality of artin Inputs 6b3c924687e5
-- statement:
--   The P2 M Upper Theory Comparison  window Inequality of artin Inputs 6b3c924687e5 construction uses the P2 M Upper Theory Comparison  window Inequality of artin Inputs 6b3c924687e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimitiveCosets/WindowInequalityOfArtinInputs.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimitiveCosets/WindowInequalityOfArtinInputs.lean#L17-L25

import Definitions.hex_58.hex_de.Def_Development_AutomorphicArithmetic_PrimitiveCosets_CoreGm
import Definitions.hex_b7.hex_4f.Def_Development_AutomorphicArithmetic_PrimitiveCosets_Imports
import Definitions.hex_af.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopWin
import Definitions.hex_fc.hex_6d.Def_Development_AutomorphicArithmetic_PrimitiveCosets_WindowInequalityOfArtinInputs
import Theorems.hex_b0.hex_3f.Thm_Deduction_CharacterBalanceMoves_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Comparison₂
open Formalism.HC Formalism.MainNotions Formalism.BasicNotions
variable {Fam : ℝ → Type 1} {core : ∀ {eps : ℝ}, Fam eps → FamCore eps}
  {Tied : ∀ {eps : ℝ}, Fam eps → (eD eL K cHH eK CL x : ℝ) → Prop}

theorem P2M_UpperTheory_Comparison__windowInequality_of_artinInputs_6b3c924687e5
    (h : ∀ {eps : ℝ} (Fm : Fam eps) (eD eL K cHH eK CL x : ℝ), Tied Fm eD eL K cHH eK CL x → FamCoreConstantBounds (core Fm) eD eL K cHH eK x)
    (Λ : Level) : ChebyshevInequalityOnWindows @core @Tied Λ := by sorry

alias «UpperTheory».«Comparison₂».«windowInequality_of_artinInputs» := P2M_UpperTheory_Comparison__windowInequality_of_artinInputs_6b3c924687e5
