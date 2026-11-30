-- Prove2me | Theorems.hex_e7.hex_f8.Thm_Formalism_MainNotions_N_Inst_eigenspace_lemma
-- name    : Formalism.MainNotions.N.Inst.eigenspace_lemma
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:12:56.66734+00:00
-- url     : https://prove2.me/theorems/e7f899d2-b9c4-51fe-88a7-43256d81195c
-- title:
--   Inst: eigenspace lemma
-- statement:
--   The Inst construction uses the eigenspace lemma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L872-L887
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L872-L887

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Inst
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
variable {i : N.Loc}
variable {r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))}
  {ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))} {π : N.X i} {S : IdempotentChoiceData N i}

theorem Formalism.MainNotions.N.Inst.eigenspace_lemma (hG : GoodCongruenceObjects N r ρ π S) : VanishingLemma N π S := by sorry
