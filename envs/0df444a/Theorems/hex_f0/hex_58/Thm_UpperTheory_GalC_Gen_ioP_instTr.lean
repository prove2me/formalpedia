-- Prove2me | Theorems.hex_f0.hex_58.Thm_UpperTheory_GalC_Gen_ioP_instTr
-- name    : UpperTheory.GalC.Gen.ioP_instTr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:19:04.950243+00:00
-- url     : https://prove2.me/theorems/f05874f5-7e96-5630-88bd-ee7c08abf027
-- title:
--   Gen: io P inst Tr
-- statement:
--   The Gen construction uses the io P inst Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/BuDefQEta.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/BuDefQEta.lean#L56-L57

import Definitions.hex_73.hex_75.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NStageTrivialCharacterCoeffEqAlt
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_ef.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_BuDefQEta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Gen
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.HeightCounting
variable {D : D7} (Λ : Raw D)
set_option maxHeartbeats 1600000
variable {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (a b : G.HH D → ℤ) (p j : ℕ)

theorem UpperTheory.GalC.Gen.ioP_instTr : G.ioP (instTr Λ X) K a b p = G.ioP X K a b p := by sorry
