-- Prove2me | Theorems.hex_e9.hex_55.Thm_GlobalTheory_RowLevIndex_range_incl
-- name    : GlobalTheory.RowLevIndex.range_incl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:43:52.76653+00:00
-- url     : https://prove2.me/theorems/e955aa62-33e6-5e8b-aa8b-db9262fe363e
-- title:
--   Row Lev Index: range incl
-- statement:
--   The Row Lev Index construction uses the range incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowLevelPrincipalFirstBlockIndexEqCard.lean#L115-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowLevelPrincipalFirstBlockIndexEqCard.lean#L115-L138

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_5a.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowLevelPrincipalFirstBlockIndexEqCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Matrix
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.RowLevIndex
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs)

theorem GlobalTheory.RowLevIndex.range_incl : (incl Ch sel mu P).range = (blkMap Ch sel mu P).ker := by sorry
