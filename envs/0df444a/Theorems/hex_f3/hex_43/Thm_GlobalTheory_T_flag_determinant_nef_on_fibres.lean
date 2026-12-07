-- Prove2me | Theorems.hex_f3.hex_43.Thm_GlobalTheory_T_flag_determinant_nef_on_fibres
-- name    : GlobalTheory.T.flag_determinant_nef_on_fibres
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:57:15.499414+00:00
-- url     : https://prove2.me/theorems/f3436c2e-61d1-5a59-b1bf-54ff02e09727
-- title:
--   T: flag determinant nef on fibres
-- statement:
--   The T construction uses the flag determinant nef on fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDeterminantNefOnFibresStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDeterminantNefOnFibresStatement.lean#L9-L10

import Mathlib
import Definitions.hex_05.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDeterminantNefOnFibres
import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_60.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDeterminantNefOnFibresStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.Cartier
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flag_determinant_nef_on_fibres : ∀ (ι : Type) [Fintype ι] (N : ℕ) (τ : ι) (l : Fin (N + 1)), GlobalTheory.ArInt.NefFib (flDet τ l : GlobalTheory.HermLB (flStr ι N)) := by sorry
