-- Prove2me | Theorems.hex_f9.hex_a1.Thm_GlobalTheory_CechPer_isPer_unique
-- name    : GlobalTheory.CechPer.isPer_unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:26:31.920134+00:00
-- url     : https://prove2.me/theorems/f9a19eb1-f641-5f59-9c48-5af16be0feb0
-- title:
--   Cech Per: is Per unique
-- statement:
--   The Cech Per construction uses the is Per unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPerUnique.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPerUnique.lean#L9-L13

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_48.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeRhamPeriodsLinearStatement
import Definitions.hex_11.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCechDeRhamPeriodsZeroClassEqZeroStatement
import Definitions.hex_11.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.CechPer.isPer_unique : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), ∀ x q q', IsPer u.ex u.Λ x q → IsPer u.ex u.Λ x q' → q = q' := by sorry
