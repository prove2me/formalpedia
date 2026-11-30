-- Prove2me | Theorems.hex_f0.hex_4b.Thm_Formalism_MainNotions_G_ColumnFamilies_dualWeight_eq_neg_lowestWeight
-- name    : Formalism.MainNotions.G.ColumnFamilies.dualWeight_eq_neg_lowestWeight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:34:00.500145+00:00
-- url     : https://prove2.me/theorems/f04ba281-56b9-5f0b-a7e3-5feb26f1582e
-- title:
--   Column Families: dual Weight eq neg lowest Weight
-- statement:
--   The Column Families construction uses the dual Weight eq neg lowest Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/NablaDualLatticeOfIrreducibleLowestGenerated.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/NablaDualLatticeOfIrreducibleLowestGenerated.lean#L36-L36

import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Definitions.hex_7f.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_NablaDualLatticeOfIrreducibleLowestGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.G.ColumnFamilies.dualWeight_eq_neg_lowestWeight {n : ℕ} (mu : Fin n → ℤ) : dualWt mu = -lowWt mu := by sorry
