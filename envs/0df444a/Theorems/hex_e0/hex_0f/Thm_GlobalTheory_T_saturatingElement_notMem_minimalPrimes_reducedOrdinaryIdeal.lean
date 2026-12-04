-- Prove2me | Theorems.hex_e0.hex_0f.Thm_GlobalTheory_T_saturatingElement_notMem_minimalPrimes_reducedOrdinaryIdeal
-- name    : GlobalTheory.T.saturatingElement_notMem_minimalPrimes_reducedOrdinaryIdeal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:14:48.603884+00:00
-- url     : https://prove2.me/theorems/e00f39df-3d70-5529-a088-ae31822108b9
-- title:
--   T: saturating Element not Mem minimal Primes reduced Ordinary Ideal
-- statement:
--   The T construction uses the saturating Element not Mem minimal Primes reduced Ordinary Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/SaturatingElementNotMemMinimalPrimesReducedOrdinStatement.lean#L7-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/SaturatingElementNotMemMinimalPrimesReducedOrdinStatement.lean#L7-L22

import Mathlib
import Definitions.hex_2e.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_SaturatingElementNotMemMinimalPrimesReducedOrdin
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_4d.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_SaturatingElementNotMemMinimalPrimesReducedOrdinStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.saturatingElement_notMem_minimalPrimes_reducedOrdinaryIdeal : ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] (D : Dat3 l O) (U : D.Univ), ∀ P ∈ (GlobalTheory.OrdLoc.Icr D U).minimalPrimes, GlobalTheory.OrdLoc.del D U.r.hom ∉ P := by sorry
