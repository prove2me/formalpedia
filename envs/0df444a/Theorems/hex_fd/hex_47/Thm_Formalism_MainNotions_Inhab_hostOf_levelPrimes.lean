-- Prove2me | Theorems.hex_fd.hex_47.Thm_Formalism_MainNotions_Inhab_hostOf_levelPrimes
-- name    : Formalism.MainNotions.Inhab.hostOf_levelPrimes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T06:59:53.868229+00:00
-- url     : https://prove2.me/theorems/fd47dd2d-8d03-59cb-8b50-fbbe6a4ef679
-- title:
--   Inhab: host Of level Primes
-- statement:
--   The Inhab construction uses the host Of level Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/HostFam.lean#L340-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/HostFam.lean#L340-L341

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField
open scoped Pointwise
attribute [instance] Arith.instField Arith.instNF
variable {s B : ℕ} (A : Arith B (4 * (2 * s + 15) * 9 + 1))

theorem Formalism.MainNotions.Inhab.hostOf_levelPrimes (u0 : (Rt s).A) (T Lw : ℕ) : (hostOf A u0 T Lw).levelPrimes =
    {31, 61, A.g0, A.g1} ∪ ({T} : Finset ℕ).filter (fun p => Nat.Coprime p 16) := by sorry
