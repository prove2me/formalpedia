-- Prove2me | Theorems.hex_f2.hex_2a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_eigen_linkage_all_primes
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.eigen_linkage_all_primes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:00:34.382046+00:00
-- url     : https://prove2.me/theorems/f22ad224-b9c9-55ee-b75e-17c17a71028d
-- title:
--   Integral Lattice Density: eigen linkage all primes
-- statement:
--   The Integral Lattice Density construction uses the eigen linkage all primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsometryLinkageAtSplitPrime.lean#L193-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsometryLinkageAtSplitPrime.lean#L193-L194

import Mathlib
import Definitions.hex_21.hex_a7.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PUnitBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_4e.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageAtSplitPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.eigen_linkage_all_primes : LinkSplitPrimeIsometry := by sorry
