-- Prove2me | Theorems.hex_dd.hex_4a.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_trace_asAlgebraHom
-- name    : Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.trace_asAlgebraHom
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:47:18.290496+00:00
-- url     : https://prove2.me/theorems/dd4a1c28-ecbe-4560-b5a1-c4e1599c67c5
-- title:
--   Galois Irreducibility: trace as Algebra Hom
-- statement:
--   The Galois Irreducibility construction uses the trace as Algebra Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/LocalEstimateIVOfTypeSetWeight.lean#L1025-L1040
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/LocalEstimateIVOfTypeSetWeight.lean#L1025-L1040

import Definitions.hex_7e.hex_ab.Def_Formalism_PadicSubsetSums_CentralIdempotents_EigenbasisOfDistinctRoots
import Definitions.hex_01.hex_3f.Def_Formalism_PadicSubsetSums_StableGradedCounts_PropositionOneCentralCount
import Definitions.hex_b0.hex_34.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRDivisorDegreeSubSum
import Definitions.hex_8d.hex_8c.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRCycleProbSum
import Definitions.hex_3e.hex_b1.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRPrimeRecipSum
import Definitions.hex_f2.hex_7f.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRLemmaLWeight
import Definitions.hex_2b.hex_c0.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRPrimeToPartEqIff
import Definitions.hex_d8.hex_48.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRPrimeToPartSpec
import Definitions.hex_7f.hex_27.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRLemmaP
import Definitions.hex_91.hex_d3.Def_Formalism_GaloisIrreducibility_NoSolvableTransitive
import Definitions.hex_ab.hex_a0.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRCentralIdemSelfAdjoint
import Definitions.hex_06.hex_c4.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRIrredCountUpper
import Definitions.hex_1a.hex_ac.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRSquarefreeCount
import Definitions.hex_c3.hex_3b.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRTypeCountExact
import Definitions.hex_b7.hex_36.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRCycleTypeProb
import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
open scoped ComplexOrder
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.GaloisIrreducibility

theorem Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.trace_asAlgebraHom {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (e : MonoidAlgebra ℂ G) :
    LinearMap.trace ℂ V (ρ.asAlgebraHom e) = ∑ h, e.coeff h * ρ.character h := by sorry
