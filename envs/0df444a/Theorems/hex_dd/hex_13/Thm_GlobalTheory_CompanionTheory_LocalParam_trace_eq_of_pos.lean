-- Prove2me | Theorems.hex_dd.hex_13.Thm_GlobalTheory_CompanionTheory_LocalParam_trace_eq_of_pos
-- name    : GlobalTheory.CompanionTheory.LocalParam.trace_eq_of_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:12:42.516342+00:00
-- url     : https://prove2.me/theorems/dd13530f-2d1c-5c32-af91-7a9c3d9f01f4
-- title:
--   Local Param: trace eq of pos
-- statement:
--   The Local Param construction uses the trace eq of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationsOfExistenceOfSubgroup.lean#L38-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationsOfExistenceOfSubgroup.lean#L38-L65

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMemVirtualCharactersOfPowerSumEigenvalues
import Definitions.hex_5d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationsOfExistenceOfSubgroup
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalParam

theorem GlobalTheory.CompanionTheory.LocalParam.trace_eq_of_pos {V V' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
    (A B : Module.End ℂ V) (A' B' : Module.End ℂ V') (hB : B.charpoly = B'.charpoly)
    (h0 : B.charpoly.coeff 0 ≠ 0)
    (ht : ∀ k : ℕ, 0 < k → LinearMap.trace ℂ V (A * B ^ k) = LinearMap.trace ℂ V' (A' * B' ^ k)) :
    LinearMap.trace ℂ V A = LinearMap.trace ℂ V' A' := by sorry
