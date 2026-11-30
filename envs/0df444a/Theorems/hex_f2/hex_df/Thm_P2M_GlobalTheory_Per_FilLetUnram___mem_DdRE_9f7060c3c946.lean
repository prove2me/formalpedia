-- Prove2me | Theorems.hex_f2.hex_df.Thm_P2M_GlobalTheory_Per_FilLetUnram___mem_DdRE_9f7060c3c946
-- name    : P2M_GlobalTheory_Per_FilLetUnram___mem_DdRE_9f7060c3c946
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:58:14.738922+00:00
-- url     : https://prove2.me/theorems/f2df821b-46aa-4113-a62b-db1d8d22c47e
-- title:
--   P2 M Global Theory Per Fil Let Unram   mem Dd RE 9f7060c3c946: P2 M Global Theory Per Fil Let Unram   mem Dd RE 9f7060c3c946
-- statement:
--   The P2 M Global Theory Per Fil Let Unram   mem Dd RE 9f7060c3c946 construction uses the P2 M Global Theory Per Fil Let Unram   mem Dd RE 9f7060c3c946 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ISupIndepDdRE.lean#L40-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ISupIndepDdRE.lean#L40-L56

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLines
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.FilLetUnram
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)

theorem P2M_GlobalTheory_Per_FilLetUnram___mem_DdRE_9f7060c3c946 (hs : Function.Surjective (algebraMap K₀ K)) (τ : K →ₐ[Qp] LL)
    {d : V ⊗[Qp] B} (hd : d ∈ DcrisL PD ρ (τ.comp (IsScalarTower.toAlgHom Qp K₀ K))) :
    ιV PD (LL := LL) (V := V) d ∈ DdRE PD ρ τ := by sorry

alias «GlobalTheory».«Per».«FilLetUnram».«ι_mem_DdRE» := P2M_GlobalTheory_Per_FilLetUnram___mem_DdRE_9f7060c3c946
