-- Prove2me | Theorems.hex_f1.hex_e1.Thm_P2M_GlobalTheory_Per_DcrisExact_mem_Dcris__5cde72b8e938
-- name    : P2M_GlobalTheory_Per_DcrisExact_mem_Dcris__5cde72b8e938
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:37:32.543123+00:00
-- url     : https://prove2.me/theorems/f1e123ce-e655-5d82-b5c4-189c510c2c13
-- title:
--   P2 M Global Theory Per Dcris Exact mem Dcris  5cde72b8e938: P2 M Global Theory Per Dcris Exact mem Dcris  5cde72b8e938
-- statement:
--   The P2 M Global Theory Per Dcris Exact mem Dcris  5cde72b8e938 construction uses the P2 M Global Theory Per Dcris Exact mem Dcris  5cde72b8e938 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontaineDcris.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontaineDcris.lean#L34-L36

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_c7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapDcrisEqDdRCrystallineUnramified
import Definitions.hex_54.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DcrisStrictHodgeFiltrationUnramifiedStatement
import Definitions.hex_89.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OfShortExact
import Definitions.hex_11.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineDcris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.DcrisExact
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {W : Type} [AddCommGroup W] [Module LL W] [Module Qp W] [IsScalarTower Qp LL W]

theorem P2M_GlobalTheory_Per_DcrisExact_mem_Dcris__5cde72b8e938 (ρ : Representation LL G V) (x : V ⊗[Qp] B) :
    x ∈ Dcris PD ρ ↔ ∀ g, actVB PD ρ g x = x := by sorry

alias «GlobalTheory».«Per».«DcrisExact».«mem_Dcris'» := P2M_GlobalTheory_Per_DcrisExact_mem_Dcris__5cde72b8e938
