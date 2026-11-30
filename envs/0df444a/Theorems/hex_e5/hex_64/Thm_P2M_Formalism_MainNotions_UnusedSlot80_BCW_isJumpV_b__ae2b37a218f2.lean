-- Prove2me | Theorems.hex_e5.hex_64.Thm_P2M_Formalism_MainNotions_UnusedSlot80_BCW_isJumpV_b__ae2b37a218f2
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_BCW_isJumpV_b__ae2b37a218f2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:05:03.605008+00:00
-- url     : https://prove2.me/theorems/e564b81e-9ca4-50f8-be62-4a6bb97c3fd7
-- title:
--   P2 M Formalism Main Notions Unused Slot80 BCW is Jump V b  ae2b37a218f2: P2 M Formalism Main Notions Unused Slot80 BCW is Jump V b  ae2b37a218f2
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 BCW is Jump V b  ae2b37a218f2 construction uses the P2 M Formalism Main Notions Unused Slot80 BCW is Jump V b  ae2b37a218f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MatOfEquiv.lean#L96-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MatOfEquiv.lean#L96-L117

import Definitions.hex_f9.hex_be.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeMapMemLattice
import Definitions.hex_98.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_Imports
import Definitions.hex_46.hex_b0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CoefExt
import Definitions.hex_0d.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJump
import Definitions.hex_e6.hex_b8.Def_Formalism_SharpRestriction_LevelLetterCocycles_MatOfEquiv
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.BCW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL LL' : Type} [Field LL] [Field LL'] [Algebra Qp LL]
    [Algebra Qp LL'] [Algebra LL LL'] [IsScalarTower Qp LL LL']
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]

theorem P2M_Formalism_MainNotions_UnusedSlot80_BCW_isJumpV_b__ae2b37a218f2 (hJ : Formalism.MainNotions.N.GlobalTheory.CoefJumpGen) {k : ℕ} (b : Module.Basis (Fin k) LL V)
    (ρ : Representation LL G V) (τ : K →ₐ[Qp] LL) (a : ℤ) :
    IsJumpV PD (bρ LL' ρ) ((IsScalarTower.toAlgHom Qp LL LL').comp τ) a ↔ IsJumpV PD ρ τ a := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«BCW».«isJumpV_bρ» := P2M_Formalism_MainNotions_UnusedSlot80_BCW_isJumpV_b__ae2b37a218f2
