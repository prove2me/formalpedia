-- Prove2me | Theorems.hex_f2.hex_72.Thm_GlobalTheory_CompanionTheory_CIFlatPf_flat_localization
-- name    : GlobalTheory.CompanionTheory.CIFlatPf.flat_localization
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T10:00:13.58712+00:00
-- url     : https://prove2.me/theorems/f2723c2e-abf3-5931-b8a0-b4fa49f0bb93
-- title:
--   CIFlat Pf: flat localization
-- statement:
--   The CIFlat Pf construction uses the flat localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CechFlatComplex.lean#L248-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CechFlatComplex.lean#L248-L306

import Mathlib
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_04.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FlatQuotientWeaklyRegular
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_3d.hex_06.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_RegularSmooth
import Definitions.hex_eb.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocalizationOfIsStandardSmooth
import Definitions.hex_32.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CechFlatComplex
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct RingTheory.Sequence
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CIFlatPf

theorem GlobalTheory.CompanionTheory.CIFlatPf.flat_localization (R C : Type) [CommRing R] [IsNoetherianRing R] [CommRing C] [Algebra R C] (g : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension g R C] (f : Fin g → C)
    [Algebra.QuasiFinite R (C ⧸ Ideal.span (Set.range f))] (q : Ideal C) [q.IsPrime] :
    Module.Flat R (Localization.AtPrime q ⧸ (Ideal.span (Set.range f)).map (algebraMap C (Localization.AtPrime q))) := by sorry
