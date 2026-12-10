-- Prove2me | Theorems.hex_e7.hex_2a.Thm_GlobalTheory_CompanionTheory_TrivFlat_spread
-- name    : GlobalTheory.CompanionTheory.TrivFlat.spread
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T10:01:13.564804+00:00
-- url     : https://prove2.me/theorems/e72a79d9-c3ac-51f3-92dd-43e6151bf1bb
-- title:
--   Triv Flat: spread
-- statement:
--   The Triv Flat construction uses the spread property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SpecMapAppFromSpec.lean#L51-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SpecMapAppFromSpec.lean#L51-L111

import Mathlib
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_10.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SpecMapAppFromSpec
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_00.hex_00.Thm_GlobalTheory_PushInv_spread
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual CompanionTheory.ObstructionTrivialLocus
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TrivFlat

theorem GlobalTheory.CompanionTheory.TrivFlat.spread {C : Type} [CommRing C] [IsNoetherianRing C] (I p : Ideal C) [p.IsPrime] (g : ℕ)
    (f : Fin g → Localization.AtPrime p)
    (hf : Ideal.span (Set.range f) = I.map (algebraMap C (Localization.AtPrime p))) :
    ∃ h : C, h ∉ p ∧ ∀ (C' : Type) [CommRing C'] [Algebra C C'] [IsLocalization.Away h C'],
      ∃ f' : Fin g → C', Ideal.span (Set.range f') = I.map (algebraMap C C') := by sorry
