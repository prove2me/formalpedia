-- Prove2me | Theorems.hex_ef.hex_9c.Thm_LateralTheory_EtaleFoundations_OfRingsLoc_loc_inj
-- name    : LateralTheory.EtaleFoundations.OfRingsLoc.loc_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T13:52:15.312332+00:00
-- url     : https://prove2.me/theorems/ef9c47c4-3731-5565-bd83-dfe9af31e252
-- title:
--   Of Rings Loc: loc inj
-- statement:
--   The Of Rings Loc construction uses the loc inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/OfRingsLocalSectionsHolds.lean#L49-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/OfRingsLocalSectionsHolds.lean#L49-L62

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_ea.hex_51.Def_Development_EtaleCohomology_TateTwists_OfRingsLocalSections
import Definitions.hex_2f.hex_e8.Def_Development_EtaleCohomology_TateTwists_OfRingsLocalSectionsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.OfRingsLoc
variable {R : Type} [CommRing R] (M : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} R))

theorem LateralTheory.EtaleFoundations.OfRingsLoc.loc_inj {U : Scheme.{0}} (m : M.obj Γ(U, ⊤)) (hm : ofRings.sec M U m = 0) (u : U) :
    ∃ (V : Scheme.{0}) (j : V ⟶ U) (v : V),
      IsAffine V ∧ Etale j ∧ j v = u ∧ (M.map j.appTop).hom m = 0 := by sorry
