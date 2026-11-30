-- Prove2me | Theorems.hex_ee.hex_58.Thm_P2M_GlobalTheory_LevelCompare_levelMapF_snd__9c6b626babc0
-- name    : P2M_GlobalTheory_LevelCompare_levelMapF_snd__9c6b626babc0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:11:26.767553+00:00
-- url     : https://prove2.me/theorems/ee58e1ab-ee2b-5c83-b26f-b663928b40f6
-- title:
--   P2 M Global Theory Level Compare level Map F snd  9c6b626babc0: P2 M Global Theory Level Compare level Map F snd  9c6b626babc0
-- statement:
--   The P2 M Global Theory Level Compare level Map F snd  9c6b626babc0 construction uses the P2 M Global Theory Level Compare level Map F snd  9c6b626babc0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SimilitudesCorrespond.lean#L479-L483
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SimilitudesCorrespond.lean#L479-L483

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
variable {l l₂ : Level H}

theorem P2M_GlobalTheory_LevelCompare_levelMapF_snd__9c6b626babc0 (h : l.Dvd l₂) {Xo : Moduli D l} {Xo₂ : Moduli D l₂} {π : Xo₂.X ⟶ Xo.X}
    (hπ : IsOver h Xo Xo₂ π) (c : Coeff l₂) (hc : (lowerCoeff h c).F ≤ c.F) : levelMapF h hπ c ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ spMap (IntermediateField.inclusion hc).toRingHom := by sorry

alias «GlobalTheory».«LevelCompare».«levelMapF_snd'» := P2M_GlobalTheory_LevelCompare_levelMapF_snd__9c6b626babc0
