-- Prove2me | Theorems.hex_f7.hex_60.Thm_GlobalTheory_LevelCompare_comp_endF_eq_iff
-- name    : GlobalTheory.LevelCompare.comp_endF_eq_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:29:17.185137+00:00
-- url     : https://prove2.me/theorems/f760a06f-59e7-5f6b-bc8f-9f875729f5ac
-- title:
--   Level Compare: comp end F eq iff
-- statement:
--   The Level Compare construction uses the comp end F eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SimilitudesCorrespond.lean#L468-L473
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SimilitudesCorrespond.lean#L468-L473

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

theorem GlobalTheory.LevelCompare.comp_endF_eq_iff {Xo : Moduli D l} {r : Xo.X ⟶ Xo.X} (hr : r ≫ Xo.s = Xo.s) (c : Coeff l) {T : Scheme.{0}}
    {x y : T ⟶ Xo.XF c} (e : y ≫ pullback.snd _ _ = x ≫ pullback.snd _ _) :
    x ≫ endF r hr c = y ↔ y ≫ pullback.fst _ _ = x ≫ pullback.fst _ _ ≫ r := by sorry
