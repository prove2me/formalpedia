-- Prove2me | Theorems.hex_f2.hex_75.Thm_GlobalTheory_CharDepth_EigExt_res_surjective_of_extends
-- name    : GlobalTheory.CharDepth.EigExt.res_surjective_of_extends
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:42:51.807529+00:00
-- url     : https://prove2.me/theorems/f275aa1a-cc86-5cd8-900c-8323a71f16b5
-- title:
--   Eig Ext: res surjective of extends
-- statement:
--   The Eig Ext construction uses the res surjective of extends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmTypeDirectionsEigenbasisValuedIntegers.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmTypeDirectionsEigenbasisValuedIntegers.lean#L18-L37

import Mathlib
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_0f.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_BiextCoeffSecondLinear
import Definitions.hex_28.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SaturationChartsHolds
import Definitions.hex_f0.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmTypeEmbeddingsIntoValuationRingStatement
import Definitions.hex_d6.hex_00.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsIsEigenBasisStatement
import Definitions.hex_25.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsEigenBasisMapFlatBaseChangeStatement
import Definitions.hex_68.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmTypeDirectionsEigenbasisValuedIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CharDepth GlobalTheory.CharDepth.EigExt

theorem GlobalTheory.CharDepth.EigExt.res_surjective_of_extends {R O : Type} [CommRing R] [CommRing O] (ι : R →+* O) {d s : ℕ}
    (u : Fin s → Fin d → R) (w : Fin d → Fin d → R) (emb : Fin s ↪ Fin d) (hw : ∀ i, w (emb i) = u i)
    (hb : ∀ v : Fin d → R, ∃! a : Fin d → R, ∀ j, ∑ k, a k * w k j = v j) :
    Function.Surjective (res (fun i j => ι (u i j))) := by sorry
