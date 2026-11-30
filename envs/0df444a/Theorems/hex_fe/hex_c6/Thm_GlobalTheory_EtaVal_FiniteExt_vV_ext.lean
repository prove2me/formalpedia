-- Prove2me | Theorems.hex_fe.hex_c6.Thm_GlobalTheory_EtaVal_FiniteExt_vV_ext
-- name    : GlobalTheory.EtaVal.FiniteExt.vV_ext
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:04:21.977277+00:00
-- url     : https://prove2.me/theorems/fec6e1a6-319b-574a-880c-b786f5c356f9
-- title:
--   Finite Ext: v V ext
-- statement:
--   The Finite Ext construction uses the v V ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/FiniteExtensionRamificationEmbedding.lean#L50-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/FiniteExtensionRamificationEmbedding.lean#L50-L74

import Mathlib
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_5d.hex_73.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPoint
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_FiniteExtensionRamificationEmbedding
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.EtaForm GlobalTheory.EtaVal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.EtaVal GlobalTheory.EtaVal.FiniteExt
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.EtaVal.FiniteExt.vV_ext (g : O →+* V) (hg : Function.Injective g) (i : FractionRing O →+* FractionRing V)
    (hi : ∀ a, i (algebraMap O _ a) = algebraMap V _ (g a)) {p : O} (hp : Irreducible p) (x : FractionRing O) :
    vV V (i x) = vV V (algebraMap V (FractionRing V) (g p)) * vV O x := by sorry
