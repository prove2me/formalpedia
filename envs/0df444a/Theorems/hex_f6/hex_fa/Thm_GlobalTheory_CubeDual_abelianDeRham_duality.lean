-- Prove2me | Theorems.hex_f6.hex_fa.Thm_GlobalTheory_CubeDual_abelianDeRham_duality
-- name    : GlobalTheory.CubeDual.abelianDeRham_duality
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T09:39:16.403327+00:00
-- url     : https://prove2.me/theorems/f6fa73d0-9dde-51b6-8eae-8d02e0b90ed3
-- title:
--   Cube Dual: abelian De Rham duality
-- statement:
--   The Cube Dual construction uses the abelian De Rham duality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianDeRhamPoincareDualityOfCubeDual.lean#L61-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianDeRhamPoincareDualityOfCubeDual.lean#L61-L94

import Mathlib
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_f4.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomOfClassifying
import Definitions.hex_2e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDualOfIso
import Definitions.hex_22.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeIsIsoOfMonoSameDimensionStatement
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamPoincareDualityOfCubeDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CubeDual

theorem GlobalTheory.CubeDual.abelianDeRham_duality : GlobalTheory.Published.CubeTheorem → GlobalTheory.Published.DualAbelianScheme →
    GlobalTheory.Published.PoincareDeRhamDuality → GlobalTheory.Published.AbelianDeRham.Free → GlobalTheory.Published.AbelianDeRham.Duality := by sorry
