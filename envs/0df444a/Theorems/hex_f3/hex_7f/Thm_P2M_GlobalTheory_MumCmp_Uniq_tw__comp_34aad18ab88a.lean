-- Prove2me | Theorems.hex_f3.hex_7f.Thm_P2M_GlobalTheory_MumCmp_Uniq_tw__comp_34aad18ab88a
-- name    : P2M_GlobalTheory_MumCmp_Uniq_tw__comp_34aad18ab88a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:24:24.986231+00:00
-- url     : https://prove2.me/theorems/f37f2e59-cb59-5208-afc6-502a3dcc1e49
-- title:
--   P2 M Global Theory Mum Cmp Uniq tw  comp 34aad18ab88a: P2 M Global Theory Mum Cmp Uniq tw  comp 34aad18ab88a
-- statement:
--   The P2 M Global Theory Mum Cmp Uniq tw  comp 34aad18ab88a construction uses the P2 M Global Theory Mum Cmp Uniq tw  comp 34aad18ab88a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyIsPullDegOfSameTorusTwist.lean#L143-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyIsPullDegOfSameTorusTwist.lean#L143-L152

import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValPsiZero
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_fa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyIsPullDegOfSameTorusTwist
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.MumCmp GlobalTheory.MumCmp.Uniq
variable {R : Type} [CommRing R] [IsDomain R]

theorem P2M_GlobalTheory_MumCmp_Uniq_tw__comp_34aad18ab88a (D₀ D₂ D : DegPre R) (Φ : D₂.P.A ⟶ D₀.P.A) (β : D₀.P.A ⟶ D.P.A) (b : 𝟙_ (Over (Sp R)) ⟶ D.P.A)
    (i : Fin 3) : twφ D₂ D (Φ ≫ β) b i = Φ.left ≫ twφ D₀ D β b i := by sorry

alias «GlobalTheory».«MumCmp».«Uniq».«twφ_comp» := P2M_GlobalTheory_MumCmp_Uniq_tw__comp_34aad18ab88a
