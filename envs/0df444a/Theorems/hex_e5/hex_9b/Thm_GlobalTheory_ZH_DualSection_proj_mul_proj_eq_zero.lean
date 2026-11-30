-- Prove2me | Theorems.hex_e5.hex_9b.Thm_GlobalTheory_ZH_DualSection_proj_mul_proj_eq_zero
-- name    : GlobalTheory.ZH.DualSection.proj_mul_proj_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:25:00.788252+00:00
-- url     : https://prove2.me/theorems/e59b7056-a1a0-53f9-9c62-15ad49972a57
-- title:
--   Dual Section: proj mul proj eq zero
-- statement:
--   The Dual Section construction uses the proj mul proj eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/WeightSumDivThetaConstDotProductMem.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/WeightSumDivThetaConstDotProductMem.lean#L14-L27

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_21.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSysFFMemFinitePerpProj
import Definitions.hex_65.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FfDivFfMemOfSpecializes
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_c4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSumDivThetaConstDotProductMem
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.DualSection

theorem GlobalTheory.ZH.DualSection.proj_mul_proj_eq_zero {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] [hA : ArithBase o Ω]
    (S : ThetaSys o Ω) {T T' : AddSubgroup S.Gam} (h : T' ≤ T) (hT : S.IsoFree T) (hT' : S.IsoFree T')
    (c : T →+ ZMod S.N) (c' : T' →+ ZMod S.N) (hc : c.comp (AddSubgroup.inclusion h) ≠ c') :
    S.proj T c * S.proj T' c' = 0 := by sorry
