-- Prove2me | Theorems.hex_fd.hex_65.Thm_UpperTheory_Gal_G3_pWitEx
-- name    : UpperTheory.Gal.G3.pWitEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:18:52.052331+00:00
-- url     : https://prove2.me/theorems/fd65acb6-0b17-5f66-8e6f-34f033c0b615
-- title:
--   G3: p Wit Ex
-- statement:
--   The G3 construction uses the p Wit Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PWitEx.lean#L32-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PWitEx.lean#L32-L72

import Definitions.hex_e5.hex_83.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_TransCancel
import Definitions.hex_8b.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenModelBaseChangeUniv
import Definitions.hex_d6.hex_62.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsLevelObjPullbackOfCharZero
import Definitions.hex_27.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PWitEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo UpperTheory.Gal.G3
open UpperTheory.Gal.Int.Geo (Lv IsTrans Integ KS Mem FEt KSEx KSNice)
open scoped TensorProduct
universe u

theorem UpperTheory.Gal.G3.pWitEx :
    KNBasic → GenSm → Rigid → WitForget → WitDeep → DescMap → TransIso → TransCancel → TransDesc → WitEx := by sorry
