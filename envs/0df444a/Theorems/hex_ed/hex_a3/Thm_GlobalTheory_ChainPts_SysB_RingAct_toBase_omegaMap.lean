-- Prove2me | Theorems.hex_ed.hex_a3.Thm_GlobalTheory_ChainPts_SysB_RingAct_toBase_omegaMap
-- name    : GlobalTheory.ChainPts.SysB.RingAct.toBase_omegaMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:51:50.695487+00:00
-- url     : https://prove2.me/theorems/eda3e43b-84d0-5f1e-a65c-729cf9ffa854
-- title:
--   Ring Act: to Base omega Map
-- statement:
--   The Ring Act construction uses the to Base omega Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BarSmulDualVec.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BarSmulDualVec.lean#L79-L81

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_27.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarSmulDualVec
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
open CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.GroupBplus (IsPropG TorsionMap dualVec EF_dualVec)
open GlobalTheory.RingChain
open GlobalTheory.PDivGroup GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.RingAct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {G H : PDivGroup p O}
variable (O' : Type) [CommRing O'] [Algebra O O']

theorem GlobalTheory.ChainPts.SysB.RingAct.toBase_omegaMap (f : G ⟶ H) (w : H.omega) :
    (G.toBase O').omega (omegaMap G H f w) = omegaMap _ _ (PDivGroup.baseChangeMap O' f) ((H.toBase O').omega w) := by sorry
