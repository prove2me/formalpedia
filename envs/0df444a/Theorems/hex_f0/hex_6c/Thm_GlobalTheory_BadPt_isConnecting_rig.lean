-- Prove2me | Theorems.hex_f0.hex_6c.Thm_GlobalTheory_BadPt_isConnecting_rig
-- name    : GlobalTheory.BadPt.isConnecting_rig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:41:38.07638+00:00
-- url     : https://prove2.me/theorems/f06c8d85-a5f4-55fd-977f-d0d7effd27aa
-- title:
--   Bad Pt: is Connecting rig
-- statement:
--   The Bad Pt construction uses the is Connecting rig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedExtensionLagrangianSign.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedExtensionLagrangianSign.lean#L67-L71

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_ed.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeBijectiveOfPEqZero
import Definitions.hex_d0.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionLagrangianSign
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BadPt
variable {p : ℕ} [Fact p.Prime] {R K : Type} [CommRing R] [Field K] [Algebra R K]
  {Γ' : PDivGroup p R} {𝒜 : PDivGroup p K}

theorem GlobalTheory.BadPt.isConnecting_rig {S S' : Type} [CommRing S] [CommRing S'] {σ : S →+* S'} {G : PDivGroup p S}
    {G' : PDivGroup p S'} (s : SemiHom σ G' G) {y : G.RigExt} {b : G.A 1} (h : G.IsConnecting (G.rigToExt y) b) :
    G'.IsConnecting (G'.rigToExt (s.rig y)) (s.app 1 b) := by sorry
