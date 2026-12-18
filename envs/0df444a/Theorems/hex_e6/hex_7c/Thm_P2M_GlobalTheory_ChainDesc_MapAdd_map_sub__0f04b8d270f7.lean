-- Prove2me | Theorems.hex_e6.hex_7c.Thm_P2M_GlobalTheory_ChainDesc_MapAdd_map_sub__0f04b8d270f7
-- name    : P2M_GlobalTheory_ChainDesc_MapAdd_map_sub__0f04b8d270f7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:48:01.620164+00:00
-- url     : https://prove2.me/theorems/e67c7307-f6fe-59f0-920a-ac83e6d0ac7d
-- title:
--   P2 M Global Theory Chain Desc Map Add map sub  0f04b8d270f7: P2 M Global Theory Chain Desc Map Add map sub  0f04b8d270f7
-- statement:
--   The P2 M Global Theory Chain Desc Map Add map sub  0f04b8d270f7 construction uses the P2 M Global Theory Chain Desc Map Add map sub  0f04b8d270f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixActionGeneratedAdditive.lean#L59-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixActionGeneratedAdditive.lean#L59-L77

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixActionGeneratedAdditive
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.MapAdd
variable {p h o : ℕ} {A : Type} [CommRing A] {π : A} {γ : ℕ → A} {Lie Om : Type} [AddCommGroup Lie] [Module A Lie]
  [AddCommGroup Om] [Module A Om]
variable (D : RChain p A h o π γ Lie Om)
variable {D}

theorem P2M_GlobalTheory_ChainDesc_MapAdd_map_sub__0f04b8d270f7 {N N' : Matrix (Fin h) (Fin h) ℤ} {l l' : Lie → Lie} {m m' : Om → Om}
    (H : D.Map D (RingHom.id A) N l m) (H' : D.Map D (RingHom.id A) N' l' m') :
    D.Map D (RingHom.id A) (N - N') (fun y => l y - l' y) (fun w => m w - m' w) := by sorry

alias «GlobalTheory».«ChainDesc».«MapAdd».«map_sub'» := P2M_GlobalTheory_ChainDesc_MapAdd_map_sub__0f04b8d270f7
