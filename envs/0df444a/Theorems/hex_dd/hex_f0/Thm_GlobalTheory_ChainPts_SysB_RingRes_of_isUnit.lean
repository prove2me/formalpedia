-- Prove2me | Theorems.hex_dd.hex_f0.Thm_GlobalTheory_ChainPts_SysB_RingRes_of_isUnit
-- name    : GlobalTheory.ChainPts.SysB.RingRes.of_isUnit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:49:41.491145+00:00
-- url     : https://prove2.me/theorems/ddf0b85c-20a3-5799-b606-5785a88e1354
-- title:
--   Ring Res: of is Unit
-- statement:
--   The Ring Res construction uses the of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaMapPolBCBijective.lean#L62-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaMapPolBCBijective.lean#L62-L85

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_5a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageFiniteProjective
import Definitions.hex_79.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapPolBCBijective
import Theorems.hex_ca.hex_c9.Thm_GlobalTheory_Cartier_IsRegularFn_of_isUnit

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
open CategoryTheory NumberField WithConv
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.RingChain
open GlobalTheory.GroupBplus (IsPropG TorsionMap dualVec)
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.RingRes
variable {A A' R : Type} [CommRing A] [CommRing A'] [CommRing R]

theorem GlobalTheory.ChainPts.SysB.RingRes.of_isUnit {p h o : ℕ} {π : A} {γ : ℕ → A} {Lie Om : Type} [AddCommGroup Lie] [Module A Lie] [AddCommGroup Om]
    [Module A Om] {π' : A'} {γ' : ℕ → A'} {Lie' Om' : Type} [AddCommGroup Lie'] [Module A' Lie'] [AddCommGroup Om']
    [Module A' Om'] (C : RChain p A h o π γ Lie Om) (C' : RChain p A' h o π' γ' Lie' Om') (φ : A →+* A') (l : Lie → Lie')
    (m : Om → Om') (hp : IsUnit (p : A')) (hd : π ∣ (p : A)) (hπ : π' = φ π) :
    (∀ k, C'.L k = Submodule.span A' (piMap φ (Fin h) '' (C.L k : Set (Fin h → A)))) ∧ C.Map C' φ 1 l m := by sorry
