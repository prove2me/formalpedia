-- Prove2me | Theorems.hex_de.hex_0f.Thm_GlobalTheory_ChainQuotFree_of_equiv
-- name    : GlobalTheory.ChainQuotFree.of_equiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:44:12.347073+00:00
-- url     : https://prove2.me/theorems/de0fda65-53c9-559c-b39a-96d4a65f0374
-- title:
--   Chain Quot Free: of equiv
-- statement:
--   The Chain Quot Free construction uses the of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalChainsGlueQuotientModule.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalChainsGlueQuotientModule.lean#L24-L36

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_98.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulHomEqZeroOfCover
import Definitions.hex_5b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueQuotientModule
import Theorems.hex_34.hex_af.Thm_GlobalTheory_AddLaw_Represents_of_equiv
import Theorems.hex_af.hex_65.Thm_GlobalTheory_PolFan_IsPolFanOn_of_equiv
import Theorems.hex_2a.hex_07.Thm_GlobalTheory_TorsorUnit_IsTorsorOn_of_equiv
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
noncomputable section
open GlobalTheory GlobalTheory.ChainQuotFree

theorem GlobalTheory.ChainQuotFree.of_equiv {p : ℕ} {A : Type} [CommRing A] {h o : ℕ} {π : A} {γ : ℕ → A} {Lie Om : Type} [AddCommGroup Lie]
    [Module A Lie] [AddCommGroup Om] [Module A Om] (C : RChain p A h o π γ Lie Om) {n : ℕ} (hn : n < o) {N : Type}
    [AddCommGroup N] [Module A N] (e : Qt (C.L n) (C.L (n + 1)) ≃ₗ[A] N) :
    Module.Finite A N ∧ (∀ s : N, γ n • s = 0) ∧
      Module.Projective (A ⧸ Ideal.span {γ n}) ((A ⧸ Ideal.span {γ n}) ⊗[A] N) := by sorry
