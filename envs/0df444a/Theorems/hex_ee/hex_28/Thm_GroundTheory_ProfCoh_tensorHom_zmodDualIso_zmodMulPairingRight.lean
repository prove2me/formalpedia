-- Prove2me | Theorems.hex_ee.hex_28.Thm_GroundTheory_ProfCoh_tensorHom_zmodDualIso_zmodMulPairingRight
-- name    : GroundTheory.ProfCoh.tensorHom_zmodDualIso_zmodMulPairingRight
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:42:11.288528+00:00
-- url     : https://prove2.me/theorems/ee28c131-7268-568c-99f7-142ae4afbb98
-- title:
--   Prof Coh: tensor Hom zmod Dual Iso zmod Mul Pairing Right
-- statement:
--   The Prof Coh construction uses the tensor Hom zmod Dual Iso zmod Mul Pairing Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs.lean#L111-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs.lean#L111-L123

import Mathlib
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
variable {n : ℕ} [NeZero n] (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
omit [NeZero n]

theorem GroundTheory.ProfCoh.tensorHom_zmodDualIso_zmodMulPairingRight {K : Type u} [Group K]
    (E : Rep.{u} (ULift.{u} ℤ) K) (hE : ∀ d : E, n • d = 0) :
    ((zmodDualIso n E hE).hom ⊗ₘ 𝟙 (zmodRep.{u} K n)) ≫ zmodMulPairingRight n E hE =
      dualEvalPairing E (zmodRep.{u} K n) := by sorry
