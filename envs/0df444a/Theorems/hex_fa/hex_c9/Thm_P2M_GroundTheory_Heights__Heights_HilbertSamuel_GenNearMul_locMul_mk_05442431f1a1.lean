-- Prove2me | Theorems.hex_fa.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_locMul_mk_05442431f1a1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_locMul_mk_05442431f1a1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:58:28.908302+00:00
-- url     : https://prove2.me/theorems/fac9f00d-2ecf-5926-9838-2b7cb2d4bc42
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul loc Mul mk 05442431f1a1: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul loc Mul mk 05442431f1a1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul loc Mul mk 05442431f1a1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul loc Mul mk 05442431f1a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearMul.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearMul.lean#L93-L96

import Mathlib
import Definitions.hex_67.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearMul
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_c5.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearMul
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
  {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
  {W : Ideal (MRingOver S ι)}
variable (T : Submonoid (MRingOver S ι))

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_locMul_mk_05442431f1a1 (hW : W ≤ Module.annihilator (MRingOver S ι) M) (a : MRingOver S ι ⧸ W) (s : T) (m : M)
    (t : T) : locMul T hW (LocalizedModule.mk a s) (LocalizedModule.mk m t) =
      LocalizedModule.mk (act hW a m) (s * t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenNearMul».«locMul_mk» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_locMul_mk_05442431f1a1
