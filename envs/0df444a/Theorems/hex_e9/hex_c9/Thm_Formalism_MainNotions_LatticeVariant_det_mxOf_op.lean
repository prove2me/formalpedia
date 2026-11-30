-- Prove2me | Theorems.hex_e9.hex_c9.Thm_Formalism_MainNotions_LatticeVariant_det_mxOf_op
-- name    : Formalism.MainNotions.LatticeVariant.det_mxOf_op
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:22:54.420565+00:00
-- url     : https://prove2.me/theorems/e9c94b95-3263-4b3f-adaf-7d13762c7a80
-- title:
--   Lattice Variant: det mx Of op
-- statement:
--   The Lattice Variant construction uses the det mx Of op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L1045-L1048
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LinearIndependentSmulOfNeZero.lean#L1045-L1048

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open scoped TensorProduct
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
variable {O Fm : Type} [CommRing O] [AddCommGroup Fm] [Module O Fm]
  {B : Submodule O Fm} {d : ℕ} (β : Module.Basis (Fin d) O B)
variable {Λ : Type} [CommRing Λ] [Algebra O Λ] [Module.Flat O Λ]

theorem Formalism.MainNotions.LatticeVariant.det_mxOf_op (Op : Module.End O (Fm ⊗[O] Λ)) (Pm : Matrix (Fin d) (Fin d) Λ)
    {w : Fin d → Fm ⊗[O] Λ} (h : ∀ a, crd β Λ (Op (w a)) = Pm.mulVec (crd β Λ (w a))) :
    (mxOf β Λ (fun a => Op (w a))).det = Pm.det * (mxOf β Λ w).det := by sorry
