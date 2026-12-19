-- Prove2me | Theorems.hex_fe.hex_39.Thm_UpperTheory_Esk_FixedPointOrthogonalCases_isOpen_fix
-- name    : UpperTheory.Esk.FixedPointOrthogonalCases.isOpen_fix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T18:14:51.12794+00:00
-- url     : https://prove2.me/theorems/fe392111-1342-573d-a226-4200c1a748ec
-- title:
--   Fixed Point Orthogonal Cases: is Open fix
-- statement:
--   The Fixed Point Orthogonal Cases construction uses the is Open fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HyperbolicTailEstimateProof.lean#L227-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HyperbolicTailEstimateProof.lean#L227-L244

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_75.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_f4.hex_44.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Qminor
import Definitions.hex_aa.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HyperbolicTailEstimateProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Esk UpperTheory.Esk.FixedPointOrthogonalCases
open NumberField IsDedekindDomain GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.Esk.FixedPointOrthogonalCases.isOpen_fix (c : Pl F → ℕ) (hc : {w | c w ≠ 0}.Finite) (ψ : TR.Sm F 2)
    (h : ∀ u ∈ Kc c, TR.finRep F 2 u ψ = ψ) : IsOpen {u | TR.finRep F 2 u ψ = ψ} := by sorry
