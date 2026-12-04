-- Prove2me | Theorems.hex_e8.hex_1c.Thm_GlobalTheory_ProjHol_exists_extend
-- name    : GlobalTheory.ProjHol.exists_extend
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:38:56.182194+00:00
-- url     : https://prove2.me/theorems/e81c7ec2-904b-5431-b756-d1dc2351ca86
-- title:
--   Proj Hol: exists extend
-- statement:
--   The Proj Hol construction uses the exists extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationRingStalk.lean#L30-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationRingStalk.lean#L30-L60

import Mathlib
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsStandardSmoothOfRelativeDimensionAwayJacobian
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusToAbelianVarietyConst
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RingKrullDimLeOfQuasiFinite
import Definitions.hex_b8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingStalk
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.WeierstrassCurve (scheme toSpec chartZ)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ProjHol

theorem GlobalTheory.ProjHol.exists_extend {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] {N : ℕ}
    (v : Fin (N + 1) → W.toAffine.CoordinateRing) (k : Fin (N + 1)) (hk : v k ≠ 0) :
    ∃ ψ : scheme W ⟶ PSpace K N, ψ ≫ PSpace.str K N = toSpec W ∧
      ∀ (e : W.toAffine.CoordinateRing →+* K), e (v k) ≠ 0 → ∀ hv,
        spMap e ≫ chartZ W ≫ ψ = GlobalTheory.ProjSpace.pt (e.comp (algebraMap K _)) (e ∘ v) hv := by sorry
