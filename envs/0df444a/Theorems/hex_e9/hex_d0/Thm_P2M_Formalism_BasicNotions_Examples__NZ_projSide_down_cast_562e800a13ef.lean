-- Prove2me | Theorems.hex_e9.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__NZ_projSide_down_cast_562e800a13ef
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_projSide_down_cast_562e800a13ef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:56:58.478638+00:00
-- url     : https://prove2.me/theorems/e9d00f95-a315-5332-875e-6bc9220e6820
-- title:
--   P2 M Formalism Basic Notions Examples  NZ proj Side down cast 562e800a13ef: P2 M Formalism Basic Notions Examples  NZ proj Side down cast 562e800a13ef
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ proj Side down cast 562e800a13ef construction uses the P2 M Formalism Basic Notions Examples  NZ proj Side down cast 562e800a13ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowR.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowR.lean#L45-L49

import Definitions.hex_ec.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowQ
import Definitions.hex_81.hex_c1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowR
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (D : D7) (c : CentralCharacterOne D)
  (χ0 : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd)) →ₐ[ℂ] ℂ) (h0 : χ0 ⟨D.ntypes.e0, c.cen⟩ = 0)
  (hm : D.R.m ≠ 0) {n : ℕ} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] (b : OrthonormalBasis (Fin n) ℂ EE) (a n1 : ℕ) (hn : n ≤ n1) (h1 : n1 ≤ a)
local notation "PS" => (projSide D c χ0 h0 hm b a n1 hn h1)

theorem P2M_Formalism_BasicNotions_Examples__NZ_projSide_down_cast_562e800a13ef (μ) : ∀ (j : ℕ) (h : j ≠ 0),
    (PS).downTo μ j ∘ₗ (castTop EE (En a) j h).symm.toLinearEquiv.toLinearMap = prB b a (hn.trans h1)
  := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«projSide_down_cast» := P2M_Formalism_BasicNotions_Examples__NZ_projSide_down_cast_562e800a13ef
