-- Prove2me | Theorems.hex_ec.hex_ad.Thm_GlobalTheory_JSW_Central_apply_scalar
-- name    : GlobalTheory.JSW.Central.apply_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:24:52.159617+00:00
-- url     : https://prove2.me/theorems/ecad9852-8c21-5246-9b58-d2e30eec67e0
-- title:
--   Central: apply scalar
-- statement:
--   The Central construction uses the apply scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ApplyScalar.lean#L21-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ApplyScalar.lean#L21-L44

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_0a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ApplyScalar
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CuspRep GlobalTheory.UnitaryBC GroundTheory.Global.IdeleGroup Formalism.L2.Host
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Central

theorem GlobalTheory.JSW.Central.apply_scalar (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a)
    (ω : HChar E) (hω : π.HasCentChar ω) (φ : Sm E a) (hφ : φ ∈ π.V ∨ φ.1 ∈ GlobalTheory.JSW.mspan π)
    (z : Neutral.B1.Ideles E) (g : GA E a) :
    φ.1 (GeneralLinearGroup.scalar (Fin a) z * g) = ((ω.1 z : ℂˣ) : ℂ) * φ.1 g := by sorry
