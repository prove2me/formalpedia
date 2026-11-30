-- Prove2me | Theorems.hex_fe.hex_cc.Thm_GlobalTheory_NL_FullDown_full_of_conv
-- name    : GlobalTheory.NL.FullDown.full_of_conv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:55:11.522327+00:00
-- url     : https://prove2.me/theorems/fecc5183-f17e-58c8-ab89-a02fdec0ad94
-- title:
--   Full Down: full of conv
-- statement:
--   The Full Down construction uses the full of conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionLatticeFullDescends.lean#L175-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionLatticeFullDescends.lean#L175-L200

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_62.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeFullDescends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FullDown
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]

theorem GlobalTheory.NL.FullDown.full_of_conv {p : L} (hp : p ≠ 0) (φ : M →ₗ[L] M) (hφ : Function.Injective φ)
    (D D' : Submodule L M) (hD : ∀ x ∈ D', φ x ∈ D) (Λ Λ' : Submodule L (ℤ → M))
    (q : PowerSeries L) (hq : q ≠ 0) (h : ∀ f ∈ Λ, conv q f ∈ Λ'.map (Tw p φ)) (hF : Full D Λ) :
    Full D' Λ' := by sorry
